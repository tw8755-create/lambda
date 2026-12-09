namespace STLC

-- Type definition
inductive Ty : Type where
  | bool
  | arrow (T1 T2 : Ty)

-- Term definition incorporating types
inductive Term : Type where
  | var (k : Nat)
  | tru
  | fls
  | abs (T : Ty) (t1 : Term)
  | app (t1 t2 : Term)
  | if_then_else (t1 t2 t3 : Term)

open Term
open Ty

-- "Value proposition" (pun)
inductive Value : Term → Prop where
  | tru : Value tru
  | fls : Value fls
  | abs {T : Ty} {t1 : Term} : Value (abs T t1)

-- Context is just a list of types
abbrev Context := List Ty

-- Shifting with types
def shift (d : Nat) (c: Nat ) (t : Term) : Term :=
  match t with
    | var k => if k < c then var k else var (k + d)
    | tru => tru
    | fls => fls
    | abs T t1 => abs T (shift d (c + 1) t1)
    | app t1 t2 => app (shift d c t1) (shift d c t2)
    | if_then_else t1 t2 t3 =>
      if_then_else (shift d c t1) (shift d c t2) (shift d c t3)

-- Defining substitution with types
def subst (j : Nat) (s : Term) (t : Term) : Term :=
  match t with
    | var k => if k = j then s else var k
    | tru => tru
    | fls => fls
    | abs T t1 => abs T (subst (j+1) (shift 1 0 s) t1)
    | app t1 t2 => app (subst j s t1) (subst j s t2)
    | if_then_else t1 t2 t3 =>
      if_then_else (subst j s t1) (subst j s t2) (subst j s t3)

-- Defining shift down with types
def shiftDown (c : Nat) (t : Term) : Term :=
  match t with
    | var k => if k < c then var k else var (k - 1)
    | tru => tru
    | fls => fls
    | abs T t1 => abs T (shiftDown (c + 1) t1)
    | app t1 t2 => app (shiftDown c t1) (shiftDown c t2)
    | if_then_else t1 t2 t3 =>
      if_then_else (shiftDown c t1) (shiftDown c t2) (shiftDown c t3)

-- Step relation with types
inductive step : Term → Term → Prop where
  | E_App1 {t1 t2 t1' : Term} (h : step t1 t1') : step (app t1 t2) (app t1' t2)
  | E_App2 {v1 t2 t2': Term} (hv : Value v1) (h : step t2 t2'):
    step (app v1 t2) (app v1 t2')
  | E_AppAbs {T : Ty} {v2 t1 : Term} (hv: Value v2):
      step (app (abs T t1) v2) (shiftDown 0 (subst 0 (shift 1 0 v2) t1))
  | E_IfTrue {t2 t3 : Term} : step (if_then_else tru t2 t3) t2
  | E_IfFalse {t2 t3 : Term} : step (if_then_else fls t2 t3) t3
  | E_If {t1 t1' t2 t3 : Term} (h : step t1 t1') :
    step (if_then_else t1 t2 t3) (if_then_else t1' t2 t3)

-- Typing relation
inductive HasType : Context -> Term -> Ty -> Prop where
  | T_Var {Γ : Context} {T : Ty} {k : Nat} (h : Γ[k]? = some T) :
    HasType Γ (var k) T
  | T_Abs {Γ : Context} {T1 T2 : Ty} {t2 : Term} (h : HasType (T1 :: Γ) t2 T2) :
    HasType Γ (abs T1 t2) (arrow T1 T2)
  | T_App {Γ : Context} {T11 T12 : Ty} {t1 t2 : Term}
    (h1 : HasType Γ t1 (arrow T11 T12)) (h2 : HasType Γ t2 T11) :
    HasType Γ (app t1 t2) T12
  | T_True {Γ : Context} : HasType Γ tru bool
  | T_False {Γ : Context} : HasType Γ fls bool
  | T_If {Γ : Context} {T : Ty} {t1 t2 t3 : Term}
    (h1 : HasType Γ t1 bool) (h2 : HasType Γ t2 T) (h3 : HasType Γ t3 T) :
    HasType Γ (if_then_else t1 t2 t3) T

theorem canonical_bool {Γ : Context} {v : Term}
  (hv : Value v) (ht : HasType Γ v bool) : v = tru ∨ v = fls := by
    cases hv with
    | tru => left; rfl
    | fls => right; rfl
    | abs => cases ht

theorem canonical_arrow {Γ : Context} {v : Term} {T1 T2 : Ty}
  (hv : Value v) (ht : HasType Γ v (arrow T1 T2)) : ∃t, v = abs T1 t := by
    cases hv with
    | tru => cases ht
    | fls => cases ht
    | @abs T t1 => cases ht; exists t1

theorem progress {Γ : Context} {t : Term} {T : Ty}
  (h : HasType Γ t T) (hΓ : Γ = []): Value t ∨ ∃t', step t t' := by
    induction h with
    | @T_Var Γ' T' k' h' => rw [hΓ] at h'; cases h'
    | @T_Abs Γ' T1' T2' t' h' ih => left; exact Value.abs
    | @T_App Γ' T11' T12' t1' t2' h1' h2' ih1 ih2 =>
      right
      have ht1 := ih1 hΓ
      have ht2 := ih2 hΓ
      obtain hv1 | ⟨t1, hs1⟩ := ht1
      · obtain hv2 | ⟨t2, hs2⟩ := ht2
        · obtain ⟨body, rfl⟩ := canonical_arrow hv1 h1'
          exact ⟨_, step.E_AppAbs hv2⟩
        · exact ⟨app t1' t2, step.E_App2 hv1 hs2⟩
      · exact ⟨app t1 t2', step.E_App1 hs1⟩
    | T_True => left; exact Value.tru
    | T_False => left; exact Value.fls
    | @T_If Γ' T' t1' t2' t3' h1' h2' h3' ih1 ih2 ih3 =>
      right
      have ht1 := ih1 hΓ
      have ht2 := ih2 hΓ
      have ht3 := ih3 hΓ
      obtain hv1 | ⟨t1, hs1⟩ := ht1
      · obtain rfl | rfl := canonical_bool hv1 h1'
        · exact ⟨t2', step.E_IfTrue⟩
        · exact ⟨t3', step.E_IfFalse⟩
      · exact ⟨_, step.E_If hs1⟩

end STLC
