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

-- Helper lemma for progress proof that says if a term is a value of type bool then
-- it is either tru or fls
theorem canonical_bool {Γ : Context} {v : Term}
  (hv : Value v) (ht : HasType Γ v bool) : v = tru ∨ v = fls := by
    cases hv with
    | tru => left; rfl
    | fls => right; rfl
    | abs => cases ht

-- Helper lemma for progress proof that says if a term is a value has an arrow
-- type then it is an abstraction
theorem canonical_arrow {Γ : Context} {v : Term} {T1 T2 : Ty}
  (hv : Value v) (ht : HasType Γ v (arrow T1 T2)) : ∃t, v = abs T1 t := by
    cases hv with
    | tru => cases ht
    | fls => cases ht
    | @abs T t1 => cases ht; exists t1

-- Proof of progress by induction on typing derivation. For hard cases,
-- use "obtain" tactic to break up disjunction into cases and then use
-- "exact" tactic to provide witness + proof for existential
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
      obtain hv1 | ⟨t1, hs1⟩ := ht1
      · obtain rfl | rfl := canonical_bool hv1 h1'
        · exact ⟨t2', step.E_IfTrue⟩
        · exact ⟨t3', step.E_IfFalse⟩
      · exact ⟨_, step.E_If hs1⟩

-- Function to insert new type into context
def insert_At (c : Nat) (U : Ty) (Γ : Context) : Context :=
  Γ.take c ++ U :: Γ.drop c

-- Helper lemma for T_Abs case of weakening proof
theorem insert_At_succ {Γ : Context} {U T1 : Ty} {c : Nat}  :
  insert_At (c+1) U (T1 :: Γ) = T1 :: insert_At c U Γ := by
  rfl

-- Helper lemma for T_Var case of weakening proof
theorem insert_At_lt {Γ : Context} {U T : Ty} {c k : Nat}
  (hk : k < c) (h : Γ[k]? = some T) : (insert_At c U Γ)[k]? = some T := by
  induction Γ generalizing c k with
  | nil => cases h
  | cons A Γ ih =>
    cases c with
    | zero => omega
    | succ c =>
      rw[insert_At_succ]
      cases k with
      | zero => exact h
      | succ k =>
        simp only [List.getElem?_cons_succ] at h ⊢
        exact ih (by omega) h

-- Helper lemma for T_Var case of weakening proof
theorem insert_At_ge {Γ : Context} {U : Ty} {c k : Nat}
  (hk : k ≥ c) : (insert_At c U Γ)[k + 1]? = Γ[k]? := by
    induction Γ generalizing c k with
    | nil =>
      simp [insert_At]
    | cons A Γ ih =>
      cases c with
      | zero =>
        simp [insert_At]
      | succ c =>
        rw [insert_At_succ]
        cases k with
        | zero => omega
        | succ k =>
          simp only [List.getElem?_cons_succ]
          exact ih (by omega)

-- Weakening lemma to help prove preservation
theorem weakening {Γ : Context} {T U : Ty} {t : Term} {c : Nat}
  (h : HasType Γ t T) : HasType (insert_At c U Γ) (shift 1 c t) T := by
    induction h generalizing c with
    | @T_Var Γ' T' k' h' =>
      rw[shift]
      by_cases hk : k' < c
      · rw [ite_eq_left hk]
        apply HasType.T_Var
        exact insert_At_lt hk h'
      · rw[ite_eq_right hk]
        apply HasType.T_Var
        have hl := Nat.not_lt.mp hk
        rw[insert_At_ge hl]
        exact h'
    | @T_Abs Γ' T1' T2' t' h' ih =>
      rw[shift]
      apply HasType.T_Abs
      have hs := ih (c := c + 1)
      rw[insert_At_succ] at hs
      exact hs
    | @T_App Γ' T11' T12' t1' t2' h1' h2' ih1 ih2 =>
      rw[shift]; exact HasType.T_App ih1 ih2
    | T_True => rw [shift]; exact HasType.T_True
    | T_False => rw[shift]; exact HasType.T_False
    | @T_If Γ' T' t1' t2' t3' h1' h2' h3' ih1 ih2 ih3 =>
      rw[shift]; exact HasType.T_If ih1 ih2 ih3

-- Substitution lemma to help prove preservation
theorem substitution {Γ : Context} {t s : Term} {T S : Ty} {j : Nat}
    (ht : HasType Γ t T) (hj : Γ[j]? = some S) (hs : HasType Γ s S) :
    HasType Γ (subst j s t) T := by
  induction ht generalizing j s with
  | @T_Var Γ' T' k h' =>
    rw[subst]
    by_cases hk : k = j
    · rw[ite_eq_left hk]
      subst hk
      rw[h'] at hj
      cases hj
      exact hs
    · rw[ite_eq_right hk]
      exact HasType.T_Var h'
  | @T_Abs Γ' T1 T2 t2 h' ih =>
    rw[subst]
    have hj' : (T1 :: Γ')[j + 1]? = some S := by
      simp only [List.getElem?_cons_succ]
      exact hj
    have hs' := weakening (c := 0) (U := T1) hs
    exact HasType.T_Abs (ih hj' hs')
  | @T_App Γ' T11 T12 t1 t2 h1 h2 ih1 ih2 =>
    rw[subst]
    exact HasType.T_App (ih1 hj hs) (ih2 hj hs)
  | T_True => rw[subst]; exact HasType.T_True
  | T_False => rw[subst]; exact HasType.T_False
  | @T_If Γ' T' t1 t2 t3 h1 h2 h3 ih1 ih2 ih3 =>
    rw[subst]
    exact HasType.T_If (ih1 hj hs) (ih2 hj hs) (ih3 hj hs)

-- Prop needed to help us deal with shiftDown in preservation proof
inductive NotFree : Nat -> Term -> Prop where
  | var {c k : Nat} (h : c ≠ k) : NotFree c (var k)
  | abs {c : Nat} {t1 : Term} {T : Ty} (h : NotFree (c+1) t1) :
    NotFree c (abs T t1)
  | app {c : Nat} {t1 t2 : Term} (h1 : NotFree c t1) (h2 : NotFree c t2) :
    NotFree c (app t1 t2)
  | tru {c : Nat} : NotFree c tru
  | fls {c : Nat} : NotFree c fls
  | if_then_else {c : Nat} {t1 t2 t3 : Term}
    (h1 : NotFree c t1) (h2 : NotFree c t2) (h3 : NotFree c t3) :
    NotFree c (if_then_else t1 t2 t3)

-- Helper lemma for preservation proof
theorem notFree_shift {s : Term} {c : Nat} : NotFree c (shift 1 c s) := by
  induction s generalizing c with
  | var k =>
    rw [shift]
    by_cases hk : k < c
    · rw [ite_eq_left hk]; exact NotFree.var (by omega)
    · rw [ite_eq_right hk]; exact NotFree.var (by omega)
  | tru => rw [shift]; exact NotFree.tru
  | fls => rw [shift]; exact NotFree.fls
  | abs T t1 ih => rw [shift]; exact NotFree.abs ih
  | app t1 t2 ih1 ih2 => rw [shift]; exact NotFree.app ih1 ih2
  | if_then_else t1 t2 t3 ih1 ih2 ih3 =>
    rw [shift]; exact NotFree.if_then_else ih1 ih2 ih3

-- Helper lemma for preservation proof
theorem notFree_shift_succ {s : Term} {c j : Nat}
    (hc : c ≤ j) (h : NotFree j s) : NotFree (j + 1) (shift 1 c s) := by
  induction s generalizing c j with
  | var k =>
    cases h with
    | var hjk =>
      rw [shift]
      by_cases hk : k < c
      · rw [ite_eq_left hk]; exact NotFree.var (by omega)
      · rw [ite_eq_right hk]; exact NotFree.var (by omega)
  | tru => rw [shift]; exact NotFree.tru
  | fls => rw [shift]; exact NotFree.fls
  | abs T t1 ih =>
    cases h with
    | abs h1 =>
      rw [shift]
      exact NotFree.abs (ih (c := c + 1) (j := j + 1) (by omega) h1)
  | app t1 t2 ih1 ih2 =>
    cases h with
    | app h1 h2 =>
      rw [shift]; exact NotFree.app (ih1 hc h1) (ih2 hc h2)
  | if_then_else t1 t2 t3 ih1 ih2 ih3 =>
    cases h with
    | if_then_else h1 h2 h3 =>
      rw [shift]
      exact NotFree.if_then_else (ih1 hc h1) (ih2 hc h2) (ih3 hc h3)

  theorem notFree_subst {t s : Term} {j : Nat}
    (h : NotFree j s) : NotFree j (subst j s t) := by
    induction t generalizing j s with
    | var k =>
      rw [subst]
      by_cases hk : k = j
      · rw [ite_eq_left hk]; exact h
      · rw [ite_eq_right hk]; exact NotFree.var (by omega)
    | tru => rw [subst]; exact NotFree.tru
    | fls => rw [subst]; exact NotFree.fls
    | abs T t1 ih =>
      rw [subst]
      exact NotFree.abs (ih (notFree_shift_succ (Nat.zero_le j) h))
    | app t1 t2 ih1 ih2 => rw [subst]; exact NotFree.app (ih1 h) (ih2 h)
    | if_then_else t1 t2 t3 ih1 ih2 ih3 =>
      rw [subst]; exact NotFree.if_then_else (ih1 h) (ih2 h) (ih3 h)

-- Helper lemma for preservation proof
theorem insert_At_lt' {Γ : Context} {U : Ty} {c k : Nat}
    (hk : k < c) (hc : c ≤ Γ.length) : (insert_At c U Γ)[k]? = Γ[k]? := by
    induction Γ generalizing c k with
    | nil =>
      simp only [List.length_nil] at hc
      omega
    | cons A Γ ih =>
      cases c with
      | zero => omega
      | succ c =>
        rw [insert_At_succ]
        cases k with
        | zero => rfl
        | succ k =>
          simp only [List.getElem?_cons_succ]
          simp only [List.length_cons] at hc
          exact ih (by omega) (by omega)

-- Helper lemma for preservation proof
theorem strengthening {Γ Γ' : Context} {t : Term} {T U : Ty} {c : Nat}
    (h : HasType Γ' t T) (hΓ : Γ' = insert_At c U Γ)
    (hc : c ≤ Γ.length) (hnf : NotFree c t) :
    HasType Γ (shiftDown c t) T := by
    induction h generalizing Γ c with
    | @T_Var Γ'' T' k h' =>
      cases hnf with
      | var hck =>
        subst hΓ
        rw [shiftDown]
        by_cases hk : k < c
        · rw [ite_eq_left hk]
          apply HasType.T_Var
          rw [← insert_At_lt' hk hc]
          exact h'
        · rw [ite_eq_right hk]
          apply HasType.T_Var
          have hk' : k = (k - 1) + 1 := by omega
          have hge : k - 1 ≥ c := by omega
          rw [hk', insert_At_ge hge] at h'
          exact h'
    | @T_Abs Γ'' T1 T2 t2 h' ih =>
      cases hnf with
      | abs hnf' =>
        subst hΓ
        rw [shiftDown]
        apply HasType.T_Abs
        exact ih (Γ := T1 :: Γ) (c := c + 1) insert_At_succ.symm
          (by simp only [List.length_cons]; omega) hnf'
    | @T_App Γ'' T11 T12 t1 t2 h1 h2 ih1 ih2 =>
      cases hnf with
      | app hn1 hn2 =>
        rw [shiftDown]
        exact HasType.T_App (ih1 hΓ hc hn1) (ih2 hΓ hc hn2)
    | T_True => rw [shiftDown]; exact HasType.T_True
    | T_False => rw [shiftDown]; exact HasType.T_False
    | @T_If Γ'' T' t1 t2 t3 h1 h2 h3 ih1 ih2 ih3 =>
      cases hnf with
      | if_then_else hn1 hn2 hn3 =>
        rw [shiftDown]
        exact HasType.T_If (ih1 hΓ hc hn1) (ih2 hΓ hc hn2) (ih3 hΓ hc hn3)

-- Proof of preservation
theorem preservation {Γ : Context} {t t' : Term} {T : Ty}
  (ht : HasType Γ t T) (hs : step t t') : HasType Γ t' T := by
  induction hs generalizing T with
  | E_App1 hs ih =>
    cases ht with
    | T_App h1 h2 =>
      exact HasType.T_App (ih h1) h2
  | E_App2 hv hs2 ih =>
    cases ht with
    | T_App h1 h2 =>
      exact HasType.T_App h1 (ih h2)
  | @E_AppAbs T' v2 t1 hv =>
    cases ht with
    | @T_App _ T11 _ _ _ h1 h2 =>
      cases h1 with
      | T_Abs hbody =>
        have hw : HasType (T' :: Γ) (shift 1 0 v2) T' :=
            weakening (c := 0) h2
        have hsub : HasType (T' :: Γ) (subst 0 (shift 1 0 v2) t1) T :=
            substitution hbody rfl hw
        have hnf : NotFree 0 (subst 0 (shift 1 0 v2) t1) :=
            notFree_subst notFree_shift
        exact strengthening (U := T') hsub rfl (Nat.zero_le _) hnf
  | E_IfTrue =>
    cases ht with
    | T_If h1 h2 h3 => exact h2
  | @E_IfFalse t2 t3 =>
    cases ht with
    | T_If h1 h2 h3 => exact h3
  | E_If hs ih =>
    cases ht with
    |  T_If h1 h2 h3 =>
      exact HasType.T_If (ih h1) h2 h3

end STLC
