namespace STLC

-- Type definition
inductive Ty : Type where
  | bool
  | T_to_T (T1 T2 : Ty)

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
    | var k => if k == j then s else var k
    | tru => tru
    | fls => fls
    | abs T t => abs T (subst (j+1) (shift 1 0 s) t)
    | app t1 t2 => app (subst j s t1) (subst j s t2)
    | if_then_else t1 t2 t3 =>
      if_then_else (subst j s t1) (subst j s t2) (subst j s t3)



end STLC
