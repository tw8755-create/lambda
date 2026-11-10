-- defining Term data type
inductive Term : Type where
  | var (k : Nat)
  | lam (t1 : Term)
  | app (t1 t2 : Term)

open Term

inductive Exp : Type where
  | T : Exp
  | F : Exp
  | AND : Exp -> Exp -> Exp


inductive step : Exp -> Exp -> Type where
  | DoneT : step Exp.T Exp.T
  | DoneF : step Exp.F Exp.F
  | StepAnd : step e1 e1' -> step (.AND e1 e2) (.AND e1' e2)

-- Testing Term by defining c0 and c1
def c0 : Term := lam (lam ( var 0))
def c1 : Term := lam (lam (app (var 1) (var 0)))

-- Defining shifting
def shift (d : Nat) (c: Nat ) (t : Term) : Term :=
  match t with
    | var k => bif k < c then var k else var (k + d)
    | lam t1 => lam (shift d (c + 1) t1)
    | app t1 t2 => app (shift d c t1) (shift d c t2)

-- Exercise 6.2.2.1 from textbook
example : shift 2 0 (lam (lam (app (var 1) (app (var 0) (var 2))))) =
lam (lam (app (var 1) (app (var 0) (var 4)))) := by rfl

-- Exercise 6.2.2.2 from textbook
example : shift 2 0 (lam (app (app (var 0) (var 1)) (lam (app (app (var 0) (var 1)) (var 2) )))) =
lam (app (app (var 0) (var 3)) (lam (app (app (var 0) (var 1)) (var 4) ))) := by rfl

-- Substitution
def subst (j : Nat) (s: Term) (t: Term) : Term :=
  match t with
    | var k => bif k == j then s else var k
    | lam t => lam (subst (j+1) (shift 1 0 s) t)
    | app t1 t2 => app (subst j s t1) (subst j s t2)

-- Exercise 6.2.5.1 from textbook
example : subst 0 (var 1) (app (var 0) (lam (lam (var 2)))) =
app (var 1) (lam (lam (var 3))) := by rfl

-- Exercise 6.2.5.2 from textbook
example : subst 0 (app (var 1) (lam (var 2))) (app (var 0) (lam (var 1)))
= app (app (var 1) (lam (var 2))) (lam (app (var 2) (lam (var 3))))
:= by rfl

-- Exercise 6.2.5.3 from textbook
example : subst 0 (var 1) (lam (app (var 0) (var 2)))
= lam (app (var 0) (var 2)) := by rfl

-- Exercise 6.2.5.4 from textbook
example : subst 0 (var 1) (lam (app (var 1) (var 0)))
= lam (app (var 2) (var 0)) := by rfl
