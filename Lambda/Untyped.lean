-- defining Term data type
inductive Term : Type where
  | var (k : Nat)
  | abs (t1 : Term)
  | app (t1 t2 : Term)

open Term

-- Testing Term by defining c0 and c1
def c0 : Term := abs (abs ( var 0))
def c1 : Term := abs (abs (app (var 1) (var 0)))

-- Defining shifting
def shift (d : Nat) (c: Nat ) (t : Term) : Term :=
  match t with
    | var k => if k < c then var k else var (k + d)
    | abs t1 => abs (shift d (c + 1) t1)
    | app t1 t2 => app (shift d c t1) (shift d c t2)

-- Exercise 6.2.2.1 from textbook
example : shift 2 0 (abs (abs (app (var 1) (app (var 0) (var 2))))) =
abs (abs (app (var 1) (app (var 0) (var 4)))) := by rfl

-- Exercise 6.2.2.2 from textbook
example : shift 2 0 (abs (app (app (var 0) (var 1)) (abs (app (app (var 0) (var 1)) (var 2) )))) =
abs (app (app (var 0) (var 3)) (abs (app (app (var 0) (var 1)) (var 4) ))) := by rfl

-- Defining substitution
def subst (j : Nat) (s : Term) (t : Term) : Term :=
  match t with
    | var k => if k == j then s else var k
    | abs t => abs (subst (j+1) (shift 1 0 s) t)
    | app t1 t2 => app (subst j s t1) (subst j s t2)

-- Exercise 6.2.5.1 from textbook
example : subst 0 (var 1) (app (var 0) (abs (abs (var 2)))) =
app (var 1) (abs (abs (var 3))) := by rfl

-- Exercise 6.2.5.2 from textbook
example : subst 0 (app (var 1) (abs (var 2))) (app (var 0) (abs (var 1)))
= app (app (var 1) (abs (var 2))) (abs (app (var 2) (abs (var 3))))
:= by rfl

-- Exercise 6.2.5.3 from textbook
example : subst 0 (var 1) (abs (app (var 0) (var 2)))
= abs (app (var 0) (var 2)) := by rfl

-- Exercise 6.2.5.4 from textbook
example : subst 0 (var 1) (abs (app (var 1) (var 0)))
= abs (app (var 2) (var 0)) := by rfl

-- Defining shift down
def shiftDown (c : Nat) (t : Term) : Term :=
  match t with
    | var k => if k < c then var k else var (k - 1)
    | abs t1 => abs (shiftDown (c + 1) t1)
    | app t1 t2 => app (shiftDown c t1) (shiftDown c t2)

-- Page 81 example from textbook
example : shiftDown 0 (app (app (var 1) (abs (var 0))) (var 2)) =
    app (app (var 0) (abs (var 0))) (var 1) := by rfl

-- Step relation
inductive step : Term → Term → Prop where
  | E_App1 {t1 t2 t1' : Term} (h : step t1 t1') : step (app t1 t2) (app t1' t2)
  | E_App2 {t1 t2 t2': Term} (h : step t2 t2') :
    step (app (abs t1) t2) (app (abs t1) t2')
  | E_AppAbs {t1 t2 : Term} :
      step (app (abs t1) (abs t2)) (shiftDown 0 (subst 0 (shift 1 0 (abs t2)) t1))
