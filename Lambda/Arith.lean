-- Defining Exp data type
inductive Exp : Type where
  | zero
  | succ (e : Exp)
  | add (e1 e2 : Exp)
  | mul (e1 e2 : Exp)

-- Defining Val data type
inductive Val : Type where
  | zero
  | succ (v : Val)

-- Defining add function for Vals
def Val.add (v1 v2 : Val) : Val :=
  match v2 with
  | zero => v1
  | succ v2' => Val.add (succ v1) v2'

-- Defining mul function for Vals
def Val.mul (v1 v2 : Val) : Val :=
  match v2 with
  | zero => zero
  | succ v2' => add v1 (mul v1 v2')

-- Defining eval relation
inductive eval : Exp -> Val → Prop where
  | zero : eval Exp.zero Val.zero
  | succ {e : Exp} {v : Val} (h : eval e v) : eval (Exp.succ e) (Val.succ v)
  | add {e1 e2 : Exp} {v1 v2 : Val} (h1: eval e1 v1) (h2: eval e2 v2) :
    eval (Exp.add e1 e2) (Val.add v1 v2)
  | mul {e1 e2 : Exp} {v1 v2 : Val} (h1: eval e1 v1) (h2: eval e2 v2) :
    eval (Exp.mul e1 e2) (Val.mul v1 v2)

theorem eval_one_plus_one : eval (Exp.add (Exp.succ Exp.zero) (Exp.succ Exp.zero))
  (Val.succ (Val.succ (Val.zero))) := by
  apply eval.add (v1 := Val.succ Val.zero) (v2 := Val.succ Val.zero)
  apply eval.succ eval.zero
  apply eval.succ eval.zero

theorem eval_one_plus_one' : eval (Exp.add (Exp.succ Exp.zero) (Exp.succ Exp.zero))
  (Val.succ (Val.succ (Val.zero))) := by
  exact eval.add (eval.succ eval.zero) (eval.succ eval.zero)

theorem eval_total : ∀ e : Exp, ∃ v : Val, eval e v := by
  intro e
  induction e with
  | zero => exists Val.zero; exact eval.zero
  | succ e' ih =>
    obtain ⟨v', hv⟩ := ih
    exists Val.succ v'
    exact eval.succ hv
  | add e1 e2 ih1 ih2 =>
    obtain ⟨v1, hv1⟩ := ih1
    obtain ⟨v2, hv2⟩ := ih2
    exists Val.add v1 v2
    exact eval.add hv1 hv2
  | mul e1 e2 ih1 ih2 =>
    obtain ⟨v1, hv1⟩ := ih1
    obtain ⟨v2, hv2⟩ := ih2
    exists Val.mul v1 v2
    exact eval.mul hv1 hv2

theorem eval_deterministic (e : Exp) (v1 : Val) (h : eval e v1) :
  ∀ v2, eval e v2 → v1 = v2 := by
  induction h with
  | zero =>
    intro v2 h1
    cases h1
    rfl
  | @succ e' v' h ih =>
    intro v2 h1
    cases h1 with
    | @succ _ v'' h'' =>
      rw[ih v'' h'']
  | @add e1 e2 v1 v2 h1 h2 ih1 ih2 =>
    intro v2' h'
    cases h' with
    | @add e1' e2' v1' v2' h1' h2' =>
    rw[ih1 v1' h1', ih2 v2' h2']
  | @mul e1 e2 v1 v2 h1 h2 ih1 ih2 =>
    intro v2' h'
    cases h' with
    | @mul e1' e2' v1' v2' h1' h2' =>
    rw[ih1 v1' h1', ih2 v2' h2']
