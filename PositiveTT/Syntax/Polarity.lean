module

public import PositiveTT.Syntax.Syntax

public inductive Polarity where
| pos
| neg
deriving DecidableEq

notation:max "⁺" => Polarity.pos
notation:max "⁻" => Polarity.neg

@[expose]
public def Polarity.flip : Polarity → Polarity
| ⁺ => ⁻
| ⁻ => ⁺

@[expose]
public def Polarity.src : Polarity → α → α → α
| ⁺, a, _ => a
| ⁻, _, b => b

@[simp]
public theorem Polarity.flip_src (p : Polarity) (a b : α) : p.flip.src a b = p.src b a := by
  cases p <;> rfl

@[simp]
public theorem Polarity.src_weaken (p : Polarity) (a b : Tm s n) :
    p.src (⇡ a) (⇡ b) = ⇡ (p.src a b) := by
  cases p <;> rfl

@[simp]
public theorem Polarity.src_self (p : Polarity) (a : α) : p.src a a = a := by
  cases p <;> rfl

@[simp]
public theorem Polarity.src_src (p : Polarity) (a b : α) : p.src (p.src a b) (p.src b a) = a := by
  cases p <;> rfl

@[simp]
public theorem Polarity.src_comp (p : Polarity) (a b c : α) :
    p.src (p.src a b) (p.src b c) = p.src a c := by
  cases p <;> rfl

@[simp]
public theorem Polarity.src_mid (p : Polarity) (a b c : α) : p.src (p.src b c) (p.src a b) = b := by
  cases p <;> rfl

@[simp]
public theorem Polarity.src_apply_src (p : Polarity) (f g : α → β) (a b : α) :
    p.src (f (p.src a b)) (g (p.src b a)) = p.src (f a) (g a) := by
  cases p <;> rfl
