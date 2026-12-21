module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import PositiveTT.Syntax.Syntax

public inductive Polarity where
| absent
| pos
| neg
| mixed
deriving DecidableEq

public instance : Fintype Polarity where
  elems := {Polarity.absent, Polarity.pos, Polarity.neg, Polarity.mixed}
  complete p := by cases p <;> simp

notation:max "⁺" => Polarity.pos
notation:max "⁻" => Polarity.neg
notation:max "±" => Polarity.mixed

@[expose]
public def Polarity.le : Polarity → Polarity → Bool
| .absent, _ => true
| ⁺,       ⁺ => true
| ⁻,       ⁻ => true
| _,       ± => true
| _,       _ => false

@[expose]
public def Polarity.sup : Polarity → Polarity → Polarity
| .absent, p       => p
| p,       .absent => p
| ⁺,       ⁺       => ⁺
| ⁻,       ⁻       => ⁻
| _,       _       => ±

public instance : LE Polarity := ⟨fun p q => p.le q = true⟩

public instance (p q : Polarity) : Decidable (p ≤ q)
  := inferInstanceAs (Decidable (_ = true))

public instance : SemilatticeSup Polarity where
  le  := (· ≤ ·)
  sup := Polarity.sup
  le_refl      := by decide
  le_trans     := by decide
  le_antisymm  := by decide
  le_sup_left  := by decide
  le_sup_right := by decide
  sup_le       := by decide

public instance : BoundedOrder Polarity where
  top := ±
  bot := .absent
  le_top := by decide
  bot_le := by decide

@[expose]
public def Polarity.flip : Polarity → Polarity
| .absent => .absent
| ⁺       => ⁻
| ⁻       => ⁺
| ±       => ±

@[expose]
public def Polarity.rigid (p : Polarity) : Polarity := if p = ⊥ then ⊥ else ±

@[simp, expose]
public def Tm.varPolarity : Tm s n → Fin n → Polarity
| #x,       i => if i = x then ± else ⊥
| Π̶ τ υ,    i => (τ.varPolarity i).flip ⊔ υ.varPolarity i.succ
| Σ̶ τ υ,    i => τ.varPolarity i ⊔ υ.varPolarity i.succ
| ƛ τ t,    i => (τ.varPolarity i).rigid ⊔ t.varPolarity i.succ
| .app # x a, i =>
    if x = i then (if a.varPolarity i ≤ ⊥ then ⁺ else ±) else (a.varPolarity i).rigid
| .app f a, i => (f.varPolarity i ⊔ a.varPolarity i).rigid
| ⸨a , b⸩[υ], i => (υ.varPolarity i.succ).rigid ⊔ a.varPolarity i ⊔ b.varPolarity i
| pr₁ p,    i => (p.varPolarity i).rigid
| pr₂ p,    i => (p.varPolarity i).rigid
| Id τ a b, i => (τ.varPolarity i ⊔ a.varPolarity i ⊔ b.varPolarity i).rigid
| J C d p,  i => (C.varPolarity i.succ.succ ⊔ d.varPolarity i ⊔ p.varPolarity i).rigid
| 𝓤 _,      _ => ⊥
| ⊤̶,        _ => ⊥
| ⋆,        _ => ⊥
| refl τ a, i => (τ.varPolarity i ⊔ a.varPolarity i).rigid
| .topElim C d t, i => (C.varPolarity i.succ ⊔ d.varPolarity i ⊔ t.varPolarity i).rigid
| μ _ a,    i => (a.varPolarity i).rigid
| .ctor _ _ ix t, i => (ix.varPolarity i ⊔ t.varPolarity i).rigid
| .elim _ _ P e ix t, i =>
    (P.varPolarity i.succ.succ ⊔ Finset.univ.sup (fun k => (e k).varPolarity i.succ.succ) ⊔
      ix.varPolarity i ⊔ t.varPolarity i).rigid

@[expose]
public def Tm.VarPositive (t : Tm s n) (i : Fin n) : Prop := t.varPolarity i ≤ ⁺

@[expose]
public def Tm.VarNegative (t : Tm s n) (i : Fin n) : Prop := t.varPolarity i ≤ ⁻

@[expose]
public def Tm.VarAbsent (t : Tm s n) (i : Fin n) : Prop := t.varPolarity i ≤ ⊥

@[expose]
public def Tm.VarPolar (t : Tm s n) (i : Fin n) : Prop := t.VarPositive i ∨ t.VarNegative i

public instance (t : Tm s n) (i : Fin n) : Decidable (t.VarPositive i) :=
  inferInstanceAs (Decidable (_ ≤ _))

public instance (t : Tm s n) (i : Fin n) : Decidable (t.VarNegative i) :=
  inferInstanceAs (Decidable (_ ≤ _))

public instance (t : Tm s n) (i : Fin n) : Decidable (t.VarAbsent i) :=
  inferInstanceAs (Decidable (_ ≤ _))
