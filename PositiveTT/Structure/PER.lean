module

public import PositiveTT.Syntax.Polarity
public import Mathlib.Basic.Rel
public import Mathlib.Order.CompleteLattice.Basic

public structure PER (D : Type u) where
  rel : Rel D D
  sym : Std.Symm rel
  tra : IsTrans D rel

notation:50 a:51 " ~ " b:51 " ∈ₚ " R:51 => PER.rel R a b

public theorem PER.symm (R : PER D) (h : a ~ b ∈ₚ R) : b ~ a ∈ₚ R :=
  R.sym.symm _ _ h

public theorem PER.trans (R : PER D) (h₁ : a ~ b ∈ₚ R) (h₂ : b ~ c ∈ₚ R) : a ~ c ∈ₚ R :=
  R.tra.trans _ _ _ h₁ h₂

public theorem PER.refl_left (R : PER D) (h : a ~ b ∈ₚ R) : a ~ a ∈ₚ R :=
  R.trans h (R.symm h)

public theorem PER.refl_right (R : PER D) (h : a ~ b ∈ₚ R) : b ~ b ∈ₚ R :=
  R.trans (R.symm h) h

@[expose]
public def PER.diag (D : Type u) : PER D where
  rel a b := a = b
  sym := by constructor; simp
  tra := by constructor; simp

public structure PERResp {M : D → Type w} (R : PER D) (E : (x : D) → PER (M x)) where
  toFun : (x : D) → M x
  respCarrier  : ∀ a b, (a ~ b ∈ₚ R) → M a = M b
  respRelation : ∀ a b, (h : a ~ b ∈ₚ R)
    → (toFun a) ~ (respCarrier _ _ h ▸ toFun b) ∈ₚ E a

public abbrev PERRespND (R : PER D) (S : Type w) := PERResp R (fun _ => PER.diag S)

public instance {M : D → Type w} {R : PER D} {E : (d : D) → PER (M d)}
  : DFunLike (PERResp R E) D (fun d => M d) where
  coe := fun x => x.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

infixr:25 " →ₚ " => PERRespND

@[ext]
public theorem PER.ext {R S : PER D} (h : R.rel = S.rel) : R = S := by
  cases R; cases S; cases h; simp

public instance : PartialOrder (PER D) where
  le R S := ∀ ⦃a b : D⦄, (a ~ b ∈ₚ R) → (a ~ b ∈ₚ S)
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ _ _ h := h₂ (h₁ h)
  le_antisymm R S h₁ h₂ := by
    ext a b
    exact ⟨fun h => h₁ h, fun h => h₂ h⟩

public instance : InfSet (PER D) where
  sInf S :=
    { rel x y := ∀ R ∈ S, x ~ y ∈ₚ R
      sym := ⟨fun _ _ h R hR => R.symm (h R hR)⟩
      tra := ⟨fun _ _ _ h₁ h₂ R hR => R.trans (h₁ R hR) (h₂ R hR)⟩ }

public instance : CompleteLattice (PER D) :=
  completeLatticeOfInf _ fun _ =>
    ⟨fun _ hR _ _ h => h _ hR, fun _ hT _ _ h _ hR => hT hR h⟩

@[expose]
public def PERRespND.const (A : PER D) (s : S) : A →ₚ S where
  toFun _ := s
  respCarrier _ _ _ := rfl
  respRelation _ _ _ := rfl

public theorem PERRespND.congr {A : PER D} (F : A →ₚ S) (h : a ~ b ∈ₚ A) : F a = F b :=
  F.respRelation _ _ h

public instance {A : PER D} : PartialOrder (A →ₚ PER E) where
  le F G := ∀ a, F a ≤ G a
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ a := (h₁ a).trans (h₂ a)
  le_antisymm F G h₁ h₂ := DFunLike.ext F G fun a => le_antisymm (h₁ a) (h₂ a)

public instance {A : PER D} : InfSet (A →ₚ PER E) where
  sInf S :=
    { toFun a :=
        { rel x y := ∀ F ∈ S, x ~ y ∈ₚ F a
          sym := ⟨fun _ _ h F hF => (F a).symm (h F hF)⟩
          tra := ⟨fun _ _ _ h₁ h₂ F hF => (F a).trans (h₁ F hF) (h₂ F hF)⟩ }
      respCarrier _ _ _ := rfl
      respRelation a b h := by
        show _ = _
        ext x y
        exact forall₂_congr fun F _ => by rw [F.congr h] }

public instance {A : PER D} : CompleteLattice (A →ₚ PER E) :=
  completeLatticeOfInf _ fun _ =>
    ⟨fun _ hF _ _ _ h => h _ hF, fun _ hT a _ _ h _ hF => hT hF a h⟩

public theorem Polarity.rel_src (p : Polarity) (h : a ~ a' ∈ₚ p.src A B)
    (h' : b ~ b' ∈ₚ p.src B A) : p.src a b ~ p.src a' b' ∈ₚ A := by
  cases p <;> assumption
