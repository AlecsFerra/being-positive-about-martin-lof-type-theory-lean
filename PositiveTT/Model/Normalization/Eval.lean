module

public import PositiveTT.Domains.Dinf
public import PositiveTT.Model.Env
public import PositiveTT.Syntax.Signature
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Syntax.SignatureProperties

namespace Normalization

open Normalization

noncomputable section

@[expose]
public def ActionEnv (s : Nat) : Type := Fin s → (a : Nat) → Fin a → D∞ →ₛ D∞ →ₛ D∞ →ₛ D∞

@[expose]
public def Dinf.strictFam (c : Nat) : D∞ := Dinf.lam (ƛₛ d ↦ d ⨾ Dinf.mu c d)

@[expose]
public def Dinf.methodsTest (a : Nat) (E : Fin a → ValEnv (n + 2) →ₛ D∞) : ValEnv n →ₛ D∞ :=
  ƛₛ ρ ↦ Dinf.seqFin a (fun k => E k (ρ ∷ Dinf.ne ∷ Dinf.ne)) Dinf.ne

@[expose]
public def Dinf.elimFun : D∞ →ₛ (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ :=
  ƛₛ m g ↦ m ⨾ Dinf.lam (ƛₛ i ↦ m ⨾ i ⨾ Dinf.lam (ƛₛ x ↦ m ⨾ i ⨾ g i x))

@[expose]
public def Dinf.elimFix (a : Nat) (U : Fin a → D∞ →ₛ D∞ →ₛ D∞ →ₛ D∞)
    (E : Fin a → ValEnv (n + 2) →ₛ D∞) : ValEnv n →ₛ (D∞ →ₛ D∞ →ₛ D∞) :=
  ƛₛ ρ ↦ ScottContinuous.lfp (ƛₛ g i x ↦ Dinf.dispatchNe a (fun k => ƛₛ v ↦
    E k (ρ ∷ i ∷ U k i (Dinf.elimFun (Dinf.methodsTest a E ρ) g) v)) x)

public theorem Dinf.elimFix_eq (a : Nat) (U : Fin a → D∞ →ₛ D∞ →ₛ D∞ →ₛ D∞)
    (E : Fin a → ValEnv (n + 2) →ₛ D∞) (ρ : ValEnv n) (i x : D∞) :
    Dinf.elimFix a U E ρ i x = Dinf.dispatchNe a (fun k => ƛₛ v ↦
      E k (ρ ∷ i ∷ U k i (Dinf.elimFun (Dinf.methodsTest a E ρ) (Dinf.elimFix a U E ρ)) v)) x := by
  simp only [Dinf.elimFix, ScottContinuousF.mk_lam_apply]
  exact congrArg (fun f : D∞ →ₛ D∞ →ₛ D∞ => f i x) (ScottContinuous.lfp_fix _).symm

public theorem Dinf.elimFix_congr {ρ₁ : ValEnv n} {ρ₂ : ValEnv m}
    {E₁ : Fin a → ValEnv (n + 2) →ₛ D∞} {E₂ : Fin a → ValEnv (m + 2) →ₛ D∞}
    (hE : ∀ k i v, E₁ k (ρ₁ ∷ i ∷ v) = E₂ k (ρ₂ ∷ i ∷ v)) :
    Dinf.elimFix a U E₁ ρ₁ = Dinf.elimFix a U E₂ ρ₂ := by
  simp [Dinf.elimFix, Dinf.methodsTest, hE]

section
set_option hygiene false

scoped notation:max "⟦" Δ:51 " ∣ " t:51 "⟧ᵈ" => Tm.eval Δ t

@[simp, expose]
public def Tm.eval (Δ : ActionEnv s) : Tm s n → ValEnv n →ₛ D∞
  | # i => ƛₛ ρ ↦ ρ.get i
  | 𝓤 ℓ => ƛₛ _ ↦ Dinf.univ ℓ
  | Π̶ τ υ => ƛₛ ρ ↦ ⟦ Δ ∣ τ ⟧ᵈ ρ ⨾ ⟦ Δ ∣ υ ⟧ᵈ (ρ ∷ Dinf.ne) ⨾
      Dinf.pi (⟦ Δ ∣ τ ⟧ᵈ ρ) (ƛₛ d ↦ ⟦ Δ ∣ υ ⟧ᵈ (ρ ∷ d))
  | Σ̶ τ υ => ƛₛ ρ ↦ ⟦ Δ ∣ τ ⟧ᵈ ρ ⨾ ⟦ Δ ∣ υ ⟧ᵈ (ρ ∷ Dinf.ne) ⨾
      Dinf.sigma (⟦ Δ ∣ τ ⟧ᵈ ρ) (ƛₛ d ↦ ⟦ Δ ∣ υ ⟧ᵈ (ρ ∷ d))
  | ƛ t => ƛₛ ρ ↦ ⟦ Δ ∣ t ⟧ᵈ (ρ ∷ Dinf.ne) ⨾ Dinf.lam (ƛₛ d ↦ ⟦ Δ ∣ t ⟧ᵈ (ρ ∷ d))
  | .app f a => ƛₛ ρ ↦ ⟦ Δ ∣ a ⟧ᵈ ρ ⨾ Dinf.appNe (⟦ Δ ∣ f ⟧ᵈ ρ) (⟦ Δ ∣ a ⟧ᵈ ρ)
  | ⸨ a , b ⸩ => ƛₛ ρ ↦ ⟦ Δ ∣ a ⟧ᵈ ρ ⨾ ⟦ Δ ∣ b ⟧ᵈ ρ ⨾ Dinf.pair (⟦ Δ ∣ a ⟧ᵈ ρ) (⟦ Δ ∣ b ⟧ᵈ ρ)
  | pr₁ p => ƛₛ ρ ↦ Dinf.fstNe (⟦ Δ ∣ p ⟧ᵈ ρ)
  | pr₂ p => ƛₛ ρ ↦ Dinf.sndNe (⟦ Δ ∣ p ⟧ᵈ ρ)
  | Id τ a b => ƛₛ ρ ↦ ⟦ Δ ∣ τ ⟧ᵈ ρ ⨾ ⟦ Δ ∣ a ⟧ᵈ ρ ⨾ ⟦ Δ ∣ b ⟧ᵈ ρ ⨾
      Dinf.id (⟦ Δ ∣ τ ⟧ᵈ ρ) (⟦ Δ ∣ a ⟧ᵈ ρ) (⟦ Δ ∣ b ⟧ᵈ ρ)
  | refl => ƛₛ _ ↦ Dinf.refl
  | J d p => ƛₛ ρ ↦ ⟦ Δ ∣ d ⟧ᵈ ρ ⨾ Dinf.whenRefl (⟦ Δ ∣ p ⟧ᵈ ρ) (⟦ Δ ∣ d ⟧ᵈ ρ)
  | ⊤̶ => ƛₛ _ ↦ Dinf.top
  | ⋆ => ƛₛ _ ↦ Dinf.star
  | .topElim d t => ƛₛ ρ ↦ ⟦ Δ ∣ t ⟧ᵈ ρ ⨾ ⟦ Δ ∣ d ⟧ᵈ ρ
  | μ c a => ƛₛ ρ ↦ ⟦ Δ ∣ a ⟧ᵈ ρ ⨾ Dinf.mu c (⟦ Δ ∣ a ⟧ᵈ ρ)
  | .ctor _ k t => ƛₛ ρ ↦ ⟦ Δ ∣ t ⟧ᵈ ρ ⨾ Dinf.inj k (⟦ Δ ∣ t ⟧ᵈ ρ)
  | .elim c a e ix t => ƛₛ ρ ↦ Dinf.methodsTest a (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ ⨾ ⟦ Δ ∣ ix ⟧ᵈ ρ ⨾
      Dinf.elimFix a (Δ c a) (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ (⟦ Δ ∣ ix ⟧ᵈ ρ) (⟦ Δ ∣ t ⟧ᵈ ρ)

end

public theorem Tm.eval_rename (t : Tm s n) (r : Ren n m) (ρ : ValEnv m) :
    ⟦ Δ ∣ t.rename r ⟧ᵈ ρ = ⟦ Δ ∣ t ⟧ᵈ (ρ.rename r) := by
  induction t generalizing m
  case elim ihe ihj iht =>
    simp [iht, ihj, Dinf.methodsTest, ihe]
    exact congrArg (fun f : D∞ →ₛ D∞ →ₛ D∞ => _ ⨾ _ ⨾ f _ _)
      (Dinf.elimFix_congr fun k i v => by simp [ihe])
  all_goals simp_all

@[simp]
public theorem Tm.eval_weaken (t : Tm s n) (ρ : ValEnv n) (d : D∞) :
    ⟦ Δ ∣ ⇡ t ⟧ᵈ (ρ ∷ d) = ⟦ Δ ∣ t ⟧ᵈ ρ := by
  rw [Tm.weaken, Tm.eval_rename, Env.rename_succ_cons]

@[simp]
public theorem Tm.eval_castSucc_prepend (t : Tm s n) (v : D∞) (ρ : ValEnv n) :
    ⟦ Δ ∣ t.rename Ren.castSucc ⟧ᵈ (Env.prepend v ρ) = ⟦ Δ ∣ t ⟧ᵈ ρ := by
  rw [Tm.eval_rename, Env.rename_castSucc_prepend]

@[simp, expose]
public def Subst.eval (Δ : ActionEnv s) (σ : Subst n m s) (ρ : ValEnv m) : ValEnv n :=
  fun i => ⟦ Δ ∣ σ i.rev ⟧ᵈ ρ

@[simp]
theorem Subst.eval_lift_cons (σ : Subst n m s) (ρ : ValEnv m) (d : D∞) :
    σ.lift.eval Δ (ρ ∷ d) = σ.eval Δ ρ ∷ d := by
  ext i
  induction i using Fin.cases <;> simp [Subst.lift]

@[simp]
public theorem Tm.eval_subst (t : Tm s n) (σ : Subst n m s) (ρ : ValEnv m) :
    ⟦ Δ ∣ t.subst σ ⟧ᵈ ρ = ⟦ Δ ∣ t ⟧ᵈ (σ.eval Δ ρ) := by
  induction t generalizing m
  case elim ihe ihj iht =>
    simp [iht, ihj, Dinf.methodsTest, ihe]
    exact congrArg (fun f : D∞ →ₛ D∞ →ₛ D∞ => _ ⨾ _ ⨾ f _ _)
      (Dinf.elimFix_congr fun k i v => by simp [ihe])
  all_goals simp_all

@[simp]
public theorem Subst.eval_nil (ρ : ValEnv m) : (Subst.nil : Subst 0 m s).eval Δ ρ = ∅ :=
  funext fun i => i.elim0

@[simp]
public theorem Subst.eval_extend (θ : Subst n m s) (u : Tm s m) (ρ : ValEnv m) :
    (θ.extend u).eval Δ ρ = θ.eval Δ ρ ∷ ⟦ Δ ∣ u ⟧ᵈ ρ := by
  ext j
  induction j using Fin.cases <;> simp

@[simp]
public theorem Subst.eval_snoc (σ : Subst m n s) (F : Tm s n) (ρ : ValEnv n) :
    (σ.snoc F).eval Δ ρ = Env.prepend (⟦ Δ ∣ F ⟧ᵈ ρ) (σ.eval Δ ρ) := by
  funext i
  induction i using Fin.cases with
  | zero => simp [Env.prepend]
  | succ j => simp [Env.prepend, Fin.rev_succ]

@[simp]
public theorem Subst.eval_pair (X j : Tm s n) (ρ : ValEnv n) :
    (Subst.pair X j).eval Δ ρ = ∅ ∷ ⟦ Δ ∣ X ⟧ᵈ ρ ∷ ⟦ Δ ∣ j ⟧ᵈ ρ := by
  simp [Subst.pair]

@[simp]
public theorem Subst.eval_weaken (θ : Subst m m' s) (ρ : ValEnv m') (x : D∞) :
    θ.weaken.eval Δ (ρ ∷ x) = θ.eval Δ ρ := by
  ext j
  simp

@[simp]
public theorem Subst.eval_id (ρ : ValEnv n) : (Subst.id : Subst n n s).eval Δ ρ = ρ :=
  Env.ext fun i => by simp [Subst.id, Env.get]

@[simp]
public theorem Tm.eval_subst1 (t : Tm s (n + 1)) (u : Tm s n) (ρ : ValEnv n) :
    ⟦ Δ ∣ t [/ u ] ⟧ᵈ ρ = ⟦ Δ ∣ t ⟧ᵈ (ρ ∷ ⟦ Δ ∣ u ⟧ᵈ ρ) := by
  simp [Tm.subst1, Subst.single]

@[simp]
public theorem Tm.eval_subst2 (t : Tm s (n + 2)) (j u : Tm s n) (ρ : ValEnv n) :
    ⟦ Δ ∣ t [/ j , u ] ⟧ᵈ ρ = ⟦ Δ ∣ t ⟧ᵈ (ρ ∷ ⟦ Δ ∣ j ⟧ᵈ ρ ∷ ⟦ Δ ∣ u ⟧ᵈ ρ) := by
  simp [Tm.subst2, Subst.double]

public theorem Tm.eval_weakenUnder2 (t : Tm s (n + 2)) (ρ : ValEnv n) (k v a b : D∞) :
    ⟦ Δ ∣ t.weakenUnder2 ⟧ᵈ (ρ ∷ k ∷ v ∷ a ∷ b) = ⟦ Δ ∣ t ⟧ᵈ (ρ ∷ a ∷ b) := by
  have e : Env.rename (Ren.succ.comp Ren.succ) (ρ ∷ k ∷ v) = ρ := Env.ext fun i => by simp
  rw [Tm.weakenUnder2, Tm.eval_rename]
  simp [e]

public theorem Tm.eval_embed (h : s ≤ s') {Δ : ActionEnv s} {Δ' : ActionEnv s'}
    (hΔ : ∀ c, Δ' (Fin.castLE h c) = Δ c) (t : Tm s n) (ρ : ValEnv n) :
    ⟦ Δ' ∣ t.embed h ⟧ᵈ ρ = ⟦ Δ ∣ t ⟧ᵈ ρ := by
  induction t with
  | elim c' k e j t ihe ihj iht =>
    have he : ∀ i, ⟦ Δ' ∣ (e i).embed h ⟧ᵈ = ⟦ Δ ∣ e i ⟧ᵈ :=
      fun i => ScottContinuousF.ext (ihe i)
    simp [iht, ihj, he, hΔ]
  | _ => simp_all

@[expose]
public def Dinf.callNe : D∞ →ₛ D∞ →ₛ D∞ →ₛ D∞ :=
  ƛₛ r a y ↦ y ⨾ Dinf.appNe (a ⨾ Dinf.appNe r a) y

@[expose]
public def Dinf.upFn (g : D∞ →ₛ D∞ →ₛ D∞) : D∞ →ₛ D∞ →ₛ D∞ :=
  ƛₛ d y ↦ y ⨾ g d y ⨾ Dinf.pair y (g d y)

@[expose]
public def Dinf.downFn : D∞ →ₛ D∞ →ₛ D∞ :=
  ƛₛ _ y ↦ Dinf.fstNe y

@[simp, expose]
public def FamMap.eval (Δ : ActionEnv s) : FamMap s n → ValEnv n → D∞ →ₛ D∞ →ₛ D∞
  | .id,       _ => ƛₛ _ y ↦ y
  | .up r,     ρ => Dinf.upFn (Dinf.callNe (⟦ Δ ∣ r ⟧ᵈ ρ))
  | .down,     _ => Dinf.downFn
  | .comp g f, ρ => ƛₛ a y ↦ FamMap.eval Δ g ρ a (FamMap.eval Δ f ρ a y)

@[simp]
public theorem FamMap.eval_apply (f : FamMap s n) (a u : Tm s n) (ρ : ValEnv n) :
    ⟦ Δ ∣ f.apply a u ⟧ᵈ ρ = f.eval Δ ρ (⟦ Δ ∣ a ⟧ᵈ ρ) (⟦ Δ ∣ u ⟧ᵈ ρ) := by
  induction f generalizing u <;> simp_all [Dinf.upFn, Dinf.callNe, Dinf.downFn]

@[simp]
public theorem FamMap.eval_weaken (f : FamMap s n) (ρ : ValEnv n) (d : D∞) :
    f.weaken.eval Δ (ρ ∷ d) = f.eval Δ ρ := by
  induction f <;> simp_all

public abbrev Tm.ActDenTy : Nat → Type
  | 0 => Unit
  | m + 1 => Polarity → ValEnv m →ₛ (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞

@[expose]
public def Tm.actDenCore (Δ : ActionEnv s) : {n : Nat} → Tm s n → Tm.ActDenTy n
  | 0, _ => ()
  | m + 1, .app g a => fun p =>
      match p with
      | ⁺ =>
        match g.var? with
        | some x =>
          if x == Fin.last m then
            match a.strengthenLast? with
            | some a₀ => ƛₛ ρ f y ↦ f (⟦ Δ ∣ a₀ ⟧ᵈ ρ) y
            | none => ƛₛ _ _ y ↦ y
          else ƛₛ _ _ y ↦ y
        | none => ƛₛ _ _ y ↦ y
      | ⁻ => ƛₛ _ _ y ↦ y
  | m + 1, Π̶ τ υ => fun p =>
      if τ.hasVar (Fin.last m) || υ.hasVar (Fin.last (m + 1)) then
        have argF : ValEnv m →ₛ (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞ := Tm.actDenCore Δ τ p.flip
        have bodyF : ValEnv (m + 1) →ₛ (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞ := Tm.actDenCore Δ υ p
        ƛₛ ρ f g ↦
          bodyF (ρ ∷ Dinf.ne) f (argF ρ f Dinf.ne ⨾ Dinf.appNe g (argF ρ f Dinf.ne)) ⨾
            Dinf.lam (ƛₛ a ↦ bodyF (ρ ∷ a) f (argF ρ f a ⨾ Dinf.appNe g (argF ρ f a)))
      else ƛₛ _ _ y ↦ y
  | m + 1, Σ̶ τ υ => fun p =>
      if τ.hasVar (Fin.last m) || υ.hasVar (Fin.last (m + 1)) then
        have fstF : ValEnv m →ₛ (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞ := Tm.actDenCore Δ τ p
        have sndF : ValEnv (m + 1) →ₛ (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞ := Tm.actDenCore Δ υ p
        ƛₛ ρ f q ↦
          fstF ρ f (Dinf.fstNe q) ⨾ sndF (ρ ∷ Dinf.fstNe q) f (Dinf.sndNe q) ⨾
            Dinf.pair (fstF ρ f (Dinf.fstNe q)) (sndF (ρ ∷ Dinf.fstNe q) f (Dinf.sndNe q))
      else ƛₛ _ _ y ↦ y
  | _ + 1, _ => fun _ => ƛₛ _ _ y ↦ y
termination_by structural _ t => t

@[expose]
public def Tm.actDen (Δ : ActionEnv s) (p : Polarity) (B : Tm s (m + 1)) :
    ValEnv m →ₛ (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞ :=
  Tm.actDenCore Δ B p

@[simp]
public theorem Tm.actDen_app_var (Δ : ActionEnv s) (x : Fin (m + 1)) (a : Tm s (m + 1)) :
    Tm.actDen Δ ⁺ ((# x) a) =
      if x == Fin.last m then
        match a.strengthenLast? with
        | some a₀ => ƛₛ ρ f y ↦ f (⟦ Δ ∣ a₀ ⟧ᵈ ρ) y
        | none => ƛₛ _ _ y ↦ y
      else ƛₛ _ _ y ↦ y := by
  simp only [Tm.actDen, Tm.actDenCore, Tm.var?]

@[simp]
public theorem Tm.actDen_pi (Δ : ActionEnv s) (p : Polarity) (τ : Tm s (m + 1))
    (υ : Tm s (m + 2)) :
    Tm.actDen Δ p (Π̶ τ υ) =
      if τ.hasVar (Fin.last m) || υ.hasVar (Fin.last (m + 1)) then
        ƛₛ ρ f g ↦
          Tm.actDen Δ p υ (ρ ∷ Dinf.ne) f
              (Tm.actDen Δ p.flip τ ρ f Dinf.ne ⨾
                Dinf.appNe g (Tm.actDen Δ p.flip τ ρ f Dinf.ne)) ⨾
            Dinf.lam (ƛₛ a ↦
              Tm.actDen Δ p υ (ρ ∷ a) f
                (Tm.actDen Δ p.flip τ ρ f a ⨾
                  Dinf.appNe g (Tm.actDen Δ p.flip τ ρ f a)))
      else ƛₛ _ _ y ↦ y := rfl

@[simp]
public theorem Tm.actDen_sigma (Δ : ActionEnv s) (p : Polarity) (τ : Tm s (m + 1))
    (υ : Tm s (m + 2)) :
    Tm.actDen Δ p (Σ̶ τ υ) =
      if τ.hasVar (Fin.last m) || υ.hasVar (Fin.last (m + 1)) then
        ƛₛ ρ f q ↦
          Tm.actDen Δ p τ ρ f (Dinf.fstNe q) ⨾
            Tm.actDen Δ p υ (ρ ∷ Dinf.fstNe q) f (Dinf.sndNe q) ⨾
            Dinf.pair (Tm.actDen Δ p τ ρ f (Dinf.fstNe q))
              (Tm.actDen Δ p υ (ρ ∷ Dinf.fstNe q) f (Dinf.sndNe q))
      else ƛₛ _ _ y ↦ y := rfl

public theorem Tm.actDen_of_not_hasVar (p : Polarity) (B : Tm s (m + 1))
    (ρ : ValEnv m) (f : D∞ →ₛ D∞ →ₛ D∞) (y : D∞) (h : B.hasVar (Fin.last m) = false) :
    Tm.actDen Δ p B ρ f y = y := by
  cases B with
  | app g a =>
    cases p with
    | neg => rfl
    | pos =>
      cases g with
      | var x =>
        have hx : x ≠ Fin.last m := by simpa using (Bool.or_eq_false_iff.mp h).1
        simp [hx]
      | _ => rfl
  | pi τ υ =>
    simp only [Tm.hasVar, Fin.succ_last] at h
    simp [h]
  | sigma τ υ =>
    simp only [Tm.hasVar, Fin.succ_last] at h
    simp [h]
  | _ => rfl

@[simp]
public theorem Tm.actDen_rename_castSucc (p : Polarity) (A : Tm s m)
    (ρ : ValEnv m) (f : D∞ →ₛ D∞ →ₛ D∞) (y : D∞) :
    Tm.actDen Δ p (A.rename Ren.castSucc) ρ f y = y :=
  Tm.actDen_of_not_hasVar p _ ρ f y (Tm.hasVar_castSucc A)

public theorem Tm.actDen_rename_liftLast (r : Ren m k) (p : Polarity) (B : Tm s (m + 1))
    (ρ : ValEnv k) (f : D∞ →ₛ D∞ →ₛ D∞) (y : D∞) :
    Tm.actDen Δ p (B.rename r.liftLast) ρ f y = Tm.actDen Δ p B (ρ.rename r) f y := by
  cases B with
  | app g a =>
    cases p with
    | neg => rfl
    | pos =>
      cases g with
      | var x =>
        induction x using Fin.lastCases with
        | last => cases ha : a.strengthenLast? <;> simp [ha, Tm.eval_rename]
        | cast j =>
          have hne : (r j).castSucc ≠ Fin.last k := fun e =>
            Nat.ne_of_lt (r j).isLt (congrArg Fin.val e)
          have hne' : j.castSucc ≠ Fin.last m := fun e =>
            Nat.ne_of_lt j.isLt (congrArg Fin.val e)
          simp [hne, hne']
      | _ => rfl
  | pi τ υ =>
    cases hb : (τ.hasVar (Fin.last m) || υ.hasVar (Fin.last (m + 1))) with
    | false =>
      simp only [Tm.rename, Tm.actDen_pi, Ren.liftLast_lift, Tm.hasVar_rename_liftLast, hb,
        Bool.false_eq_true, ↓reduceIte, ScottContinuousF.mk_lam_apply]
    | true =>
      simp only [Tm.rename, Tm.actDen_pi, Ren.liftLast_lift, Tm.hasVar_rename_liftLast, hb,
        ↓reduceIte, ScottContinuousF.mk_lam_apply]
      have harg : ∀ a, Tm.actDen Δ p.flip (τ.rename r.liftLast) ρ f a =
          Tm.actDen Δ p.flip τ (ρ.rename r) f a :=
        fun a => Tm.actDen_rename_liftLast r p.flip τ ρ f a
      have hbody : ∀ a z, Tm.actDen Δ p (υ.rename r.lift.liftLast) (ρ ∷ a) f z =
          Tm.actDen Δ p υ (ρ.rename r ∷ a) f z := fun a z => by
        rw [Tm.actDen_rename_liftLast r.lift p υ (ρ ∷ a) f z, Env.rename_lift_cons]
      simp only [harg, hbody]
  | sigma τ υ =>
    cases hb : (τ.hasVar (Fin.last m) || υ.hasVar (Fin.last (m + 1))) with
    | false =>
      simp only [Tm.rename, Tm.actDen_sigma, Ren.liftLast_lift, Tm.hasVar_rename_liftLast, hb,
        Bool.false_eq_true, ↓reduceIte, ScottContinuousF.mk_lam_apply]
    | true =>
      simp only [Tm.rename, Tm.actDen_sigma, Ren.liftLast_lift, Tm.hasVar_rename_liftLast, hb,
        ↓reduceIte, ScottContinuousF.mk_lam_apply]
      rw [Tm.actDen_rename_liftLast r p τ ρ f (Dinf.fstNe y),
        Tm.actDen_rename_liftLast r.lift p υ (ρ ∷ Dinf.fstNe y) f (Dinf.sndNe y),
        Env.rename_lift_cons]
  | _ => rfl

@[simp]
public theorem Tm.actDen_weaken (p : Polarity) (B : Tm s (m + 1))
    (ρ : ValEnv m) (d : D∞) (f : D∞ →ₛ D∞ →ₛ D∞) (y : D∞) :
    Tm.actDen Δ p (⇡ B) (ρ ∷ d) f y = Tm.actDen Δ p B ρ f y := by
  simpa [Tm.weaken, Env.rename_succ_cons] using
    Tm.actDen_rename_liftLast (Δ := Δ) Ren.succ p B (ρ ∷ d) f y

public theorem Tm.actDen_embed (h : s ≤ s') {Δ : ActionEnv s} {Δ' : ActionEnv s'}
    (hΔ : ∀ c, Δ' (Fin.castLE h c) = Δ c) (p : Polarity) (B : Tm s (m + 1))
    (ρ : ValEnv m) (f : D∞ →ₛ D∞ →ₛ D∞) (y : D∞) :
    Tm.actDen Δ' p (B.embed h) ρ f y = Tm.actDen Δ p B ρ f y := by
  cases B with
  | app g a =>
    cases p with
    | neg => rfl
    | pos =>
      cases g with
      | var x =>
        simp only [Tm.embed, Tm.actDen_app_var, Tm.strengthenLast?_embed]
        split <;> cases ha : a.strengthenLast? <;> simp [Tm.eval_embed h hΔ]
      | _ => rfl
  | pi τ υ =>
    cases hb : (τ.hasVar (Fin.last m) || υ.hasVar (Fin.last (m + 1))) with
    | false => simp [hb]
    | true =>
      simp only [Tm.embed, Tm.actDen_pi, Tm.hasVar_embed, hb, ↓reduceIte,
        ScottContinuousF.mk_lam_apply]
      have hτ : ∀ a, Tm.actDen Δ' p.flip (τ.embed h) ρ f a = Tm.actDen Δ p.flip τ ρ f a :=
        fun a => Tm.actDen_embed h hΔ p.flip τ ρ f a
      have hυ : ∀ a z, Tm.actDen Δ' p (υ.embed h) (ρ ∷ a) f z = Tm.actDen Δ p υ (ρ ∷ a) f z :=
        fun a z => Tm.actDen_embed h hΔ p υ (ρ ∷ a) f z
      simp only [hτ, hυ]
  | sigma τ υ =>
    cases hb : (τ.hasVar (Fin.last m) || υ.hasVar (Fin.last (m + 1))) with
    | false => simp [hb]
    | true =>
      simp only [Tm.embed, Tm.actDen_sigma, Tm.hasVar_embed, hb, ↓reduceIte,
        ScottContinuousF.mk_lam_apply]
      rw [Tm.actDen_embed h hΔ p τ, Tm.actDen_embed h hΔ p υ]
  | _ => rfl

public theorem Tm.eval_act (p : Polarity) (B : Tm s (m + 1))
    (θ : Subst m n s) (f : FamMap s n) (t : Tm s n) (ρ : ValEnv n) :
    ⟦ Δ ∣ B.act p θ f t ⟧ᵈ ρ = Tm.actDen Δ p B (θ.eval Δ ρ) (f.eval Δ ρ) (⟦ Δ ∣ t ⟧ᵈ ρ) := by
  cases B with
  | app g a =>
    cases p with
    | neg => rfl
    | pos =>
      cases g with
      | var x =>
        simp only [Tm.act_app_var, Tm.actDen_app_var]
        split <;> cases ha : a.strengthenLast? <;> simp
      | _ => rfl
  | pi τ υ =>
    cases hb : (τ.hasVar (Fin.last m) || υ.hasVar (Fin.last (m + 1))) with
    | false => simp [hb]
    | true =>
      simp only [Tm.act_pi, Tm.actDen_pi, hb, ↓reduceIte, Tm.eval, ScottContinuousF.mk_lam_apply]
      have hstep : ∀ d : D∞,
          ⟦ Δ ∣ υ.act p θ.lift f.weaken (⇡ t (τ.act p.flip θ.weaken f.weaken # 0)) ⟧ᵈ (ρ ∷ d) =
            Tm.actDen Δ p υ (θ.eval Δ ρ ∷ d) (f.eval Δ ρ)
              (Tm.actDen Δ p.flip τ (θ.eval Δ ρ) (f.eval Δ ρ) d ⨾
                Dinf.appNe (⟦ Δ ∣ t ⟧ᵈ ρ) (Tm.actDen Δ p.flip τ (θ.eval Δ ρ) (f.eval Δ ρ) d)) :=
        fun d => by
          rw [Tm.eval_act p υ]
          simp only [Subst.eval_lift_cons, FamMap.eval_weaken, Tm.eval,
            ScottContinuousF.mk_lam_apply, Tm.eval_weaken]
          rw [Tm.eval_act p.flip τ]
          simp
      simp only [hstep]
  | sigma τ υ =>
    cases hb : (τ.hasVar (Fin.last m) || υ.hasVar (Fin.last (m + 1))) with
    | false => simp [hb]
    | true =>
      simp only [Tm.act_sigma, Tm.actDen_sigma, hb, ↓reduceIte, Tm.eval,
        ScottContinuousF.mk_lam_apply]
      rw [Tm.eval_act p τ, Tm.eval_act p υ]
      simp
  | _ => rfl

public theorem Tm.eval_map (B : Tm s (m + 1)) (θ : Subst m n s) (r t : Tm s n) (ρ : ValEnv n) :
    ⟦ Δ ∣ B.map θ r t ⟧ᵈ ρ =
      Tm.actDen Δ ⁺ B (θ.eval Δ ρ) (Dinf.upFn (Dinf.callNe (⟦ Δ ∣ r ⟧ᵈ ρ))) (⟦ Δ ∣ t ⟧ᵈ ρ) :=
  Tm.eval_act ⁺ B θ (.up r) t ρ

public theorem Tm.eval_comap (B : Tm s (m + 1)) (θ : Subst m n s) (t : Tm s n) (ρ : ValEnv n) :
    ⟦ Δ ∣ B.comap θ t ⟧ᵈ ρ =
      Tm.actDen Δ ⁺ B (θ.eval Δ ρ) Dinf.downFn (⟦ Δ ∣ t ⟧ᵈ ρ) :=
  Tm.eval_act ⁺ B θ .down t ρ

@[expose]
public def Entry.actionTm (E : Entry c) (k : Fin E.arity) : Tm c 3 :=
  (E.body k).map (Subst.nil.extend (# 2)) (# 1) (# 0)

@[expose]
public def Sig.action (Δ : Sig s) (c a : Nat) (k : Fin a) : D∞ →ₛ D∞ →ₛ D∞ →ₛ D∞ :=
  if hc : c < s then
    if ha : a = (Δ ⟨c, hc⟩).arity then
      ƛₛ j r u ↦ ⟦ (fun x : Fin c => Sig.action Δ x.val) ∣ (Δ ⟨c, hc⟩).actionTm (Fin.cast ha k) ⟧ᵈ
        (∅ ∷ j ∷ r ∷ u)
    else ƛₛ _ _ u ↦ u
  else ƛₛ _ _ u ↦ u
termination_by c
decreasing_by all_goals exact x.isLt

@[expose]
public def Sig.actions (Δ : Sig s) : ActionEnv k := fun c => Δ.action c.val

public scoped instance {Δ : Sig s} : CoeT (Sig s) Δ (ActionEnv k) := ⟨Δ.actions⟩

@[simp]
public theorem Tm.eval_fam (c : Fin s) (ρ : ValEnv n) :
    ⟦ Δ ∣ ƛ (μ c # 0) ⟧ᵈ ρ = Dinf.strictFam c := by
  simp [Dinf.strictFam, Dinf.seq_of_ne_bot]

public theorem Decl.eval_recursor (Δ : ActionEnv s) (D : Decl s)
    (e : Fin D.arity → Tm s (n + 2)) (ρ : ValEnv n) :
    ⟦ Δ ∣ D.recursor e ⟧ᵈ ρ = Dinf.elimFun (Dinf.methodsTest _ (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ)
      (Dinf.elimFix _ (Δ D.code D.arity) (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ) := by
  have hM : ∀ i x, Dinf.methodsTest _ (fun k => ⟦ Δ ∣ (e k).weakenUnder2 ⟧ᵈ) (ρ ∷ i ∷ x)
      = Dinf.methodsTest _ (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ := fun i x => by
    simp [Dinf.methodsTest, Tm.eval_weakenUnder2]
  have hR : ∀ i x, Dinf.elimFix _ (Δ D.code D.arity) (fun k => ⟦ Δ ∣ (e k).weakenUnder2 ⟧ᵈ)
      (ρ ∷ i ∷ x) = Dinf.elimFix _ (Δ D.code D.arity) (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ :=
    fun i x => Dinf.elimFix_congr fun k a v => by simp [Tm.eval_weakenUnder2]
  simp [Decl.recursor, hM, hR, Dinf.elimFun, Dinf.elimFix_eq _ _ _ _ _ Dinf.ne, Dinf.seq_assoc,
    Dinf.seq_of_ne_bot]

public theorem Dinf.callNe_elimFun (m : D∞) (g : D∞ →ₛ D∞ →ₛ D∞) (a y : D∞) :
    Dinf.callNe (Dinf.elimFun m g) a y = m ⨾ a ⨾ y ⨾ g a y := by
  simp only [Dinf.callNe, Dinf.elimFun, ScottContinuousF.mk_lam_apply]
  by_cases hm : m = ⊥
  · simp [hm]
  by_cases ha : a = ⊥
  · simp [ha]
  by_cases hy : y = ⊥
  · simp [hy]
  simp [Dinf.seq_of_ne_bot hm, Dinf.seq_of_ne_bot ha, Dinf.seq_of_ne_bot hy, Dinf.appNe_lam]

public theorem Sig.eval_recursor (Δ : Sig s) (c : Fin s) (e : Fin Δ[c].arity → Tm s (n + 2))
    (ρ : ValEnv n) :
    ⟦ Δ ∣ Δ[c].recursor e ⟧ᵈ ρ = Dinf.elimFun (Dinf.methodsTest _ (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ)
      (Dinf.elimFix _ ((Δ : ActionEnv s) c Δ[c].arity) (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ) :=
  Decl.eval_recursor _ _ e ρ

public theorem Sig.actions_sem (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity) (i r u : D∞) :
    (Δ : ActionEnv k) c (Δ.prefix hk)[c].arity j i r u
      = Tm.actDen Δ ⁺ ((Δ (Fin.castLE hk c)).body j) (∅ ∷ i)
          (Dinf.upFn (Dinf.callNe r)) u := by
  have hc := lt_of_lt_of_le c.isLt hk
  simp only [Sig.actions, Sig.action, dite_eq_left hc,
    dite_eq_left (show (Δ.prefix hk)[c].arity = (Δ ⟨c, hc⟩).arity from rfl),
    ScottContinuousF.mk_lam_apply, Entry.actionTm]
  refine (Tm.eval_map ..).trans ?_
  rw [show (fun x : Fin c => Sig.action Δ x.val) = Δ.actions from rfl]
  simp
  rfl

end

end Normalization
