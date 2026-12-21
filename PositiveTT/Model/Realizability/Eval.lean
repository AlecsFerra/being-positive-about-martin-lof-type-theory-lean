module

public import PositiveTT.Domains.Dinf
public import PositiveTT.Model.Env
public import PositiveTT.Syntax.Signature
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties

namespace Realizability

open Realizability

noncomputable section

@[expose]
public noncomputable def Dinf.fam (a : Nat) : D∞ := Dinf.lam (Dinf.mu a)

@[simp]
public theorem Dinf.app_fam (c : Nat) (d : D∞) : Dinf.app (Dinf.fam c) d = Dinf.mu c d :=
  Dinf.app_lam _ d

@[expose]
public noncomputable def Dinf.call : D∞ →ₛ D∞ →ₛ D∞ →ₛ D∞ := ƛₛ r k x ↦ Dinf.app (Dinf.app r k) x

@[simp]
public theorem Dinf.call_apply (r k x : D∞) : Dinf.call r k x = Dinf.app (Dinf.app r k) x := rfl

@[expose]
public def Dinf.up : (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞ →ₛ D∞ :=
  ƛₛ g d y ↦ Dinf.pair y (g d y)

@[simp]
public theorem Dinf.up_apply (g : D∞ →ₛ D∞ →ₛ D∞) (d y : D∞) :
    Dinf.up g d y = Dinf.pair y (g d y) := rfl

@[expose]
public def Dinf.down : D∞ →ₛ D∞ →ₛ D∞ :=
  ƛₛ _ y ↦ Dinf.fst y

@[simp]
public theorem Dinf.down_apply (d y : D∞) : Dinf.down d y = Dinf.fst y := rfl

@[expose]
public def DescEnv (s : Nat) : Type :=
  Fin s → (a : Nat) → Fin a → D∞ →ₛ (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞

@[expose]
public def Dinf.recursor (a : Nat) (Φ : Fin a → D∞ →ₛ (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞)
    (E : Fin a → ValEnv (n + 2) →ₛ D∞) : ValEnv n →ₛ (D∞ →ₛ D∞ →ₛ D∞) :=
  ƛₛ ρ ↦ ScottContinuous.lfp (ƛₛ g k x ↦
    Dinf.dispatch a (fun c => ƛₛ v ↦ E c (ρ ∷ k ∷ Φ c k g v)) x)

public theorem Dinf.recursor_fix (a : Nat) (Φ : Fin a → D∞ →ₛ (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞)
    (E : Fin a → ValEnv (n + 2) →ₛ D∞) (ρ : ValEnv n) (k x : D∞) :
    Dinf.recursor a Φ E ρ k x = Dinf.dispatch a (fun c => ƛₛ v ↦
      E c (ρ ∷ k ∷ Φ c k (Dinf.recursor a Φ E ρ) v)) x := by
  simp [Dinf.recursor]
  exact congrArg (fun f : D∞ →ₛ D∞ →ₛ D∞ => f k x) (ScottContinuous.lfp_fix _).symm

public theorem Dinf.recursor_congr {ρ₁ : ValEnv n} {ρ₂ : ValEnv m}
    {E₁ : Fin a → ValEnv (n + 2) →ₛ D∞} {E₂ : Fin a → ValEnv (m + 2) →ₛ D∞}
    (hE : ∀ c k v, E₁ c (ρ₁ ∷ k ∷ v) = E₂ c (ρ₂ ∷ k ∷ v)) :
    Dinf.recursor a Φ E₁ ρ₁ = Dinf.recursor a Φ E₂ ρ₂ := by
  simp [Dinf.recursor, hE]

section
set_option hygiene false

scoped notation:max "⟦" Δ:51 " ∣ " t:51 "⟧ᵈ" => Tm.eval Δ t

@[simp, expose]
public def Tm.eval (Δ : DescEnv s) : Tm s n → ValEnv n →ₛ D∞
  | # i => ƛₛ ρ ↦ ρ.get i
  | 𝓤 ℓ => ƛₛ _ ↦ Dinf.univ ℓ
  | Π̶ τ υ => ƛₛ ρ ↦ Dinf.pi (⟦ Δ ∣ τ ⟧ᵈ ρ) (ƛₛ d ↦ ⟦ Δ ∣ υ ⟧ᵈ (ρ ∷ d))
  | Σ̶ τ υ => ƛₛ ρ ↦ Dinf.sigma (⟦ Δ ∣ τ ⟧ᵈ ρ) (ƛₛ d ↦ ⟦ Δ ∣ υ ⟧ᵈ (ρ ∷ d))
  | ƛ t => ƛₛ ρ ↦ Dinf.lam (ƛₛ d ↦ ⟦ Δ ∣ t ⟧ᵈ (ρ ∷ d))
  | ⸨ a , b ⸩ => ƛₛ ρ ↦ Dinf.pair (⟦ Δ ∣ a ⟧ᵈ ρ) (⟦ Δ ∣ b ⟧ᵈ ρ)
  | Id τ a b => ƛₛ ρ ↦ Dinf.id (⟦ Δ ∣ τ ⟧ᵈ ρ) (⟦ Δ ∣ a ⟧ᵈ ρ) (⟦ Δ ∣ b ⟧ᵈ ρ)
  | ⊤̶ => ƛₛ _ ↦ Dinf.top
  | ⋆ => ƛₛ _ ↦ Dinf.star
  | Tm.topElim d _ => ƛₛ ρ ↦ ⟦ Δ ∣ d ⟧ᵈ ρ
  | refl => ƛₛ _ ↦ Dinf.refl
  | J d _ => ƛₛ ρ ↦ ⟦ Δ ∣ d ⟧ᵈ ρ
  | pr₁ p => ƛₛ ρ ↦ Dinf.fst (⟦ Δ ∣ p ⟧ᵈ ρ)
  | pr₂ p => ƛₛ ρ ↦ Dinf.snd (⟦ Δ ∣ p ⟧ᵈ ρ)
  | .app t₁ t₂ => ƛₛ ρ ↦ Dinf.app (⟦ Δ ∣ t₁ ⟧ᵈ ρ) (⟦ Δ ∣ t₂ ⟧ᵈ ρ)
  | μ c a => ƛₛ ρ ↦ Dinf.mu c (⟦ Δ ∣ a ⟧ᵈ ρ)
  | .ctor _ k t => ƛₛ ρ ↦ Dinf.inj k (⟦ Δ ∣ t ⟧ᵈ ρ)
  | .elim c a e ix t => ƛₛ ρ ↦
    Dinf.recursor a (Δ c a) (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ (⟦ Δ ∣ ix ⟧ᵈ ρ) (⟦ Δ ∣ t ⟧ᵈ ρ)

end

public theorem Tm.eval_rename (t : Tm s n) (r : Ren n m) (ρ : ValEnv m) :
    ⟦ Δ ∣ t.rename r ⟧ᵈ ρ = ⟦ Δ ∣ t ⟧ᵈ (ρ.rename r) := by
  induction t generalizing m
  case elim ihe ihj iht =>
    simp [iht, ihj]
    exact congrArg (fun f : D∞ →ₛ D∞ →ₛ D∞ => f _ _)
      (Dinf.recursor_congr fun c k v => by simp [ihe])
  all_goals simp_all

@[simp]
public theorem Tm.eval_weaken (t : Tm s n) (ρ : ValEnv n) (d : D∞) :
    ⟦ Δ ∣ ⇡ t ⟧ᵈ (ρ ∷ d) = ⟦ Δ ∣ t ⟧ᵈ ρ := by
  rw [Tm.weaken, Tm.eval_rename, Env.rename_succ_cons]

@[simp]
public theorem Tm.eval_castSucc_prepend (A : Tm s n) (v : D∞) (ρ : ValEnv n) :
    ⟦ Δ ∣ A.rename Ren.castSucc ⟧ᵈ (Env.prepend v ρ) = ⟦ Δ ∣ A ⟧ᵈ ρ := by
  rw [Tm.eval_rename, Env.rename_castSucc_prepend]

@[simp, expose]
public def Subst.eval (Δ : DescEnv s) (σ : Subst n m s) (ρ : ValEnv m) : ValEnv n :=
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
    simp [iht, ihj]
    exact congrArg (fun f : D∞ →ₛ D∞ →ₛ D∞ => f _ _)
      (Dinf.recursor_congr fun c k v => by simp [ihe])
  all_goals simp_all

@[simp]
public theorem Subst.eval_nil (ρ : ValEnv m) : (Subst.nil : Subst 0 m s).eval Δ ρ = ∅ :=
  Env.ext fun i => i.elim0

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
public theorem Subst.eval_weaken (θ : Subst m m' s) (ρ : ValEnv m') (x : D∞) :
    θ.weaken.eval Δ (ρ ∷ x) = θ.eval Δ ρ := by
  ext j
  simp

@[simp]
public theorem Subst.eval_pair (X j : Tm s n) (ρ : ValEnv n) :
    (Subst.pair X j).eval Δ ρ = ∅ ∷ ⟦ Δ ∣ X ⟧ᵈ ρ ∷ ⟦ Δ ∣ j ⟧ᵈ ρ := by
  ext i
  match i with
  | 0 => rfl
  | 1 => rfl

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

public theorem Tm.eval_embed (h : s ≤ s') {Δ : DescEnv s} {Δ' : DescEnv s'}
    (hΔ : ∀ c, Δ' (Fin.castLE h c) = Δ c) (t : Tm s n) (ρ : ValEnv n) :
    ⟦ Δ' ∣ t.embed h ⟧ᵈ ρ = ⟦ Δ ∣ t ⟧ᵈ ρ := by
  induction t with
  | mu c' a iha => simp [iha]
  | elim c' k e j t ihe ihj iht =>
    have he : ∀ i, ⟦ Δ' ∣ (e i).embed h ⟧ᵈ = ⟦ Δ ∣ e i ⟧ᵈ :=
      fun i => ScottContinuousF.ext (ihe i)
    simp [iht, ihj, he, hΔ]
  | _ => simp_all

@[simp, expose]
public def FamMap.eval (Δ : DescEnv s) : FamMap s n → ValEnv n →ₛ D∞ →ₛ D∞ →ₛ D∞
  | .id       => ƛₛ _ _ y ↦ y
  | .up r     => ƛₛ ρ ↦ Dinf.up (Dinf.call (⟦ Δ ∣ r ⟧ᵈ ρ))
  | .down     => ƛₛ _ ↦ Dinf.down
  | .comp g f => ƛₛ ρ d y ↦ FamMap.eval Δ g ρ d (FamMap.eval Δ f ρ d y)

@[simp]
public theorem FamMap.eval_apply (f : FamMap s n) (a u : Tm s n) (ρ : ValEnv n) :
    ⟦ Δ ∣ f.apply a u ⟧ᵈ ρ = f.eval Δ ρ (⟦ Δ ∣ a ⟧ᵈ ρ) (⟦ Δ ∣ u ⟧ᵈ ρ) := by
  induction f generalizing u <;> simp_all

@[simp]
public theorem FamMap.eval_weaken (f : FamMap s n) (ρ : ValEnv n) (d : D∞) :
    f.weaken.eval Δ (ρ ∷ d) = f.eval Δ ρ := by
  induction f with
  | comp g f ihg ihf =>
    refine ScottContinuousF.ext fun a => ScottContinuousF.ext fun y => ?_
    simp [ihg, ihf]
  | _ => simp

@[expose]
public def Tm.actDen (Δ : DescEnv s) (p : Polarity) : {m : Nat} → Tm s (m + 1) →
    ValEnv m →ₛ (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞
  | m, .app g a =>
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
  | _, Π̶ τ υ =>
    if τ.strengthenLast?.isNone || υ.strengthenLast?.isNone then
      ƛₛ ρ f g ↦ Dinf.lam (ƛₛ a ↦
        Tm.actDen Δ p υ (ρ ∷ a) f (Dinf.app g (Tm.actDen Δ p.flip τ ρ f a)))
    else ƛₛ _ _ y ↦ y
  | _, Σ̶ τ υ =>
    if τ.strengthenLast?.isNone || υ.strengthenLast?.isNone then
      ƛₛ ρ f q ↦ Dinf.pair (Tm.actDen Δ p τ ρ f (Dinf.fst q))
        (Tm.actDen Δ p υ (ρ ∷ Dinf.fst q) f (Dinf.snd q))
    else ƛₛ _ _ y ↦ y
  | _, _ => ƛₛ _ _ y ↦ y
termination_by _ B => sizeOf B

@[simp]
public theorem Tm.actDen_app_var (x : Fin (m + 1)) (a : Tm s (m + 1)) :
    Tm.actDen Δ ⁺ ((# x) a) =
      if x == Fin.last m then
        match a.strengthenLast? with
        | some a₀ => ƛₛ ρ f y ↦ f (⟦ Δ ∣ a₀ ⟧ᵈ ρ) y
        | none => ƛₛ _ _ y ↦ y
      else ƛₛ _ _ y ↦ y := by
  rw [Tm.actDen]
  simp only [Tm.var?]
  cases a.strengthenLast? <;> rfl

@[simp]
public theorem Tm.actDen_pi (p : Polarity) (τ : Tm s (m + 1)) (υ : Tm s (m + 2)) :
    Tm.actDen Δ p (Π̶ τ υ) =
      if τ.strengthenLast?.isNone || υ.strengthenLast?.isNone then
        ƛₛ ρ f g ↦ Dinf.lam (ƛₛ a ↦
          Tm.actDen Δ p υ (ρ ∷ a) f (Dinf.app g (Tm.actDen Δ p.flip τ ρ f a)))
      else ƛₛ _ _ y ↦ y := by
  rw [Tm.actDen]

@[simp]
public theorem Tm.actDen_sigma (p : Polarity) (τ : Tm s (m + 1)) (υ : Tm s (m + 2)) :
    Tm.actDen Δ p (Σ̶ τ υ) =
      if τ.strengthenLast?.isNone || υ.strengthenLast?.isNone then
        ƛₛ ρ f q ↦ Dinf.pair (Tm.actDen Δ p τ ρ f (Dinf.fst q))
          (Tm.actDen Δ p υ (ρ ∷ Dinf.fst q) f (Dinf.snd q))
      else ƛₛ _ _ y ↦ y := by
  rw [Tm.actDen]

@[expose]
public def Sig.desc (Δ : Sig s) (c a : Nat) (j : Fin a) :
    D∞ →ₛ (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞ :=
  if hc : c < s then
    if ha : a = (Δ ⟨c, hc⟩).arity then
      ƛₛ d g ↦ Tm.actDen (fun x : Fin c => Sig.desc Δ x.val) ⁺
        ((Δ ⟨c, hc⟩).body (Fin.cast ha j)) (∅ ∷ d) (Dinf.up g)
    else ƛₛ _ _ y ↦ y
  else ƛₛ _ _ y ↦ y
termination_by c
decreasing_by all_goals exact x.isLt

@[expose]
public def Sig.descEnv (Δ : Sig s) : DescEnv k := fun c => Δ.desc c.val

public scoped instance {Δ : Sig s} : CoeT (Sig s) Δ (DescEnv k) := ⟨Δ.descEnv⟩

public theorem Sig.descEnv_body (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity) (d : D∞) (g : D∞ →ₛ D∞ →ₛ D∞) :
    Δ.descEnv c (Δ.prefix hk)[c].arity j d g
      = Tm.actDen Δ ⁺ ((Δ (Fin.castLE hk c)).body j) (∅ ∷ d) (Dinf.up g) := by
  rw [Sig.descEnv, Sig.desc, dite_eq_left (lt_of_lt_of_le c.isLt hk),
    dite_eq_left (show (Δ.prefix hk)[c].arity = (Δ ⟨c, lt_of_lt_of_le c.isLt hk⟩).arity from rfl)]
  rfl

@[simp]
public theorem Tm.actDen_rename_castSucc (p : Polarity) (A : Tm s m)
    (ρ : ValEnv m) (f : D∞ →ₛ D∞ →ₛ D∞) (y : D∞) :
    Tm.actDen Δ p (A.rename Ren.castSucc) ρ f y = y := by
  cases A with
  | app g a =>
    cases p with
    | neg => simp [Tm.actDen]
    | pos =>
      cases g with
      | var x =>
        have hx : x.castSucc ≠ Fin.last m := fun e =>
          Nat.ne_of_lt x.isLt (congrArg Fin.val e)
        simp [hx]
      | _ => simp [Tm.actDen]
  | pi _ _ => simp
  | sigma _ _ => simp
  | _ => simp [Tm.actDen]

public theorem Tm.actDen_of_strengthenLast? {Δ : DescEnv s} {p : Polarity} {B : Tm s (m + 1)}
    {B₀ : Tm s m} {ρ : ValEnv m} {f : D∞ →ₛ D∞ →ₛ D∞} {y : D∞}
    (h : B.strengthenLast? = some B₀) :
    Tm.actDen Δ p B ρ f y = y := by
  rw [← (Tm.strengthenLast?_eq_some_iff B B₀).mp h]
  exact Tm.actDen_rename_castSucc p B₀ ρ f y

public theorem Tm.actDen_rename_liftLast (r : Ren m k) (p : Polarity)
    (B : Tm s (m + 1)) (ρ : ValEnv k) (f : D∞ →ₛ D∞ →ₛ D∞) (y : D∞) :
    Tm.actDen Δ p (B.rename r.liftLast) ρ f y = Tm.actDen Δ p B (ρ.rename r) f y := by
  cases B with
  | app g a =>
    cases p with
    | neg => simp [Tm.actDen]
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
      | _ => simp [Tm.actDen]
  | pi τ υ =>
    cases hb : (τ.strengthenLast?.isNone || υ.strengthenLast?.isNone) with
    | false =>
      simp only [Tm.rename, Tm.actDen_pi, Ren.liftLast_lift, Tm.strengthenLast?_rename_liftLast,
        Option.isNone_map, hb, Bool.false_eq_true, ↓reduceIte, ScottContinuousF.mk_lam_apply]
    | true =>
      simp only [Tm.rename, Tm.actDen_pi, Ren.liftLast_lift, Tm.strengthenLast?_rename_liftLast,
        Option.isNone_map, hb, ↓reduceIte, ScottContinuousF.mk_lam_apply]
      refine congrArg Dinf.lam (ScottContinuousF.ext fun a => ?_)
      simp only [ScottContinuousF.mk_lam_apply]
      rw [Tm.actDen_rename_liftLast r.lift p υ, Tm.actDen_rename_liftLast r p.flip τ,
        Env.rename_lift_cons]
  | sigma τ υ =>
    cases hb : (τ.strengthenLast?.isNone || υ.strengthenLast?.isNone) with
    | false =>
      simp only [Tm.rename, Tm.actDen_sigma, Ren.liftLast_lift, Tm.strengthenLast?_rename_liftLast,
        Option.isNone_map, hb, Bool.false_eq_true, ↓reduceIte, ScottContinuousF.mk_lam_apply]
    | true =>
      simp only [Tm.rename, Tm.actDen_sigma, Ren.liftLast_lift, Tm.strengthenLast?_rename_liftLast,
        Option.isNone_map, hb, ↓reduceIte, ScottContinuousF.mk_lam_apply]
      rw [Tm.actDen_rename_liftLast r p τ, Tm.actDen_rename_liftLast r.lift p υ,
        Env.rename_lift_cons]
  | _ => simp [Tm.actDen]

@[simp]
public theorem Tm.actDen_weaken (p : Polarity) (B : Tm s (m + 1))
    (ρ : ValEnv m) (d : D∞) (f : D∞ →ₛ D∞ →ₛ D∞) (y : D∞) :
    Tm.actDen Δ p (⇡ B) (ρ ∷ d) f y = Tm.actDen Δ p B ρ f y := by
  simpa [Tm.weaken, Env.rename_succ_cons] using
    Tm.actDen_rename_liftLast (Δ := Δ) Ren.succ p B (ρ ∷ d) f y

public theorem Tm.actDen_embed (h : s ≤ s') {Δ : DescEnv s} {Δ' : DescEnv s'}
    (hΔ : ∀ c, Δ' (Fin.castLE h c) = Δ c) (p : Polarity) (B : Tm s (m + 1))
    (ρ : ValEnv m) (f : D∞ →ₛ D∞ →ₛ D∞) (y : D∞) :
    Tm.actDen Δ' p (B.embed h) ρ f y = Tm.actDen Δ p B ρ f y := by
  cases B with
  | app g a =>
    cases p with
    | neg => simp [Tm.actDen]
    | pos =>
      cases g with
      | var x =>
        simp only [Tm.embed, Tm.actDen_app_var, Tm.strengthenLast?_embed]
        split <;> cases ha : a.strengthenLast? <;> simp [Tm.eval_embed h hΔ]
      | _ => simp [Tm.actDen]
  | pi τ υ =>
    cases hb : (τ.strengthenLast?.isNone || υ.strengthenLast?.isNone) with
    | false => simp [hb]
    | true =>
      simp only [Tm.embed, Tm.actDen_pi, Tm.strengthenLast?_embed, Option.isNone_map, hb,
        ↓reduceIte, ScottContinuousF.mk_lam_apply]
      refine congrArg Dinf.lam (ScottContinuousF.ext fun a => ?_)
      simp only [ScottContinuousF.mk_lam_apply]
      rw [Tm.actDen_embed h hΔ _ υ, Tm.actDen_embed h hΔ _ τ]
  | sigma τ υ =>
    cases hb : (τ.strengthenLast?.isNone || υ.strengthenLast?.isNone) with
    | false => simp [hb]
    | true =>
      simp only [Tm.embed, Tm.actDen_sigma, Tm.strengthenLast?_embed, Option.isNone_map, hb,
        ↓reduceIte, ScottContinuousF.mk_lam_apply]
      rw [Tm.actDen_embed h hΔ _ τ, Tm.actDen_embed h hΔ _ υ]
  | _ => simp [Tm.actDen]

public theorem Tm.eval_act (p : Polarity) (B : Tm s (m + 1))
    (θ : Subst m n s) (f : FamMap s n) (u : Tm s n) (ρ : ValEnv n) :
    ⟦ Δ ∣ B.act p θ f u ⟧ᵈ ρ =
      Tm.actDen Δ p B (θ.eval Δ ρ) (f.eval Δ ρ) (⟦ Δ ∣ u ⟧ᵈ ρ) := by
  cases B with
  | app g a =>
    cases p with
    | neg => simp [Tm.act, Tm.actCore, Tm.actDen]
    | pos =>
      cases g with
      | var x =>
        simp only [Tm.act_app_var, Tm.actDen_app_var]
        split <;> cases ha : a.strengthenLast? <;> simp
      | _ => simp [Tm.act, Tm.actCore, Tm.actDen]
  | pi τ υ =>
    cases hb : (τ.strengthenLast?.isNone || υ.strengthenLast?.isNone) with
    | false => simp [hb]
    | true =>
      simp only [Tm.act_pi, Tm.actDen_pi, hb, ↓reduceIte, Tm.eval, ScottContinuousF.mk_lam_apply]
      refine congrArg Dinf.lam (ScottContinuousF.ext fun a => ?_)
      simp only [ScottContinuousF.mk_lam_apply]
      rw [Tm.eval_act p υ θ.lift f.weaken _ (ρ ∷ a), Subst.eval_lift_cons, FamMap.eval_weaken]
      simp only [Tm.eval, ScottContinuousF.mk_lam_apply, Tm.eval_weaken]
      rw [Tm.eval_act p.flip τ θ.weaken f.weaken (# 0) (ρ ∷ a)]
      simp
  | sigma τ υ =>
    cases hb : (τ.strengthenLast?.isNone || υ.strengthenLast?.isNone) with
    | false => simp [hb]
    | true =>
      simp only [Tm.act_sigma, Tm.actDen_sigma, hb, ↓reduceIte, Tm.eval,
        ScottContinuousF.mk_lam_apply]
      rw [Tm.eval_act p τ θ f (pr₁ u) ρ, Tm.eval_act p υ (θ.extend (pr₁ u)) f (pr₂ u) ρ]
      simp
  | _ => simp [Tm.act, Tm.actCore, Tm.actDen]

public theorem Tm.eval_map (B : Tm s (m + 1)) (θ : Subst m n s)
    (r u : Tm s n) (ρ : ValEnv n) :
    ⟦ Δ ∣ B.map θ r u ⟧ᵈ ρ =
      Tm.actDen Δ ⁺ B (θ.eval Δ ρ) (Dinf.up (Dinf.call (⟦ Δ ∣ r ⟧ᵈ ρ))) (⟦ Δ ∣ u ⟧ᵈ ρ) :=
  Tm.eval_act ⁺ B θ (.up r) u ρ

public theorem Tm.eval_comap (B : Tm s (m + 1)) (θ : Subst m n s)
    (u : Tm s n) (ρ : ValEnv n) :
    ⟦ Δ ∣ B.comap θ u ⟧ᵈ ρ =
      Tm.actDen Δ ⁺ B (θ.eval Δ ρ) Dinf.down (⟦ Δ ∣ u ⟧ᵈ ρ) :=
  Tm.eval_act ⁺ B θ .down u ρ

end

end Realizability
