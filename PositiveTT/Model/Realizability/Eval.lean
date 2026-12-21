module

public import PositiveTT.Domains.Dinf
public import Mathlib.Data.Finset.Lattice.Fold
public import PositiveTT.Model.Env
public import PositiveTT.Syntax.Signature
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Syntax.SignatureProperties

namespace Realizability

open Realizability

noncomputable section

@[expose]
public noncomputable def Dinf.fam (a : Nat) : D∞ := Dinf.lam (Dinf.mu a)

@[simp]
public theorem Dinf.app_fam (c : Nat) (d : D∞) : Dinf.app (Dinf.fam c) d = Dinf.mu c d :=
  Dinf.app_lam _ d

@[expose]
public noncomputable def Dinf.graph : (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞ →ₛ D∞ :=
  ƛₛ g d y ↦ Dinf.pair y (g d y)

@[expose]
public def DescEnv (s : Nat) : Type :=
  Fin s → (a : Nat) → Fin a → ValEnv 1 →ₛ (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞

@[expose]
public def Dinf.recursor (a : Nat) (Φ : Fin a → ValEnv 1 →ₛ (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞)
    (E : Fin a → ValEnv (n + 2) →ₛ D∞) : ValEnv n →ₛ (D∞ →ₛ D∞ →ₛ D∞) :=
  ƛₛ ρ ↦ ScottContinuous.lfp (ƛₛ g k x ↦
    Dinf.dispatch a (fun c => ƛₛ v ↦ E c (ρ ∷ k ∷ Φ c (∅ ∷ k) (Dinf.graph g) v)) x)

public theorem Dinf.recursor_fix (a : Nat) (Φ : Fin a → ValEnv 1 →ₛ (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞)
    (E : Fin a → ValEnv (n + 2) →ₛ D∞) (ρ : ValEnv n) (k x : D∞) :
    Dinf.recursor a Φ E ρ k x = Dinf.dispatch a (fun c => ƛₛ v ↦
      E c (ρ ∷ k ∷ Φ c (∅ ∷ k) (Dinf.graph (Dinf.recursor a Φ E ρ)) v)) x := by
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
  | .ctor c k t => ƛₛ ρ ↦ Dinf.inj c k (⟦ Δ ∣ t ⟧ᵈ ρ)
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

public theorem Tm.eval_agree (t : Tm s n) (h : t.occurs i = false) (hρ : Env.Agree i ρ σ) :
    ⟦ Δ ∣ t ⟧ᵈ ρ = ⟦ Δ ∣ t ⟧ᵈ σ := by
  induction t with
  | var x => exact hρ x (by simpa using h)
  | pi τ υ ihτ ihυ =>
    simp at h
    simp [ihτ h.1 hρ, fun d => ihυ h.2 (hρ.cons d)]
  | sigma τ υ ihτ ihυ =>
    simp at h
    simp [ihτ h.1 hρ, fun d => ihυ h.2 (hρ.cons d)]
  | lam t ih =>
    simp at h
    simp [fun d => ih h (hρ.cons d)]
  | elim c a e ix t ihe ihj iht =>
    simp at h
    simp [ihj h.1.2 hρ, iht h.2 hρ]
    exact congrArg (fun f : D∞ →ₛ D∞ →ₛ D∞ => f _ _)
      (Dinf.recursor_congr fun k d v => ihe k (h.1.1 k) ((hρ.cons d).cons v))
  | app _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | j _ _ ih₁ ih₂ | topElim _ _ ih₁ ih₂ =>
    simp at h
    simp [ih₁ h.1 hρ, ih₂ h.2 hρ]
  | fst _ ih | snd _ ih | mu _ _ ih | ctor _ _ _ ih =>
    simp at h
    simp [ih h hρ]
  | id _ _ _ ih₁ ih₂ ih₃ =>
    simp at h
    simp [ih₁ h.1.1 hρ, ih₂ h.1.2 hρ, ih₃ h.2 hρ]
  | _ => simp

@[simp]
public theorem Tm.eval_weaken (t : Tm s n) (ρ : ValEnv n) (d : D∞) :
    ⟦ Δ ∣ ⇡ t ⟧ᵈ (ρ ∷ d) = ⟦ Δ ∣ t ⟧ᵈ ρ := by
  simp [Tm.weaken, Tm.eval_rename, Env.rename_succ_cons]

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
theorem Subst.eval_extend (θ : Subst n m s) (u : Tm s m) (ρ : ValEnv m) :
    (θ.extend u).eval Δ ρ = θ.eval Δ ρ ∷ ⟦ Δ ∣ u ⟧ᵈ ρ := by
  ext j
  induction j using Fin.cases <;> simp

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
  simp [Tm.weakenUnder2, Tm.eval_rename, e]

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

section
set_option hygiene false

scoped notation:max "⟦" Δ:51 " ∣ " t:51 " ∣ " i "⟧ᵃ" => Tm.actDen Δ t i

@[expose]
public def Tm.actDen (Δ : DescEnv s) : Tm s m → Fin m → ValEnv m →ₛ (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞
  | .app # x a, i => if x = i then ƛₛ ρ g y ↦ g (⟦ Δ ∣ a ⟧ᵈ ρ) y else ƛₛ _ _ y ↦ y
  | Π̶ τ υ, i =>
    if (Π̶ τ υ).occurs i then
      ƛₛ ρ g f ↦ Dinf.lam (ƛₛ z ↦ ⟦ Δ ∣ υ ∣ i.succ ⟧ᵃ (ρ ∷ z) g (Dinf.app f (⟦ Δ ∣ τ ∣ i ⟧ᵃ ρ g z)))
    else ƛₛ _ _ y ↦ y
  | Σ̶ τ υ, i =>
    if (Σ̶ τ υ).occurs i then
      ƛₛ ρ g p ↦ Dinf.pair (⟦ Δ ∣ τ ∣ i ⟧ᵃ ρ g (Dinf.fst p))
        (⟦ Δ ∣ υ ∣ i.succ ⟧ᵃ (ρ ∷ Dinf.fst p) g (Dinf.snd p))
    else ƛₛ _ _ y ↦ y
  | _, _ => ƛₛ _ _ y ↦ y

end

@[expose]
public def Sig.desc (Δ : Sig s) (c a : Nat) (j : Fin a) : ValEnv 1 →ₛ
    (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞ :=
  if hc : c < s then
    if ha : a = (Δ ⟨c, hc⟩).arity then
      ƛₛ ρ g ↦ ⟦ (fun x : Fin c => Sig.desc Δ x.val) ∣ (Δ ⟨c, hc⟩).body (Fin.cast ha j) ∣
        Fin.last 1 ⟧ᵃ (∅ ∷ Dinf.fam c ∷ ρ.get 0) g
    else ƛₛ _ _ y ↦ y
  else ƛₛ _ _ y ↦ y
termination_by c
decreasing_by all_goals exact x.isLt

@[expose]
public def Sig.descEnv (Δ : Sig s) : DescEnv k := fun c => Δ.desc c.val

public scoped instance {Δ : Sig s} : CoeT (Sig s) Δ (DescEnv k) := ⟨Δ.descEnv⟩

public theorem Sig.descEnv_body (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity)
    (ρ : ValEnv 1) (g : D∞ →ₛ D∞ →ₛ D∞) :
    Δ.descEnv c (Δ.prefix hk)[c].arity j ρ g
      = ⟦ Δ ∣ (Δ (Fin.castLE hk c)).body j ∣ Fin.last 1 ⟧ᵃ (∅ ∷ Dinf.fam c ∷ ρ.get 0) g := by
  rw [Sig.descEnv, Sig.desc, dite_eq_left (lt_of_lt_of_le c.isLt hk),
    dite_eq_left (show (Δ.prefix hk)[c].arity = (Δ ⟨c, lt_of_lt_of_le c.isLt hk⟩).arity from rfl)]
  rfl

@[simp]
public theorem Tm.eval_ofClosed (t : Tm s 0) (ρ : ValEnv n) :
    ⟦ Δ ∣ t.ofClosed ⟧ᵈ ρ = ⟦ Δ ∣ t ⟧ᵈ ∅ := by
  rw [Tm.ofClosed, Tm.eval_rename]
  exact congrArg _ (Env.ext fun i => i.elim0)

@[simp]
public theorem Tm.eval_weakenMap (f : Tm s (n + 2)) (ρ : ValEnv n) (z a y : D∞) :
    ⟦ Δ ∣ f.weakenMap ⟧ᵈ (ρ ∷ z ∷ a ∷ y) = ⟦ Δ ∣ f ⟧ᵈ (ρ ∷ a ∷ y) := by
  simp [Tm.weakenMap, Tm.eval_rename, Env.rename_succ_cons]

public theorem Tm.eval_act (τ : Tm s m) (i : Fin m) (θ : Subst m n s) (f : Tm s (n + 2))
    (t : Tm s n) (ρ : ValEnv n) :
    ⟦ Δ ∣ τ.act i θ f t ⟧ᵈ ρ
      = ⟦ Δ ∣ τ ∣ i ⟧ᵃ (θ.eval Δ ρ) (ƛₛ a y ↦ ⟦ Δ ∣ f ⟧ᵈ (ρ ∷ a ∷ y)) (⟦ Δ ∣ t ⟧ᵈ ρ) := by
  induction τ generalizing n with
  | app g a =>
    cases g with
    | var x => by_cases hx : x = i <;> simp [Tm.actDen, hx]
    | _ => simp [Tm.actDen]
  | pi τ υ ihτ ihυ => by_cases h : (Π̶ τ υ).occurs i <;> simp_all [Tm.actDen]
  | sigma τ υ ihτ ihυ => by_cases h : (Σ̶ τ υ).occurs i <;> simp_all [Tm.actDen]
  | _ => simp [Tm.actDen]

public theorem Tm.actDen_embed (h : s ≤ s') {Δ : DescEnv s} {Δ' : DescEnv s'}
    (hΔ : ∀ c, Δ' (Fin.castLE h c) = Δ c) (t : Tm s m) (i : Fin m) :
    ⟦ Δ' ∣ t.embed h ∣ i ⟧ᵃ = ⟦ Δ ∣ t ∣ i ⟧ᵃ := by
  induction t with
  | app g a =>
    cases g with
    | var x => by_cases hx : x = i <;> simp [Tm.actDen, hx, Tm.eval_embed h hΔ]
    | _ => simp [Tm.actDen]
  | pi τ υ ihτ ihυ => simp [Tm.actDen, ihτ, ihυ]
  | sigma τ υ ihτ ihυ => simp [Tm.actDen, ihτ, ihυ]
  | _ => simp [Tm.actDen]

public theorem Tm.actDen_rename (τ : Tm s k) (r : Ren k m) (hr : Function.Injective r) (i : Fin k)
    (ρ : ValEnv m) : ⟦ Δ ∣ τ.rename r ∣ r i ⟧ᵃ ρ = ⟦ Δ ∣ τ ∣ i ⟧ᵃ (ρ.rename r) := by
  induction τ generalizing m with
  | app g a =>
    cases g with
    | var x => by_cases hx : x = i <;> simp [Tm.actDen, hx, hr.eq_iff, Tm.eval_rename]
    | _ => simp [Tm.actDen]
  | pi τ υ ihτ ihυ =>
    simp [Tm.actDen, ← Ren.lift_succ, Tm.occurs_rename τ r hr,
      Tm.occurs_rename υ _ (Ren.lift_injective r hr), ihτ r hr, ihυ _ (Ren.lift_injective r hr)]
    split <;> rfl
  | sigma τ υ ihτ ihυ =>
    simp [Tm.actDen, ← Ren.lift_succ, Tm.occurs_rename τ r hr,
      Tm.occurs_rename υ _ (Ren.lift_injective r hr), ihτ r hr, ihυ _ (Ren.lift_injective r hr)]
    split <;> rfl
  | _ => simp [Tm.actDen]

@[simp]
public theorem Tm.actDen_weaken (τ : Tm s (n + 1)) (ρ : ValEnv (n + 1)) (z : D∞) :
    ⟦ Δ ∣ ⇡ τ ∣ Fin.last (n + 1) ⟧ᵃ (ρ ∷ z) = ⟦ Δ ∣ τ ∣ Fin.last n ⟧ᵃ ρ := by
  simpa [Tm.weaken, Env.rename_succ_cons] using
    Tm.actDen_rename (Δ := Δ) τ Ren.succ (fun _ _ h => Fin.succ_inj.mp h) (Fin.last n) (ρ ∷ z)

public theorem Tm.actDen_of_not_occurs (τ : Tm s m) (h : τ.occurs i = false) (ρ : ValEnv m)
    (g : D∞ →ₛ D∞ →ₛ D∞) (x : D∞) : ⟦ Δ ∣ τ ∣ i ⟧ᵃ ρ g x = x := by
  cases τ with
  | app f a => cases f <;> simp_all [Tm.actDen]
  | pi τ υ => simp_all [Tm.actDen]
  | sigma τ υ => simp_all [Tm.actDen]
  | _ => simp [Tm.actDen]

@[simp]
public theorem Tm.actDen_castSucc (A : Tm s n) (ρ : ValEnv (n + 1)) (g : D∞ →ₛ D∞ →ₛ D∞) (x : D∞) :
    ⟦ Δ ∣ A.rename Ren.castSucc ∣ Fin.last n ⟧ᵃ ρ g x = x :=
  Tm.actDen_of_not_occurs _ (Tm.occurs_castSucc A) ρ g x

@[simp]
public theorem Tm.actDen_app (τ : Tm s m) (υ : Tm s (m + 1)) (ρ : ValEnv m) (g : D∞ →ₛ D∞ →ₛ D∞)
    (x z : D∞) : Dinf.app (⟦ Δ ∣ Π̶ τ υ ∣ i ⟧ᵃ ρ g x) z
      = ⟦ Δ ∣ υ ∣ i.succ ⟧ᵃ (ρ ∷ z) g (Dinf.app x (⟦ Δ ∣ τ ∣ i ⟧ᵃ ρ g z)) := by
  by_cases h : (Π̶ τ υ).occurs i <;> simp at h <;> simp [Tm.actDen, h, Tm.actDen_of_not_occurs]

@[simp]
public theorem Tm.actDen_fst (τ : Tm s m) (υ : Tm s (m + 1)) (ρ : ValEnv m) (g : D∞ →ₛ D∞ →ₛ D∞)
    (x : D∞) : Dinf.fst (⟦ Δ ∣ Σ̶ τ υ ∣ i ⟧ᵃ ρ g x) = ⟦ Δ ∣ τ ∣ i ⟧ᵃ ρ g (Dinf.fst x) := by
  by_cases h : (Σ̶ τ υ).occurs i <;> simp at h <;> simp [Tm.actDen, h, Tm.actDen_of_not_occurs]

@[simp]
public theorem Tm.actDen_snd (τ : Tm s m) (υ : Tm s (m + 1)) (ρ : ValEnv m) (g : D∞ →ₛ D∞ →ₛ D∞)
    (x : D∞) : Dinf.snd (⟦ Δ ∣ Σ̶ τ υ ∣ i ⟧ᵃ ρ g x)
      = ⟦ Δ ∣ υ ∣ i.succ ⟧ᵃ (ρ ∷ Dinf.fst x) g (Dinf.snd x) := by
  by_cases h : (Σ̶ τ υ).occurs i <;> simp at h <;> simp [Tm.actDen, h, Tm.actDen_of_not_occurs]

end

end Realizability
