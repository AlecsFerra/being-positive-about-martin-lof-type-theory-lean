module

public import PositiveTT.Domains.Dinf
public import PositiveTT.Model.Env
public import PositiveTT.Syntax.Polarity
public import PositiveTT.Syntax.Signature
import PositiveTT.Syntax.PolarityProperties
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
public noncomputable def Dinf.total (c : Nat) : (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ :=
  ƛₛ m ↦ Dinf.lam (ƛₛ i ↦ Dinf.sigma (Dinf.mu c i) (m i))

@[expose]
public noncomputable def Dinf.call : D∞ →ₛ D∞ →ₛ D∞ →ₛ D∞ := ƛₛ r k x ↦ Dinf.app (Dinf.app r k) x

@[simp]
public theorem Dinf.call_apply (r k x : D∞) : Dinf.call r k x = Dinf.app (Dinf.app r k) x := rfl

@[expose]
public def DescEnv (s : Nat) : Type :=
  Fin s → (a : Nat) → Fin a → ValEnv 1 →ₛ (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞

@[expose]
public def Dinf.recursor (a : Nat) (Φ : Fin a → ValEnv 1 →ₛ (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞)
    (E : Fin a → ValEnv (n + 2) →ₛ D∞) : ValEnv n →ₛ (D∞ →ₛ D∞ →ₛ D∞) :=
  ƛₛ ρ ↦ ScottContinuous.lfp (ƛₛ g k x ↦
    Dinf.dispatch a (fun c => ƛₛ v ↦ E c (ρ ∷ k ∷ Φ c (∅ ∷ k) g v)) x)

public theorem Dinf.recursor_fix (a : Nat) (Φ : Fin a → ValEnv 1 →ₛ (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞)
    (E : Fin a → ValEnv (n + 2) →ₛ D∞) (ρ : ValEnv n) (k x : D∞) :
    Dinf.recursor a Φ E ρ k x = Dinf.dispatch a (fun c => ƛₛ v ↦
      E c (ρ ∷ k ∷ Φ c (∅ ∷ k) (Dinf.recursor a Φ E ρ) v)) x := by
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
  | ƛ _ t => ƛₛ ρ ↦ Dinf.lam (ƛₛ d ↦ ⟦ Δ ∣ t ⟧ᵈ (ρ ∷ d))
  | ⸨ a , b ⸩[ _ ] => ƛₛ ρ ↦ Dinf.pair (⟦ Δ ∣ a ⟧ᵈ ρ) (⟦ Δ ∣ b ⟧ᵈ ρ)
  | Id τ a b => ƛₛ ρ ↦ Dinf.id (⟦ Δ ∣ τ ⟧ᵈ ρ) (⟦ Δ ∣ a ⟧ᵈ ρ) (⟦ Δ ∣ b ⟧ᵈ ρ)
  | ⊤̶ => ƛₛ _ ↦ Dinf.top
  | ⋆ => ƛₛ _ ↦ Dinf.star
  | Tm.topElim _ d t => ƛₛ ρ ↦ Dinf.whenStar (⟦ Δ ∣ t ⟧ᵈ ρ) (⟦ Δ ∣ d ⟧ᵈ ρ)
  | refl _ _ => ƛₛ _ ↦ Dinf.refl
  | J _ d p => ƛₛ ρ ↦ Dinf.whenRefl (⟦ Δ ∣ p ⟧ᵈ ρ) (⟦ Δ ∣ d ⟧ᵈ ρ)
  | pr₁ p => ƛₛ ρ ↦ Dinf.fst (⟦ Δ ∣ p ⟧ᵈ ρ)
  | pr₂ p => ƛₛ ρ ↦ Dinf.snd (⟦ Δ ∣ p ⟧ᵈ ρ)
  | .app t₁ t₂ => ƛₛ ρ ↦ Dinf.app (⟦ Δ ∣ t₁ ⟧ᵈ ρ) (⟦ Δ ∣ t₂ ⟧ᵈ ρ)
  | μ c a => ƛₛ ρ ↦ Dinf.mu c (⟦ Δ ∣ a ⟧ᵈ ρ)
  | .ctor c k _ t => ƛₛ ρ ↦ Dinf.inj c k (⟦ Δ ∣ t ⟧ᵈ ρ)
  | .elim c a _ e ix t => ƛₛ ρ ↦
    Dinf.recursor a (Δ c a) (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ (⟦ Δ ∣ ix ⟧ᵈ ρ) (⟦ Δ ∣ t ⟧ᵈ ρ)

end

public theorem Tm.eval_rename (t : Tm s n) (r : Ren n m) (ρ : ValEnv m) :
    ⟦ Δ ∣ t.rename r ⟧ᵈ ρ = ⟦ Δ ∣ t ⟧ᵈ (ρ.rename r) := by
  induction t generalizing m
  case elim _ ihe ihj iht =>
    simp [iht, ihj]
    exact congrArg (fun f : D∞ →ₛ D∞ →ₛ D∞ => f _ _)
      (Dinf.recursor_congr fun c k v => by simp [ihe])
  all_goals simp_all

@[simp]
public theorem Tm.eval_weaken (t : Tm s n) (ρ : ValEnv n) (d : D∞) :
    ⟦ Δ ∣ ⇡ t ⟧ᵈ (ρ ∷ d) = ⟦ Δ ∣ t ⟧ᵈ ρ := by
  rw [Tm.weaken, Tm.eval_rename, Env.rename_succ_cons]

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
  case elim _ ihe ihj iht =>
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
  rw [Tm.weakenUnder2, Tm.eval_rename]
  simp [e]

public theorem Tm.eval_embed (h : s ≤ s') {Δ : DescEnv s} {Δ' : DescEnv s'}
    (hΔ : ∀ c, Δ' (Fin.castLE h c) = Δ c) (t : Tm s n) (ρ : ValEnv n) :
    ⟦ Δ' ∣ t.embed h ⟧ᵈ ρ = ⟦ Δ ∣ t ⟧ᵈ ρ := by
  induction t with
  | mu c' a iha => simp [iha]
  | elim c' k P e j t _ ihe ihj iht =>
    have he : ∀ i, ⟦ Δ' ∣ (e i).embed h ⟧ᵈ = ⟦ Δ ∣ e i ⟧ᵈ :=
      fun i => ScottContinuousF.ext (ihe i)
    simp [iht, ihj, he, hΔ]
  | _ => simp_all

section
set_option hygiene false

scoped notation:max "⟦" Δ:51 " ∣ " t:51 " ∣ " i "⟧⁺" => Tm.mapDen Δ t i

scoped notation:max "⟦" Δ:51 " ∣ " t:51 " ∣ " i "⟧⁻" => Tm.comapDen Δ t i

mutual

@[simp, expose]
public def Tm.mapDen (Δ : DescEnv s) : Tm s m → Fin m → ValEnv m →ₛ (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞
  | .app # x a, i => if x = i
    then ƛₛ ρ g y ↦ Dinf.pair y (g (⟦ Δ ∣ a ⟧ᵈ ρ) y)
    else ƛₛ _ _ y ↦ y
  | Π̶ τ υ, i => ƛₛ ρ g f ↦ Dinf.lam (ƛₛ a ↦
    ⟦ Δ ∣ υ ∣ i.succ ⟧⁺ (ρ ∷ ⟦ Δ ∣ τ ∣ i ⟧⁻ ρ g a) g (Dinf.app f (⟦ Δ ∣ τ ∣ i ⟧⁻ ρ g a)))
  | Σ̶ τ υ, i => ƛₛ ρ g p ↦
    Dinf.pair (⟦ Δ ∣ τ ∣ i ⟧⁺ ρ g (Dinf.fst p))
      (⟦ Δ ∣ υ ∣ i.succ ⟧⁺ (ρ ∷ Dinf.fst p) g (Dinf.snd p))
  | _, _ => ƛₛ _ _ y ↦ y

@[simp, expose]
public def Tm.comapDen (Δ : DescEnv s) : Tm s m → Fin m → ValEnv m →ₛ (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞
  | .app # x a, i => if x = i
    then ƛₛ _ _ y ↦ Dinf.fst y
    else ƛₛ _ _ y ↦ y
  | Π̶ τ υ, i => ƛₛ ρ g f ↦ Dinf.lam (ƛₛ a ↦
    ⟦ Δ ∣ υ ∣ i.succ ⟧⁻ (ρ ∷ a) g (Dinf.app f (⟦ Δ ∣ τ ∣ i ⟧⁺ ρ g a)))
  | Σ̶ τ υ, i => ƛₛ ρ g p ↦
    Dinf.pair (⟦ Δ ∣ τ ∣ i ⟧⁻ ρ g (Dinf.fst p))
      (⟦ Δ ∣ υ ∣ i.succ ⟧⁻ (ρ ∷ ⟦ Δ ∣ τ ∣ i ⟧⁻ ρ g (Dinf.fst p)) g (Dinf.snd p))
  | _, _ => ƛₛ _ _ y ↦ y

end

end

@[expose]
public def Sig.desc (Δ : Sig s) (c a : Nat) (j : Fin a) : ValEnv 1 →ₛ
    (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞ :=
  if hc : c < s then
    if ha : a = (Δ ⟨c, hc⟩).arity then
      ƛₛ ρ g ↦ ⟦ (fun x : Fin c => Sig.desc Δ x.val) ∣ (Δ ⟨c, hc⟩).body (Fin.cast ha j) ∣ Fin.last 1 ⟧⁺
        (∅ ∷ Dinf.fam c ∷ ρ.get 0) g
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
      = ⟦ Δ ∣ (Δ (Fin.castLE hk c)).body j ∣ Fin.last 1 ⟧⁺ (∅ ∷ Dinf.fam c ∷ ρ.get 0) g := by
  rw [Sig.descEnv, Sig.desc, dite_eq_left (lt_of_lt_of_le c.isLt hk),
    dite_eq_left (show (Δ.prefix hk)[c].arity = (Δ ⟨c, lt_of_lt_of_le c.isLt hk⟩).arity from rfl)]
  rfl

theorem Tm.eval_bind_congr {u : Tm s (n + 1)} {ρ₁ ρ₂ : ValEnv n}
    (h : ∀ d, ⟦ Δ ∣ u ⟧ᵈ (ρ₁ ∷ d) = ⟦ Δ ∣ u ⟧ᵈ (ρ₂ ∷ d)) :
    (ƛₛ d ↦ ⟦ Δ ∣ u ⟧ᵈ (ρ₁ ∷ d)) = (ƛₛ d ↦ ⟦ Δ ∣ u ⟧ᵈ (ρ₂ ∷ d)) :=
  ScottContinuousF.ext h

public theorem Tm.eval_varAbsent (t : Tm s n) (h : t.VarAbsent i)
    (hρ : Env.Agree i ρ₁ ρ₂) :
    ⟦ Δ ∣ t ⟧ᵈ ρ₁ = ⟦ Δ ∣ t ⟧ᵈ ρ₂ := by
  induction t <;> simp
  case var x => exact hρ x (Ne.symm ((Tm.varPolarity_var_le (by decide)).mp h))
  case pi ihτ ihυ =>
    obtain ⟨hτ, hυ⟩ := Tm.varPolarity_pi_le.mp h
    exact ⟨ihτ hτ hρ, funext fun d => ihυ hυ (hρ.cons d)⟩
  case sigma ihτ ihυ =>
    obtain ⟨hτ, hυ⟩ := Tm.varPolarity_sigma_le.mp h
    exact ⟨ihτ hτ hρ, funext fun d => ihυ hυ (hρ.cons d)⟩
  case lam ihu =>
    rw [Tm.eval_bind_congr fun d =>
      ihu ((Tm.varPolarity_lam_le (by decide)).mp h).2 (hρ.cons d)]
  case app ihf iha =>
    rcases (Tm.varPolarity_app_le (by decide)).mp h with ⟨-, -, hp⟩ | ⟨hf, ha⟩
    · exact absurd hp (by decide)
    · rw [ihf hf hρ, iha ha hρ]
  case pair iha ihb =>
    obtain ⟨-, ha, hb⟩ := (Tm.varPolarity_pair_le (by decide)).mp h
    rw [iha ha hρ, ihb hb hρ]
  case fst ihp => rw [ihp ((Tm.varPolarity_fst_le (by decide)).mp h) hρ]
  case snd ihp => rw [ihp ((Tm.varPolarity_snd_le (by decide)).mp h) hρ]
  case id ihτ iha ihb =>
    obtain ⟨hτ, ha, hb⟩ := (Tm.varPolarity_id_le (by decide)).mp h
    exact ⟨ihτ hτ hρ, iha ha hρ, ihb hb hρ⟩
  case j _ ihd ihp =>
    obtain ⟨-, hd, hp⟩ := (Tm.varPolarity_j_le (by decide)).mp h
    rw [ihd hd hρ, ihp hp hρ]
  case topElim _ ihd iht =>
    obtain ⟨-, hd, ht⟩ := (Tm.varPolarity_topElim_le (by decide)).mp h
    rw [ihd hd hρ, iht ht hρ]
  case mu iha => rw [iha ((Polarity.rigid_le_iff (by decide)).mp h) hρ]
  case ctor iht => rw [iht ((Tm.varPolarity_ctor_le (by decide)).mp h).2 hρ]
  case elim _ ihe ihj iht =>
    obtain ⟨-, he, hj, ht⟩ := (Tm.varPolarity_elim_le (by decide)).mp h
    rw [iht ht hρ, ihj hj hρ]
    exact congrArg (fun f : D∞ →ₛ D∞ →ₛ D∞ => f _ _)
      (Dinf.recursor_congr fun c k v => ihe c (he c) ((hρ.cons k).cons v))

public theorem Tm.eval_map (τ : Tm s m) (i : Fin m) (θ θ' : Subst m n s) (C r : Tm s n) :
    (∀ u ρ, ⟦ Δ ∣ τ.map i θ θ' C r u ⟧ᵈ ρ
        = ⟦ Δ ∣ τ ∣ i ⟧⁺ (θ.eval Δ ρ) (Dinf.call (⟦ Δ ∣ r ⟧ᵈ ρ)) (⟦ Δ ∣ u ⟧ᵈ ρ)) ∧
      ∀ u ρ, ⟦ Δ ∣ τ.comap i θ θ' C r u ⟧ᵈ ρ
        = ⟦ Δ ∣ τ ∣ i ⟧⁻ (θ.eval Δ ρ) (Dinf.call (⟦ Δ ∣ r ⟧ᵈ ρ)) (⟦ Δ ∣ u ⟧ᵈ ρ) := by
  induction τ generalizing n with
  | app f a =>
    cases f with
    | var y =>
      by_cases hy : y = i <;>
        refine ⟨fun u ρ => ?_, fun u ρ => ?_⟩ <;> simp [hy, Dinf.call_apply, Tm.eval_subst]
    | _ => exact ⟨fun u ρ => by simp, fun u ρ => by simp⟩
  | pi τ υ ihτ ihυ =>
    refine ⟨fun u ρ => ?_, fun u ρ => ?_⟩ <;>
      simp [(ihτ _ _ _ _ _).1, (ihτ _ _ _ _ _).2, (ihυ _ _ _ _ _).1, (ihυ _ _ _ _ _).2]
  | sigma τ υ ihτ ihυ =>
    refine ⟨fun u ρ => ?_, fun u ρ => ?_⟩ <;>
      simp [(ihτ _ _ _ _ _).1, (ihτ _ _ _ _ _).2, (ihυ _ _ _ _ _).1, (ihυ _ _ _ _ _).2]
  | _ => exact ⟨fun u ρ => by simp, fun u ρ => by simp⟩

public theorem Tm.mapDen_embed (h : s ≤ s') {Δ : DescEnv s} {Δ' : DescEnv s'}
    (hΔ : ∀ c, Δ' (Fin.castLE h c) = Δ c) (t : Tm s m) (i : Fin m)
    (ρ : ValEnv m) (g : D∞ →ₛ D∞ →ₛ D∞) (x : D∞) :
    ⟦ Δ' ∣ t.embed h ∣ i ⟧⁺ ρ g x = ⟦ Δ ∣ t ∣ i ⟧⁺ ρ g x ∧
      ⟦ Δ' ∣ t.embed h ∣ i ⟧⁻ ρ g x = ⟦ Δ ∣ t ∣ i ⟧⁻ ρ g x := by
  induction t generalizing x with
  | app f' a =>
    cases f' with
    | var y => by_cases hy : y = i <;> simp [hy, Tm.eval_embed h hΔ]
    | _ => simp
  | pi τ υ ihτ ihυ => simp [ihτ, ihυ]
  | sigma τ υ ihτ ihυ => simp [ihτ, ihυ]
  | _ => simp

end

end Realizability
