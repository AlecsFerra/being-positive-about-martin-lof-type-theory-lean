module

public import PositiveTT.Domains.Dinf
public import PositiveTT.Model.Env
public import PositiveTT.Syntax.Polarity
public import PositiveTT.Syntax.Signature
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.PolarityProperties

namespace Normalization

open Normalization

noncomputable section

@[expose]
public def ActionEnv (s : Nat) : Type :=
  Fin s → (a : Nat) → Fin a → (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞ →ₛ D∞ →ₛ D∞

@[expose]
public def Dinf.strictFam (c : Nat) : D∞ := Dinf.lam (ƛₛ d ↦ d ⨾ Dinf.mu c d)

@[expose]
public def Dinf.methodsTest (a : Nat) (Pm : ValEnv (n + 2) →ₛ D∞)
    (E : Fin a → ValEnv (n + 2) →ₛ D∞) : ValEnv n →ₛ D∞ :=
  ƛₛ ρ ↦ Pm (ρ ∷ Dinf.ne ∷ Dinf.ne) ⨾ Dinf.seqFin a (fun k => E k (ρ ∷ Dinf.ne ∷ Dinf.ne)) Dinf.ne

@[expose]
public def Dinf.elimFun : D∞ →ₛ (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ :=
  ƛₛ m g ↦ m ⨾ Dinf.lam (ƛₛ i ↦ m ⨾ i ⨾ Dinf.lam (ƛₛ x ↦ m ⨾ i ⨾ g i x))

@[expose]
public def Dinf.elimFix (a : Nat) (U : Fin a → (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞ →ₛ D∞ →ₛ D∞)
    (Pm : ValEnv (n + 2) →ₛ D∞) (E : Fin a → ValEnv (n + 2) →ₛ D∞) :
    ValEnv n →ₛ (D∞ →ₛ D∞ →ₛ D∞) :=
  ƛₛ ρ ↦ ScottContinuous.lfp (ƛₛ g i x ↦ Dinf.dispatchNe a (fun k => ƛₛ v ↦
    E k (ρ ∷ i ∷ U k (ƛₛ i' x' ↦ Pm (ρ ∷ i' ∷ x')) i (Dinf.elimFun (Dinf.methodsTest a Pm E ρ) g) v))
      x)

public theorem Dinf.elimFix_eq (a : Nat) (U : Fin a → (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞ →ₛ D∞ →ₛ D∞)
    (Pm : ValEnv (n + 2) →ₛ D∞) (E : Fin a → ValEnv (n + 2) →ₛ D∞) (ρ : ValEnv n) (i x : D∞) :
    Dinf.elimFix a U Pm E ρ i x = Dinf.dispatchNe a (fun k => ƛₛ v ↦
      E k (ρ ∷ i ∷ U k (ƛₛ i' x' ↦ Pm (ρ ∷ i' ∷ x')) i
        (Dinf.elimFun (Dinf.methodsTest a Pm E ρ) (Dinf.elimFix a U Pm E ρ)) v)) x := by
  simp [Dinf.elimFix]
  exact congrArg (fun f : D∞ →ₛ D∞ →ₛ D∞ => f i x) (ScottContinuous.lfp_fix _).symm

public theorem Dinf.methodsTest_congr {ρ₁ : ValEnv n} {ρ₂ : ValEnv m}
    {P₁ : ValEnv (n + 2) →ₛ D∞} {P₂ : ValEnv (m + 2) →ₛ D∞}
    {E₁ : Fin a → ValEnv (n + 2) →ₛ D∞} {E₂ : Fin a → ValEnv (m + 2) →ₛ D∞}
    (hP : ∀ i v, P₁ (ρ₁ ∷ i ∷ v) = P₂ (ρ₂ ∷ i ∷ v))
    (hE : ∀ k i v, E₁ k (ρ₁ ∷ i ∷ v) = E₂ k (ρ₂ ∷ i ∷ v)) :
    Dinf.methodsTest a P₁ E₁ ρ₁ = Dinf.methodsTest a P₂ E₂ ρ₂ := by
  simp [Dinf.methodsTest, hP, hE]

public theorem Dinf.elimFix_congr {ρ₁ : ValEnv n} {ρ₂ : ValEnv m}
    {P₁ : ValEnv (n + 2) →ₛ D∞} {P₂ : ValEnv (m + 2) →ₛ D∞}
    {E₁ : Fin a → ValEnv (n + 2) →ₛ D∞} {E₂ : Fin a → ValEnv (m + 2) →ₛ D∞}
    (hP : ∀ i v, P₁ (ρ₁ ∷ i ∷ v) = P₂ (ρ₂ ∷ i ∷ v))
    (hE : ∀ k i v, E₁ k (ρ₁ ∷ i ∷ v) = E₂ k (ρ₂ ∷ i ∷ v)) :
    Dinf.elimFix a U P₁ E₁ ρ₁ = Dinf.elimFix a U P₂ E₂ ρ₂ := by
  simp [Dinf.elimFix, Dinf.methodsTest, hP, hE]

public theorem Dinf.methodsTest_motive {P₁ P₂ : ValEnv (n + 2) →ₛ D∞}
    {E : Fin a → ValEnv (n + 2) →ₛ D∞} {ρ : ValEnv n}
    (h₁ : P₁ (ρ ∷ Dinf.ne ∷ Dinf.ne) ≠ ⊥) (h₂ : P₂ (ρ ∷ Dinf.ne ∷ Dinf.ne) ≠ ⊥) :
    Dinf.methodsTest a P₁ E ρ = Dinf.methodsTest a P₂ E ρ := by
  simp [Dinf.methodsTest, Dinf.seq_of_ne_bot h₁, Dinf.seq_of_ne_bot h₂]

public theorem Dinf.methodsTest_le {P₁ P₂ : ValEnv (n + 2) →ₛ D∞} (hP : ∀ ρ, P₁ ρ ≤ P₂ ρ)
    {E₁ E₂ : Fin a → ValEnv (n + 2) →ₛ D∞} (hE : ∀ k ρ, E₁ k ρ ≤ E₂ k ρ)
    (ρ : ValEnv n) :
    Dinf.methodsTest a P₁ E₁ ρ ≤ Dinf.methodsTest a P₂ E₂ ρ := by
  simp [Dinf.methodsTest]
  exact ScottContinuousF.le₂ Dinf.seq (hP _)
    (ScottContinuousF.le₂ (Dinf.seqFin a) (fun k => hE k _) le_rfl)

public theorem Dinf.elimFix_le {P₁ P₂ : ValEnv (n + 2) →ₛ D∞} (hP : ∀ ρ, P₁ ρ ≤ P₂ ρ)
    {E₁ E₂ : Fin a → ValEnv (n + 2) →ₛ D∞} (hE : ∀ k ρ, E₁ k ρ ≤ E₂ k ρ)
    (ρ : ValEnv n) :
    Dinf.elimFix a U P₁ E₁ ρ ≤ Dinf.elimFix a U P₂ E₂ ρ := by
  simp [Dinf.elimFix]
  refine ScottContinuousF.le₁ ScottContinuous.lfp fun g i x => ?_
  simp
  refine ScottContinuousF.le₂ (Dinf.dispatchNe a) (fun k v => ?_) le_rfl
  simp
  refine le_trans (hE k _) (ScottContinuousF.le₁ (E₂ k) (Env.cons_le le_rfl ?_))
  exact ScottContinuousF.le₄ (U k) (fun _ _ => hP _) le_rfl
    (ScottContinuousF.le₂ Dinf.elimFun (Dinf.methodsTest_le hP hE ρ) le_rfl) le_rfl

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
  | ƛ τ t => ƛₛ ρ ↦ ⟦ Δ ∣ τ ⟧ᵈ ρ ⨾ ⟦ Δ ∣ t ⟧ᵈ (ρ ∷ Dinf.ne) ⨾ Dinf.lam (ƛₛ d ↦ ⟦ Δ ∣ t ⟧ᵈ (ρ ∷ d))
  | .app f a => ƛₛ ρ ↦ ⟦ Δ ∣ a ⟧ᵈ ρ ⨾ Dinf.appNe (⟦ Δ ∣ f ⟧ᵈ ρ) (⟦ Δ ∣ a ⟧ᵈ ρ)
  | ⸨ a , b ⸩[ υ ] => ƛₛ ρ ↦ ⟦ Δ ∣ υ ⟧ᵈ (ρ ∷ Dinf.ne) ⨾ ⟦ Δ ∣ a ⟧ᵈ ρ ⨾ ⟦ Δ ∣ b ⟧ᵈ ρ ⨾
      Dinf.pair (⟦ Δ ∣ a ⟧ᵈ ρ) (⟦ Δ ∣ b ⟧ᵈ ρ)
  | pr₁ p => ƛₛ ρ ↦ Dinf.fstNe (⟦ Δ ∣ p ⟧ᵈ ρ)
  | pr₂ p => ƛₛ ρ ↦ Dinf.sndNe (⟦ Δ ∣ p ⟧ᵈ ρ)
  | Id τ a b => ƛₛ ρ ↦ ⟦ Δ ∣ τ ⟧ᵈ ρ ⨾ ⟦ Δ ∣ a ⟧ᵈ ρ ⨾ ⟦ Δ ∣ b ⟧ᵈ ρ ⨾
      Dinf.id (⟦ Δ ∣ τ ⟧ᵈ ρ) (⟦ Δ ∣ a ⟧ᵈ ρ) (⟦ Δ ∣ b ⟧ᵈ ρ)
  | refl τ a => ƛₛ ρ ↦ ⟦ Δ ∣ τ ⟧ᵈ ρ ⨾ ⟦ Δ ∣ a ⟧ᵈ ρ ⨾ Dinf.refl
  | J C d p => ƛₛ ρ ↦ ⟦ Δ ∣ C ⟧ᵈ (ρ ∷ Dinf.ne ∷ Dinf.ne) ⨾ ⟦ Δ ∣ d ⟧ᵈ ρ ⨾
      Dinf.whenRefl (⟦ Δ ∣ p ⟧ᵈ ρ) (⟦ Δ ∣ d ⟧ᵈ ρ)
  | ⊤̶ => ƛₛ _ ↦ Dinf.top
  | ⋆ => ƛₛ _ ↦ Dinf.star
  | .topElim C d t => ƛₛ ρ ↦ ⟦ Δ ∣ C ⟧ᵈ (ρ ∷ Dinf.ne) ⨾ Dinf.whenStar (⟦ Δ ∣ t ⟧ᵈ ρ) (⟦ Δ ∣ d ⟧ᵈ ρ)
  | μ c a => ƛₛ ρ ↦ ⟦ Δ ∣ a ⟧ᵈ ρ ⨾ Dinf.mu c (⟦ Δ ∣ a ⟧ᵈ ρ)
  | .ctor c k ix t => ƛₛ ρ ↦ ⟦ Δ ∣ ix ⟧ᵈ ρ ⨾ ⟦ Δ ∣ t ⟧ᵈ ρ ⨾ Dinf.inj c k (⟦ Δ ∣ t ⟧ᵈ ρ)
  | .elim c a P e ix t => ƛₛ ρ ↦
      Dinf.methodsTest a ⟦ Δ ∣ P ⟧ᵈ (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ ⨾ ⟦ Δ ∣ ix ⟧ᵈ ρ ⨾
      Dinf.elimFix a (Δ c a) ⟦ Δ ∣ P ⟧ᵈ (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ (⟦ Δ ∣ ix ⟧ᵈ ρ) (⟦ Δ ∣ t ⟧ᵈ ρ)

public theorem Tm.eval_rename (t : Tm s n) (r : Ren n m) (ρ : ValEnv m) :
    ⟦ Δ ∣ t.rename r ⟧ᵈ ρ = ⟦ Δ ∣ t ⟧ᵈ (ρ.rename r) := by
  induction t generalizing m
  case elim ihP ihe ihj iht =>
    simp [iht, ihj, Dinf.methodsTest, ihe, ihP]
    exact congrArg (fun f : D∞ →ₛ D∞ →ₛ D∞ => _ ⨾ _ ⨾ f _ _)
      (Dinf.elimFix_congr (fun i v => by simp [ihP]) fun k i v => by simp [ihe])
  all_goals simp_all

@[simp]
public theorem Tm.eval_weaken (t : Tm s n) (ρ : ValEnv n) (d : D∞) :
    ⟦ Δ ∣ ⇡ t ⟧ᵈ (ρ ∷ d) = ⟦ Δ ∣ t ⟧ᵈ ρ := by
  rw [Tm.weaken, Tm.eval_rename, Env.rename_succ_cons]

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
  case elim ihP ihe ihj iht =>
    simp [iht, ihj, Dinf.methodsTest, ihe, ihP]
    exact congrArg (fun f : D∞ →ₛ D∞ →ₛ D∞ => _ ⨾ _ ⨾ f _ _)
      (Dinf.elimFix_congr (fun i v => by simp [ihP]) fun k i v => by simp [ihe])
  all_goals simp_all

@[simp]
public theorem Subst.eval_extend (θ : Subst n m s) (u : Tm s m) (ρ : ValEnv m) :
    (θ.extend u).eval Δ ρ = θ.eval Δ ρ ∷ ⟦ Δ ∣ u ⟧ᵈ ρ := by
  ext j
  induction j using Fin.cases <;> simp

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
  | elim c' k P e j t ihP ihe ihj iht =>
    have he : ∀ i, ⟦ Δ' ∣ (e i).embed h ⟧ᵈ = ⟦ Δ ∣ e i ⟧ᵈ :=
      fun i => ScottContinuousF.ext (ihe i)
    have hP : ⟦ Δ' ∣ P.embed h ⟧ᵈ = ⟦ Δ ∣ P ⟧ᵈ := ScottContinuousF.ext ihP
    simp [iht, ihj, he, hP, hΔ]
  | _ => simp_all

theorem Tm.eval_bind_congr {u : Tm s (n + 1)} {ρ₁ ρ₂ : ValEnv n}
    (h : ∀ d, ⟦ Δ ∣ u ⟧ᵈ (ρ₁ ∷ d) = ⟦ Δ ∣ u ⟧ᵈ (ρ₂ ∷ d)) :
    (ƛₛ d ↦ ⟦ Δ ∣ u ⟧ᵈ (ρ₁ ∷ d)) = (ƛₛ d ↦ ⟦ Δ ∣ u ⟧ᵈ (ρ₂ ∷ d)) :=
  ScottContinuousF.ext h

public theorem Tm.eval_varAbsent (t : Tm s n) (h : t.VarAbsent i) (hρ : Env.Agree i ρ₁ ρ₂) :
    ⟦ Δ ∣ t ⟧ᵈ ρ₁ = ⟦ Δ ∣ t ⟧ᵈ ρ₂ := by
  induction t with
  | var x => simpa using hρ x (Ne.symm ((Tm.varPolarity_var_le (by decide)).mp h))
  | pi τ υ ihτ ihυ =>
    obtain ⟨hτ, hυ⟩ := Tm.varPolarity_pi_le.mp h
    simp [ihτ hτ hρ, ihυ hυ (hρ.cons _)]
  | sigma τ υ ihτ ihυ =>
    obtain ⟨hτ, hυ⟩ := Tm.varPolarity_sigma_le.mp h
    simp [ihτ hτ hρ, ihυ hυ (hρ.cons _)]
  | lam τ u ihτ ihu =>
    obtain ⟨hτ, hu⟩ := (Tm.varPolarity_lam_le (by decide)).mp h
    simp [ihτ hτ hρ, ihu hu (hρ.cons _)]
  | app f a ihf iha =>
    rcases (Tm.varPolarity_app_le (by decide)).mp h with ⟨-, -, hp⟩ | ⟨hf, ha⟩
    · exact absurd hp (by decide)
    · simp [ihf hf hρ, iha ha hρ]
  | pair υ a b ihυ iha ihb =>
    obtain ⟨hυ, ha, hb⟩ := (Tm.varPolarity_pair_le (by decide)).mp h
    simp [ihυ hυ (hρ.cons _), iha ha hρ, ihb hb hρ]
  | «refl» τ a ihτ iha =>
    obtain ⟨hτ, ha⟩ := (Tm.varPolarity_refl_le (by decide)).mp h
    simp [ihτ hτ hρ, iha ha hρ]
  | fst p ihp => simp [ihp ((Tm.varPolarity_fst_le (by decide)).mp h) hρ]
  | snd p ihp => simp [ihp ((Tm.varPolarity_snd_le (by decide)).mp h) hρ]
  | id τ a b ihτ iha ihb =>
    obtain ⟨hτ, ha, hb⟩ := (Tm.varPolarity_id_le (by decide)).mp h
    simp [ihτ hτ hρ, iha ha hρ, ihb hb hρ]
  | j C d p ihC ihd ihp =>
    obtain ⟨hC, hd, hp⟩ := (Tm.varPolarity_j_le (by decide)).mp h
    simp [ihC hC ((hρ.cons _).cons _), ihd hd hρ, ihp hp hρ]
  | topElim C d t ihC ihd iht =>
    obtain ⟨hC, hd, ht⟩ := (Tm.varPolarity_topElim_le (by decide)).mp h
    simp [ihC hC (hρ.cons _), ihd hd hρ, iht ht hρ]
  | mu c a iha => simp [iha ((Polarity.rigid_le_iff (by decide)).mp h) hρ]
  | ctor c k ix t ihix iht =>
    obtain ⟨hix, ht⟩ := (Tm.varPolarity_ctor_le (by decide)).mp h
    simp [ihix hix hρ, iht ht hρ]
  | elim c a P e ix t ihP ihe ihix iht =>
    obtain ⟨hP, he, hix, ht⟩ := (Tm.varPolarity_elim_le (by decide)).mp h
    have hM : Dinf.methodsTest a ⟦ Δ ∣ P ⟧ᵈ (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ₁
        = Dinf.methodsTest a ⟦ Δ ∣ P ⟧ᵈ (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ₂ :=
      Dinf.methodsTest_congr (fun i v => ihP hP ((hρ.cons i).cons v))
        fun k i v => ihe k (he k) ((hρ.cons i).cons v)
    simp [hM, ihix hix hρ, iht ht hρ,
      Dinf.elimFix_congr (fun i v => ihP hP ((hρ.cons i).cons v))
        fun k i v => ihe k (he k) ((hρ.cons i).cons v)]
  | _ => rfl

@[expose]
public def Dinf.callNe : D∞ →ₛ D∞ →ₛ D∞ →ₛ D∞ :=
  ƛₛ r a y ↦ y ⨾ Dinf.appNe (a ⨾ Dinf.appNe r a) y

section
set_option hygiene false

scoped notation:max "⟦" Δ:51 " ∣ " t:51 " ∣ " i "⟧⁺" => Tm.mapDen Δ t i

scoped notation:max "⟦" Δ:51 " ∣ " t:51 " ∣ " i "⟧⁻" => Tm.comapDen Δ t i

mutual

@[simp, expose]
public def Tm.mapDen (Δ : ActionEnv s) : Tm s m → Fin m → (D∞ →ₛ D∞ →ₛ D∞) →
    ValEnv m →ₛ ValEnv m →ₛ (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞
  | .app # x a, i, G => if x = i
    then ƛₛ ρ _ g y ↦ G (⟦ Δ ∣ a ⟧ᵈ ρ) Dinf.ne ⨾ y ⨾ g (⟦ Δ ∣ a ⟧ᵈ ρ) y ⨾
      Dinf.pair y (g (⟦ Δ ∣ a ⟧ᵈ ρ) y)
    else ƛₛ _ _ _ y ↦ y
  | Π̶ τ υ, i, G => ƛₛ ρ ρ' g f ↦
    ⟦ Δ ∣ τ ⟧ᵈ ρ' ⨾
      ⟦ Δ ∣ υ ∣ i.succ ⟧⁺ G (ρ ∷ ⟦ Δ ∣ τ ∣ i ⟧⁻ G ρ ρ' g Dinf.ne) (ρ' ∷ Dinf.ne) g
        (⟦ Δ ∣ τ ∣ i ⟧⁻ G ρ ρ' g Dinf.ne ⨾ Dinf.appNe f (⟦ Δ ∣ τ ∣ i ⟧⁻ G ρ ρ' g Dinf.ne)) ⨾
      Dinf.lam (ƛₛ a ↦ ⟦ Δ ∣ υ ∣ i.succ ⟧⁺ G (ρ ∷ ⟦ Δ ∣ τ ∣ i ⟧⁻ G ρ ρ' g a) (ρ' ∷ a) g
        (⟦ Δ ∣ τ ∣ i ⟧⁻ G ρ ρ' g a ⨾ Dinf.appNe f (⟦ Δ ∣ τ ∣ i ⟧⁻ G ρ ρ' g a)))
  | Σ̶ τ υ, i, G => ƛₛ ρ ρ' g p ↦
    ⟦ Δ ∣ υ ⟧ᵈ (ρ' ∷ Dinf.ne) ⨾ ⟦ Δ ∣ τ ∣ i ⟧⁺ G ρ ρ' g (Dinf.fstNe p) ⨾
      ⟦ Δ ∣ υ ∣ i.succ ⟧⁺ G (ρ ∷ Dinf.fstNe p) (ρ' ∷ ⟦ Δ ∣ τ ∣ i ⟧⁺ G ρ ρ' g (Dinf.fstNe p)) g
        (Dinf.sndNe p) ⨾
      Dinf.pair (⟦ Δ ∣ τ ∣ i ⟧⁺ G ρ ρ' g (Dinf.fstNe p))
        (⟦ Δ ∣ υ ∣ i.succ ⟧⁺ G (ρ ∷ Dinf.fstNe p) (ρ' ∷ ⟦ Δ ∣ τ ∣ i ⟧⁺ G ρ ρ' g (Dinf.fstNe p)) g
          (Dinf.sndNe p))
  | _, _, _ => ƛₛ _ _ _ y ↦ y

@[simp, expose]
public def Tm.comapDen (Δ : ActionEnv s) : Tm s m → Fin m → (D∞ →ₛ D∞ →ₛ D∞) →
    ValEnv m →ₛ ValEnv m →ₛ (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞
  | .app # x _, i, _ => if x = i
    then ƛₛ _ _ _ y ↦ Dinf.fstNe y
    else ƛₛ _ _ _ y ↦ y
  | Π̶ τ υ, i, G => ƛₛ ρ ρ' g f ↦
    ⟦ Δ ∣ τ ⟧ᵈ ρ ⨾
      ⟦ Δ ∣ υ ∣ i.succ ⟧⁻ G (ρ ∷ Dinf.ne) (ρ' ∷ ⟦ Δ ∣ τ ∣ i ⟧⁺ G ρ ρ' g Dinf.ne) g
        (⟦ Δ ∣ τ ∣ i ⟧⁺ G ρ ρ' g Dinf.ne ⨾ Dinf.appNe f (⟦ Δ ∣ τ ∣ i ⟧⁺ G ρ ρ' g Dinf.ne)) ⨾
      Dinf.lam (ƛₛ a ↦ ⟦ Δ ∣ υ ∣ i.succ ⟧⁻ G (ρ ∷ a) (ρ' ∷ ⟦ Δ ∣ τ ∣ i ⟧⁺ G ρ ρ' g a) g
        (⟦ Δ ∣ τ ∣ i ⟧⁺ G ρ ρ' g a ⨾ Dinf.appNe f (⟦ Δ ∣ τ ∣ i ⟧⁺ G ρ ρ' g a)))
  | Σ̶ τ υ, i, G => ƛₛ ρ ρ' g p ↦
    ⟦ Δ ∣ υ ⟧ᵈ (ρ ∷ Dinf.ne) ⨾ ⟦ Δ ∣ τ ∣ i ⟧⁻ G ρ ρ' g (Dinf.fstNe p) ⨾
      ⟦ Δ ∣ υ ∣ i.succ ⟧⁻ G (ρ ∷ ⟦ Δ ∣ τ ∣ i ⟧⁻ G ρ ρ' g (Dinf.fstNe p)) (ρ' ∷ Dinf.fstNe p) g
        (Dinf.sndNe p) ⨾
      Dinf.pair (⟦ Δ ∣ τ ∣ i ⟧⁻ G ρ ρ' g (Dinf.fstNe p))
        (⟦ Δ ∣ υ ∣ i.succ ⟧⁻ G (ρ ∷ ⟦ Δ ∣ τ ∣ i ⟧⁻ G ρ ρ' g (Dinf.fstNe p)) (ρ' ∷ Dinf.fstNe p) g
          (Dinf.sndNe p))
  | _, _, _ => ƛₛ _ _ _ y ↦ y

end

public theorem Tm.eval_map (τ : Tm s m) (i : Fin m) (θ θ' : Subst m n s) (C r : Tm s n) :
    (∀ u ρ, ⟦ Δ ∣ τ.map i θ θ' C r u ⟧ᵈ ρ
        = ⟦ Δ ∣ τ ∣ i ⟧⁺ (Dinf.callNe (⟦ Δ ∣ C ⟧ᵈ ρ)) (θ.eval Δ ρ) (θ'.eval Δ ρ)
          (Dinf.callNe (⟦ Δ ∣ r ⟧ᵈ ρ)) (⟦ Δ ∣ u ⟧ᵈ ρ)) ∧
      ∀ u ρ, ⟦ Δ ∣ τ.comap i θ θ' C r u ⟧ᵈ ρ
        = ⟦ Δ ∣ τ ∣ i ⟧⁻ (Dinf.callNe (⟦ Δ ∣ C ⟧ᵈ ρ)) (θ.eval Δ ρ) (θ'.eval Δ ρ)
          (Dinf.callNe (⟦ Δ ∣ r ⟧ᵈ ρ)) (⟦ Δ ∣ u ⟧ᵈ ρ) := by
  induction τ generalizing n with
  | app f a =>
    cases f with
    | var y =>
      by_cases hy : y = i <;>
        refine ⟨fun u ρ => ?_, fun u ρ => ?_⟩ <;> simp [hy, Dinf.callNe]
    | _ => exact ⟨fun u ρ => by simp, fun u ρ => by simp⟩
  | pi τ υ ihτ ihυ =>
    refine ⟨fun u ρ => ?_, fun u ρ => ?_⟩ <;>
      simp [(ihτ _ _ _ _ _).1, (ihτ _ _ _ _ _).2, (ihυ _ _ _ _ _).1, (ihυ _ _ _ _ _).2]
  | sigma τ υ ihτ ihυ =>
    refine ⟨fun u ρ => ?_, fun u ρ => ?_⟩ <;>
      simp [(ihτ _ _ _ _ _).1, (ihτ _ _ _ _ _).2, (ihυ _ _ _ _ _).1, (ihυ _ _ _ _ _).2]
  | _ => exact ⟨fun u ρ => by simp, fun u ρ => by simp⟩

public theorem Tm.mapDen_embed (h : s ≤ s') {Δ : ActionEnv s} {Δ' : ActionEnv s'}
    (hΔ : ∀ c, Δ' (Fin.castLE h c) = Δ c) (t : Tm s m) (i : Fin m)
    (ρ ρ' : ValEnv m) (G g : D∞ →ₛ D∞ →ₛ D∞) (x : D∞) :
    ⟦ Δ' ∣ t.embed h ∣ i ⟧⁺ G ρ ρ' g x = ⟦ Δ ∣ t ∣ i ⟧⁺ G ρ ρ' g x ∧
      ⟦ Δ' ∣ t.embed h ∣ i ⟧⁻ G ρ ρ' g x = ⟦ Δ ∣ t ∣ i ⟧⁻ G ρ ρ' g x := by
  induction t generalizing x with
  | app f' a =>
    cases f' with
    | var y => by_cases hy : y = i <;> simp [hy, Tm.eval_embed h hΔ]
    | _ => simp
  | pi τ υ ihτ ihυ => simp [ihτ, ihυ, Tm.eval_embed h hΔ]
  | sigma τ υ ihτ ihυ => simp [ihτ, ihυ, Tm.eval_embed h hΔ]
  | _ => simp

end


@[expose]
public def Entry.actionTm (E : Entry c) (k : Fin E.arity) : Tm c 6 :=
  (E.body k).map 1 (Subst.pair (# 5) (# 2)) (Subst.pair (# 4) (# 2)) (# 3) (# 1) (# 0)

@[expose]
public def Dinf.sigmaAt (c : Nat) : (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞ :=
  ƛₛ pm i ↦ i ⨾ Dinf.mu c i ⨾ pm i Dinf.ne ⨾ Dinf.sigma (i ⨾ Dinf.mu c i) (pm i)

@[expose]
public def Dinf.totalVal (c : Nat) : D∞ →ₛ (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ :=
  ƛₛ I pm ↦ I ⨾ Dinf.sigmaAt c pm Dinf.ne ⨾ Dinf.lam (Dinf.sigmaAt c pm)

@[expose]
public def Dinf.motiveAt (c : Nat) : (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞ :=
  ƛₛ pm i ↦ i ⨾ Dinf.mu c i ⨾ pm i Dinf.ne ⨾ Dinf.lam (pm i)

@[expose]
public def Dinf.motiveVal (c : Nat) : D∞ →ₛ (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ :=
  ƛₛ I pm ↦ I ⨾ Dinf.motiveAt c pm Dinf.ne ⨾ Dinf.lam (Dinf.motiveAt c pm)

public theorem Dinf.callNe_motiveVal_ne_bot (h : Dinf.appNe (Dinf.totalVal c I pm) d ≠ ⊥) :
    Dinf.callNe (Dinf.motiveVal c I pm) d Dinf.ne ≠ ⊥ := by
  by_cases hI : I = ⊥
  · simp [hI, Dinf.totalVal] at h
  by_cases hd : d = ⊥
  · simp [hd, Dinf.totalVal, Dinf.sigmaAt, Dinf.appNe_seq, Dinf.appNe_lam] at h
  by_cases h₀ : pm Dinf.ne Dinf.ne = ⊥
  · simp [h₀, Dinf.totalVal, Dinf.sigmaAt] at h
  by_cases h₁ : pm d Dinf.ne = ⊥
  · simp [h₁, Dinf.totalVal, Dinf.sigmaAt, Dinf.appNe_lam, Dinf.seq_of_ne_bot hI,
      Dinf.seq_of_ne_bot hd, Dinf.seq_of_ne_bot h₀] at h
  simp [Dinf.callNe, Dinf.motiveVal, Dinf.motiveAt, Dinf.appNe_seq, Dinf.appNe_lam,
    Dinf.seq_of_ne_bot hI, Dinf.seq_of_ne_bot hd, Dinf.seq_of_ne_bot h₀, Dinf.seq_of_ne_bot h₁, h₁]

@[expose]
public def Sig.action (Δ : Sig s) (c a : Nat) (k : Fin a) :
    (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞ →ₛ D∞ →ₛ D∞ :=
  if hc : c < s then
    if ha : a = (Δ ⟨c, hc⟩).arity then
      ƛₛ pm j r u ↦ ⟦ (fun x : Fin c => Sig.action Δ x.val) ∣ (Δ ⟨c, hc⟩).actionTm (Fin.cast ha k) ⟧ᵈ
        (∅ ∷ (⟦ (fun x : Fin c => Sig.action Δ x.val) ∣ (Δ ⟨c, hc⟩).index ⟧ᵈ ∅ ⨾ Dinf.strictFam c)
          ∷ Dinf.totalVal c (⟦ (fun x : Fin c => Sig.action Δ x.val) ∣ (Δ ⟨c, hc⟩).index ⟧ᵈ ∅) pm
          ∷ Dinf.motiveVal c (⟦ (fun x : Fin c => Sig.action Δ x.val) ∣ (Δ ⟨c, hc⟩).index ⟧ᵈ ∅) pm
          ∷ j ∷ (⟦ (fun x : Fin c => Sig.action Δ x.val) ∣ (Δ ⟨c, hc⟩).index ⟧ᵈ ∅ ⨾ r) ∷ u)
    else ƛₛ _ _ _ u ↦ u
  else ƛₛ _ _ _ u ↦ u
termination_by c
decreasing_by all_goals exact x.isLt

@[expose]
public def Sig.actions (Δ : Sig s) : ActionEnv k := fun c => Δ.action c.val

public scoped instance {Δ : Sig s} : CoeT (Sig s) Δ (ActionEnv k) := ⟨Δ.actions⟩

@[simp]
public theorem Decl.eval_family (D : Decl s) (ρ : ValEnv n) :
    ⟦ Δ ∣ (D.family : Tm s n) ⟧ᵈ ρ = ⟦ Δ ∣ (D.indexTy : Tm s n) ⟧ᵈ ρ ⨾ Dinf.strictFam D.code := by
  simp [Decl.family, Dinf.strictFam, Dinf.seq_of_ne_bot]

public theorem Decl.eval_total (D : Decl s) (P : Tm s (n + 2)) (ρ : ValEnv n) :
    ⟦ Δ ∣ D.total P ⟧ᵈ ρ
      = Dinf.totalVal D.code (⟦ Δ ∣ (D.indexTy : Tm s n) ⟧ᵈ ρ) (ƛₛ i x ↦ ⟦ Δ ∣ P ⟧ᵈ (ρ ∷ i ∷ x)) := by
  simp [Decl.total, Dinf.totalVal, Dinf.sigmaAt, Dinf.seq_assoc]

public theorem Decl.eval_motive (D : Decl s) (P : Tm s (n + 2)) (ρ : ValEnv n) :
    ⟦ Δ ∣ D.motive P ⟧ᵈ ρ
      = Dinf.motiveVal D.code (⟦ Δ ∣ (D.indexTy : Tm s n) ⟧ᵈ ρ) (ƛₛ i x ↦ ⟦ Δ ∣ P ⟧ᵈ (ρ ∷ i ∷ x)) := by
  simp [Decl.motive, Dinf.motiveVal, Dinf.motiveAt, Dinf.seq_assoc]

public theorem Decl.eval_recursor (Δ : ActionEnv s) (D : Decl s) (P : Tm s (n + 2))
    (e : Fin D.arity → Tm s (n + 2)) (ρ : ValEnv n) :
    ⟦ Δ ∣ D.recursor P e ⟧ᵈ ρ
      = ⟦ Δ ∣ (D.indexTy : Tm s n) ⟧ᵈ ρ ⨾
        Dinf.elimFun (Dinf.methodsTest _ ⟦ Δ ∣ P ⟧ᵈ (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ)
          (Dinf.elimFix _ (Δ D.code D.arity) ⟦ Δ ∣ P ⟧ᵈ (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ) := by
  have hM : ∀ i x, Dinf.methodsTest _ ⟦ Δ ∣ P.weakenUnder2 ⟧ᵈ
      (fun k => ⟦ Δ ∣ (e k).weakenUnder2 ⟧ᵈ) (ρ ∷ i ∷ x)
      = Dinf.methodsTest _ ⟦ Δ ∣ P ⟧ᵈ (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ := fun i x =>
    Dinf.methodsTest_congr (fun _ _ => Tm.eval_weakenUnder2 ..) fun _ _ _ => Tm.eval_weakenUnder2 ..
  have hR : ∀ i x, Dinf.elimFix _ (Δ D.code D.arity) ⟦ Δ ∣ P.weakenUnder2 ⟧ᵈ
      (fun k => ⟦ Δ ∣ (e k).weakenUnder2 ⟧ᵈ)
      (ρ ∷ i ∷ x) = Dinf.elimFix _ (Δ D.code D.arity) ⟦ Δ ∣ P ⟧ᵈ (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ :=
    fun i x => Dinf.elimFix_congr (fun _ _ => Tm.eval_weakenUnder2 ..)
      fun _ _ _ => Tm.eval_weakenUnder2 ..
  by_cases hm : Dinf.methodsTest _ ⟦ Δ ∣ P ⟧ᵈ (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ = ⊥
  · simp [Decl.recursor, hM, hR, Dinf.elimFun, hm, Dinf.seq_assoc, Dinf.seq_bot_right]
  · simp [Decl.recursor, hM, hR, Dinf.elimFun, Dinf.elimFix_eq _ _ _ _ _ _ Dinf.ne, Dinf.seq_assoc,
      Dinf.seq_of_ne_bot hm]

public theorem Dinf.callNe_elimFun (m : D∞) (g : D∞ →ₛ D∞ →ₛ D∞) (a y : D∞) :
    Dinf.callNe (Dinf.elimFun m g) a y = m ⨾ a ⨾ y ⨾ g a y := by
  simp [Dinf.callNe, Dinf.elimFun]
  by_cases hm : m = ⊥
  · simp [hm]
  by_cases ha : a = ⊥
  · simp [ha]
  by_cases hy : y = ⊥
  · simp [hy]
  simp [Dinf.seq_of_ne_bot hm, Dinf.seq_of_ne_bot ha, Dinf.seq_of_ne_bot hy, Dinf.appNe_lam]

public theorem Dinf.callNe_seq (I r a y : D∞) :
    Dinf.callNe (I ⨾ r) a y = I ⨾ Dinf.callNe r a y := by
  by_cases hI : I = ⊥
  · simp [hI, Dinf.callNe, Dinf.appNe_seq, Dinf.seq_bot_right]
  · simp [Dinf.seq_of_ne_bot hI]

public theorem Sig.eval_recursor (Δ : Sig s) (c : Fin s) (P : Tm s (n + 2))
    (e : Fin Δ[c].arity → Tm s (n + 2)) (ρ : ValEnv n) :
    ⟦ Δ ∣ Δ[c].recursor P e ⟧ᵈ ρ
      = ⟦ Δ ∣ (Δ[c].indexTy : Tm s n) ⟧ᵈ ρ ⨾
        Dinf.elimFun (Dinf.methodsTest _ ⟦ Δ ∣ P ⟧ᵈ (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ)
          (Dinf.elimFix _ ((Δ : ActionEnv s) c Δ[c].arity) ⟦ Δ ∣ P ⟧ᵈ (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ) :=
  Decl.eval_recursor _ _ P e ρ

@[expose]
public def Sig.indexDen (Δ : Sig s) (c : Fin s) : D∞ :=
  ⟦ (fun x : Fin c => Sig.action Δ x.val) ∣ (Δ c).index ⟧ᵈ ∅

public theorem Sig.actions_sem (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity) (pm : D∞ →ₛ D∞ →ₛ D∞) (i r u : D∞) :
    (Δ : ActionEnv k) c (Δ.prefix hk)[c].arity j pm i r u
      = ⟦ Δ ∣ (Δ (Fin.castLE hk c)).body j ∣ 1 ⟧⁺
          (Dinf.callNe (Dinf.motiveVal c (Δ.indexDen (Fin.castLE hk c)) pm))
          (∅ ∷ (Δ.indexDen (Fin.castLE hk c) ⨾ Dinf.strictFam c) ∷ i)
          (∅ ∷ Dinf.totalVal c (Δ.indexDen (Fin.castLE hk c)) pm ∷ i)
          (Dinf.callNe (Δ.indexDen (Fin.castLE hk c) ⨾ r)) u := by
  have hc := lt_of_lt_of_le c.isLt hk
  simp [Sig.actions, Sig.action, hc, Entry.actionTm,
    show (Δ.prefix hk)[c].arity = (Δ ⟨c, hc⟩).arity from rfl]
  have e₁ : ∀ X T M R : D∞, (Subst.pair (# 5) (# 2) : Subst 2 6 c).eval
      (fun x : Fin c => Sig.action Δ x.val) (∅ ∷ X ∷ T ∷ M ∷ i ∷ R ∷ u) = ∅ ∷ X ∷ i :=
    fun _ _ _ _ => Env.ext fun x => by match x with | 0 => rfl | 1 => rfl
  have e₂ : ∀ X T M R : D∞, (Subst.pair (# 4) (# 2) : Subst 2 6 c).eval
      (fun x : Fin c => Sig.action Δ x.val) (∅ ∷ X ∷ T ∷ M ∷ i ∷ R ∷ u) = ∅ ∷ T ∷ i :=
    fun _ _ _ _ => Env.ext fun x => by match x with | 0 => rfl | 1 => rfl
  refine ((Tm.eval_map _ _ _ _ _ _).1 _ _).trans ?_
  rw [e₁, e₂]
  rfl

end

end

end Normalization
