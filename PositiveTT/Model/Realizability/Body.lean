module

public import PositiveTT.Model.Realizability.Valid
import PositiveTT.Syntax.PolarityProperties
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

namespace Realizability

open Realizability

public theorem Sig.eval_indexTy (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (ρ : ValEnv n) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].indexTy ⟧ᵈ ρ = Δ.indexVal (Fin.castLE hk c) := by
  rw [Decl.indexTy, Sig.decl, Tm.ofClosed, Tm.eval_rename,
    Tm.eval_embed (Nat.le_of_lt c.isLt) (fun _ => rfl), Sig.indexVal]
  exact congrArg _ (Env.ext fun i => i.elim0)

theorem Sig.eval_body (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (j : Fin (Δ.prefix hk)[c].arity)
    (X i : Tm k n) (ρ : ValEnv n) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].body j [/ X , i ] ⟧ᵈ ρ
      = Δ.bodyVal (Fin.castLE hk c) j (⟦ Δ ∣ X ⟧ᵈ ρ) (⟦ Δ ∣ i ⟧ᵈ ρ) := by
  rw [Sig.decl_body_subst2, Tm.eval_subst, Subst.eval_pair, Sig.decl_body_zero]
  exact Tm.eval_embed (Nat.le_of_lt c.isLt) (fun _ => rfl) _ _

@[expose]
public noncomputable def Sig.recVal (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (ρ : ValEnv n) : D∞ →ₛ D∞ →ₛ D∞ :=
  Dinf.recursor (Δ.prefix hk)[c].arity (Δ.descEnv c _) (fun j => ⟦ Δ ∣ e j ⟧ᵈ) ρ

public theorem Sig.recVal_fix (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (ρ : ValEnv n)
    (j : Fin (Δ.prefix hk)[c].arity) (d v : D∞) :
    Δ.recVal hk c e ρ d (Dinf.inj j v)
      = ⟦ Δ ∣ e j ⟧ᵈ (ρ ∷ d ∷ ⟦ Δ ∣ (Δ (Fin.castLE hk c)).body j ∣ Fin.last 1 ⟧⁺
          (∅ ∷ Dinf.fam c ∷ d) (Δ.recVal hk c e ρ) v) := by
  rw [Sig.recVal, Dinf.recursor_fix, Dinf.dispatch_inj]
  simp [Sig.descEnv_body Δ hk c j]

theorem Sig.eval_recursor (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (ρ : ValEnv n) :
    Dinf.call (⟦ Δ ∣ (Δ.prefix hk)[c].recursor e ⟧ᵈ ρ) = Δ.recVal hk c e ρ := by
  refine ScottContinuousF.ext fun d => ScottContinuousF.ext fun x => ?_
  simp [Decl.recursor, Sig.recVal, Dinf.call_apply]
  exact congrArg (fun f : D∞ →ₛ D∞ →ₛ D∞ => f d x)
    (Dinf.recursor_congr fun _ _ _ => Tm.eval_weakenUnder2 ..)

public theorem Sig.eval_elim (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (ix t : Tm k n) (ρ : ValEnv n) :
    ⟦ Δ ∣ Tm.elim c (Δ.prefix hk)[c].arity e ix t ⟧ᵈ ρ
      = Δ.recVal hk c e ρ (⟦ Δ ∣ ix ⟧ᵈ ρ) (⟦ Δ ∣ t ⟧ᵈ ρ) := by
  simp [Sig.recVal]

theorem Sig.eval_fam (Δ : Sig s) (c : Fin k) (ρ : ValEnv n) :
    ⟦ Δ ∣ (ƛ (μ c # 0) : Tm k n) ⟧ᵈ ρ = Dinf.fam c := by
  simp [Tm.eval]
  rfl

public theorem Sig.eval_argTy (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (j : Fin (Δ.prefix hk)[c].arity)
    (ix : Tm k n) (ρ : ValEnv n) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].body j [/ ƛ (μ c # 0) , ix ] ⟧ᵈ ρ
      = Δ.bodyVal (Fin.castLE hk c) j (Dinf.fam c) (⟦ Δ ∣ ix ⟧ᵈ ρ) := by
  rw [Sig.eval_body, Sig.eval_fam]

public theorem Sig.eval_argTotal (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity)
    (P : Tm k (n + 2)) (ρ : ValEnv n) (d : D∞) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].body j [/ ⇡ ((Δ.prefix hk)[c].total P) , # 0 ] ⟧ᵈ (ρ ∷ d)
      = Δ.bodyVal (Fin.castLE hk c) j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ ρ) d := by
  rw [Sig.eval_body, Tm.eval_weaken]
  simp

public theorem Sig.eval_up (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (j : Fin (Δ.prefix hk)[c].arity)
    (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (ix u : Tm k n)
    (ρ : ValEnv n) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].up j e ix u ⟧ᵈ ρ
      = ⟦ Δ ∣ (Δ (Fin.castLE hk c)).body j ∣ Fin.last 1 ⟧⁺ (∅ ∷ Dinf.fam c ∷ ⟦ Δ ∣ ix ⟧ᵈ ρ)
          (Δ.recVal hk c e ρ) (⟦ Δ ∣ u ⟧ᵈ ρ) := by
  rw [Decl.up, Sig.decl_code, (Tm.eval_map _ _ _ _).1, Subst.eval_pair, Sig.eval_fam,
    Sig.eval_recursor, Sig.decl_body_zero]
  exact (Tm.mapDen_embed (Nat.le_of_lt c.isLt) (fun _ => rfl) _ _ _ _ _).1

public theorem Sig.eval_down (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (j : Fin (Δ.prefix hk)[c].arity)
    (ix u : Tm k n) (ρ : ValEnv n) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].down j ix u ⟧ᵈ ρ
      = ⟦ Δ ∣ (Δ (Fin.castLE hk c)).body j ∣ Fin.last 1 ⟧⁻ (∅ ∷ Dinf.fam c ∷ ⟦ Δ ∣ ix ⟧ᵈ ρ)
          (Dinf.call Dinf.star) (⟦ Δ ∣ u ⟧ᵈ ρ) := by
  rw [Decl.down, Sig.decl_code, (Tm.eval_map _ _ _ _).2, Subst.eval_pair, Sig.eval_fam,
    Sig.decl_body_zero]
  exact (Tm.mapDen_embed (Nat.le_of_lt c.isLt) (fun _ => rfl) _ _ _ _ _).2

public theorem Sig.eval_methodTy (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity)
    (P : Tm k (n + 2)) (ρ : ValEnv n) (d v : D∞) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].methodTy j P ⟧ᵈ (ρ ∷ d ∷ v)
      = ⟦ Δ ∣ P ⟧ᵈ (ρ ∷ d ∷ Dinf.inj j
          (⟦ Δ ∣ (Δ (Fin.castLE hk c)).body j ∣ Fin.last 1 ⟧⁻ (∅ ∷ Dinf.fam c ∷ d)
            (Dinf.call Dinf.star) v)) := by
  rw [Decl.methodTy, Tm.eval_subst2, Tm.eval_weakenUnder2]
  simp [Sig.eval_down Δ hk c j]

theorem Sig.Sound.index_stage {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k) :
    ∃ ℓI ≤ Δ[c].level,
      ⊨[Δ.stage c W] Δ.indexVal c ∼ Δ.indexVal c ∈[ℓI] Δ.idx c (Δ.stage c W) := by
  obtain ⟨ℓI, hle, tyI⟩ := (WfSig.entry_wf hΔ c).index
  have hadm := Δ.recompute_admissible c (Δ.stage_levels hW.levels c) (hW.finite.stage Δ c)
  obtain ⟨⟨R, d⟩, -, -⟩ := (ih 0 ∅ _ _ _ tyI _ hadm).types (Models.nil _ _ ∅ ∅)
  have d' : ⊨[Δ.stage c W] Δ.indexVal c ∼ Δ.indexVal c ∈[ℓI] R :=
    Decode.agree ((Sig.recompute_agree hW hc (Δ.stageLike_stage c W)).mono hle) d
  refine ⟨ℓI, hle, ?_⟩
  rw [Sig.idx, Decode.per_eq d']
  exact d'

public theorem Sig.Sound.index {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) :
    ∃ ℓI ≤ Δ[c].level, ⊨[W] Δ.indexVal c ∼ Δ.indexVal c ∈[ℓI] Δ.idx c (Δ.stage c W) := by
  obtain ⟨ℓI, hle, d⟩ := ih.index_stage hΔ hW hc
  refine ⟨ℓI, hle, Decode.extend (Δ.stage_le c W) (fun ℓ lt => ?_) d⟩
  exact Δ.stage_agree hW.levels c ℓ (lt_of_lt_of_le lt hle)

public theorem Sig.Sound.body {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) (hV : Δ.StageLike c W V) (hlev : Δ.Levels V)
    (hfin : V.Finite) (ha : c.val ≤ a) (X : Δ.idx c (Δ.stage c W) →ₚ PER D∞)
    (hX : V a = some ⟨Δ[c].level, Δ.idx c (Δ.stage c W), X⟩) (j : Fin (Δ c).arity)
    (r : i ~ i' ∈ₚ Δ.idx c (Δ.stage c W)) :
    ∃ ℓ₀ ≤ Δ[c].level, ∃ R,
      ⊨[V] Δ.bodyVal c j (Dinf.fam a) i ∼ Δ.bodyVal c j (Dinf.fam a) i' ∈[ℓ₀] R := by
  obtain ⟨ℓ₀, hle, tyB⟩ := Sig.body_typed hΔ c j
  have hadm := Δ.recompute_admissible c hlev hfin
  have agree : World.Agree Δ[c].level (Δ.recompute c V) V := Sig.recompute_agree hW hc hV
  obtain ⟨ℓI, hI, dI⟩ := ih.index_stage hΔ hW hc
  have dIV := Decode.extend hV.le (fun ℓ lt => hV.agree hlev ℓ (lt_of_lt_of_le lt hI)) dI
  have dIR := Decode.agree (agree.mono hI).symm dIV
  have hXR : Δ.recompute c V a = some ⟨Δ[c].level, Δ.idx c (Δ.stage c W), X⟩ := by
    simp [Sig.recompute, show ¬ (a < s ∧ a < c.val) by omega, hX]
  obtain ⟨F, dFam, hF⟩ := Decode.pi_eval
    (υ := 𝓤 (Δ c).level) (υ' := 𝓤 (Δ c).level)
    (dIR.cumul (hI.trans (Nat.le_succ _))) fun _ _ _ => ⟨_, by simp; exact Decode.univ _⟩
  have rX : Dinf.fam a ~ Dinf.fam a ∈ₚ PiRel Dinf.app _ F := by
    intro d d' rd
    rw [hF d d' _ _ rd (by simp; exact Decode.univ _)]
    exact univRel_iff.mpr ⟨_, by simp; exact DecodeAt.mu hXR le_rfl rd⟩
  have hρ := ((Models.nil _ _ ∅ ∅).cons dFam rX).cons (τ := ⇡ (Δ c).index)
    (by simpa [Sig.indexVal] using dIR) r
  obtain ⟨⟨R, d⟩, -, -⟩ := (ih _ _ _ _ _ tyB _ hadm).types hρ
  exact ⟨ℓ₀, hle, R, Decode.agree (agree.mono hle) d⟩

public theorem Sig.Sound.decodes {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) (hV : Δ.StageLike c W V) (hlev : Δ.Levels V)
    (hfin : V.Finite) (ha : c.val ≤ a) (X : Δ.idx c (Δ.stage c W) →ₚ PER D∞)
    (hX : V a = some ⟨Δ[c].level, Δ.idx c (Δ.stage c W), X⟩) (j : Fin (Δ c).arity) :
    Decodes V (Δ.idx c (Δ.stage c W))
      (Δ.bodyVal c j (Dinf.fam a)) (Δ.bodyVal c j (Dinf.fam a)) := by
  intro _ _ r
  obtain ⟨ℓ₀, _, R, d⟩ := ih.body hΔ hW hc hV hlev hfin ha X hX j r
  exact ⟨ℓ₀, R, d⟩

theorem Sig.fix_extend {Δ : Sig s} {c : Fin s} (hW : Δ.Admissible k W) (hc : c.val < k)
    (hK : K ≤ Δ[c].level)
    (d : ⊨[(Δ.stage c W).set c Δ[c].level _ (Δ.fix c (Δ.stage c W))] u ∼ v ∈[K] R) :
    ⊨[W] u ∼ v ∈[K] R := by
  obtain ⟨hle, hag⟩ := Sig.fix_world hW hc
  exact Decode.extend hle (fun ℓ lt => hag ℓ (lt_of_lt_of_le lt hK)) d

theorem Tm.decode_absent (A : Tm s' m) (habs : A.VarAbsent i)
    (hbdd : BddAbove ({W₁, W₂} : Set World)) (hag : ∀ ℓ < k, World.Agree ℓ W₁ W₂)
    (ag₁ : Env.Agree i ρ₁ σ₁) (ag₂ : Env.Agree i ρ₂ σ₂)
    (h₁ : ⊨[W₁] ⟦ Δ ∣ A ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ ρ₂ ∈[k] R)
    (h₂ : ⊨[W₂] ⟦ Δ ∣ A ⟧ᵈ σ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ σ₂ ∈[k] R') : R = R' := by
  rw [← Tm.eval_varAbsent A habs ag₁, ← Tm.eval_varAbsent A habs ag₂] at h₂
  exact Decode.meet_eq hbdd hag h₁ h₂

theorem Tm.decode_mono (A : Tm s' m) (hbdd : BddAbove ({W₁, W₂} : Set World))
    (hag : ∀ ℓ < k, World.Agree ℓ W₁ W₂)
    (hX : W₁ a₁ = some ⟨l, I, X⟩) (hY : W₂ a₂ = some ⟨l, I, Y⟩)
    (hXY : ∀ d x y, x ~ y ∈ₚ X d → x ~ y ∈ₚ Y d)
    (hρ₁ : ρ₁.get i = Dinf.fam a₁) (hσ₁ : σ₁.get i = Dinf.fam a₂)
    (ag₁ : Env.Agree i ρ₁ σ₁) (ag₂ : Env.Agree i ρ₂ σ₂)
    (h₁ : ⊨[W₁] ⟦ Δ ∣ A ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ ρ₂ ∈[k] R)
    (h₂ : ⊨[W₂] ⟦ Δ ∣ A ⟧ᵈ σ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ σ₂ ∈[k] R') :
    (A.VarPositive i → ∀ x y, x ~ y ∈ₚ R → x ~ y ∈ₚ R') ∧
    (A.VarNegative i → ∀ x y, x ~ y ∈ₚ R' → x ~ y ∈ₚ R) := by
  induction A generalizing R R' with
  | var x =>
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain rfl := Tm.decode_absent _ (Tm.varAbsent_of_var (.inl hp)) hbdd hag ag₁ ag₂ h₁ h₂
      exact fun _ _ r => r
    · obtain rfl := Tm.decode_absent _ (Tm.varAbsent_of_var (.inr hn)) hbdd hag ag₁ ag₂ h₁ h₂
      exact fun _ _ r => r
  | app f a _ _ =>
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · rcases Tm.app_varPolar (.inl hp) with ⟨rfl, habs, -⟩ | habs
      · have e := Tm.eval_varAbsent (Δ := Δ) a habs ag₁
        simp [hρ₁] at h₁
        simp [hσ₁, ← e] at h₂
        obtain ⟨_, _, _, _, entry₁, -, -, -, -, rfl⟩ := DecodeAt.mu_left h₁
        obtain ⟨_, _, _, _, entry₂, -, -, -, -, rfl⟩ := DecodeAt.mu_left h₂
        cases hX.symm.trans entry₁
        cases hY.symm.trans entry₂
        exact hXY _
      · obtain rfl := Tm.decode_absent _ habs hbdd hag ag₁ ag₂ h₁ h₂
        exact fun _ _ r => r
    · rcases Tm.app_varPolar (.inr hn) with ⟨rfl, -, hneg⟩ | habs
      · exact absurd hn hneg
      · obtain rfl := Tm.decode_absent _ habs hbdd hag ag₁ ag₂ h₁ h₂
        exact fun _ _ r => r
  | pi τ υ ihτ ihυ =>
    obtain ⟨A₁, F₁, dom₁, cod₁, rfl⟩ :=
      Decode.pi_inv (by simpa using h₁ : ⊨[W₁] Dinf.pi _ _ ∼ Dinf.pi _ _ ∈[_] R)
    obtain ⟨A₂, F₂, dom₂, cod₂, rfl⟩ :=
      Decode.pi_inv (by simpa using h₂ : ⊨[W₂] Dinf.pi _ _ ∼ Dinf.pi _ _ ∈[_] R')
    have iτ := ihτ hρ₁ hσ₁ ag₁ ag₂ dom₁ dom₂
    have iυ := fun d d' (r₁ : d ~ d' ∈ₚ A₁) (r₂ : d ~ d' ∈ₚ A₂) =>
      ihυ (by simpa using hρ₁)
        (by simpa using hσ₁) (ag₁.cons d) (ag₂.cons d') (by simpa using cod₁ d d' r₁)
        (by simpa using cod₂ d d' r₂)
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain ⟨nτ, pυ⟩ := Tm.varPolarity_pi_le.mp hp
      intro f g r d d' r₂
      have r₁ := iτ.2 nτ d d' r₂
      exact (iυ d d' r₁ r₂).1 pυ _ _ (r d d' r₁)
    · obtain ⟨pτ, nυ⟩ := Tm.varPolarity_pi_le.mp hn
      intro f g r d d' r₁
      have r₂ := iτ.1 pτ d d' r₁
      exact (iυ d d' r₁ r₂).2 nυ _ _ (r d d' r₂)
  | sigma τ υ ihτ ihυ =>
    obtain ⟨A₁, F₁, dom₁, cod₁, rfl⟩ :=
      Decode.sigma_inv (by simpa using h₁ : ⊨[W₁] Dinf.sigma _ _ ∼ Dinf.sigma _ _ ∈[_] R)
    obtain ⟨A₂, F₂, dom₂, cod₂, rfl⟩ :=
      Decode.sigma_inv (by simpa using h₂ : ⊨[W₂] Dinf.sigma _ _ ∼ Dinf.sigma _ _ ∈[_] R')
    have iτ := ihτ hρ₁ hσ₁ ag₁ ag₂ dom₁ dom₂
    have iυ := fun d d' (r₁ : d ~ d' ∈ₚ A₁) (r₂ : d ~ d' ∈ₚ A₂) =>
      ihυ (by simpa using hρ₁)
        (by simpa using hσ₁) (ag₁.cons d) (ag₂.cons d') (by simpa using cod₁ d d' r₁)
        (by simpa using cod₂ d d' r₂)
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain ⟨pτ, pυ⟩ := Tm.varPolarity_sigma_le.mp hp
      intro p q ⟨r₁, r⟩
      have r₂ := iτ.1 pτ _ _ r₁
      exact ⟨r₂, (iυ _ _ r₁ r₂).1 pυ _ _ r⟩
    · obtain ⟨nτ, nυ⟩ := Tm.varPolarity_sigma_le.mp hn
      intro p q ⟨r₂, r⟩
      have r₁ := iτ.2 nτ _ _ r₂
      exact ⟨r₁, (iυ _ _ r₁ r₂).2 nυ _ _ r⟩
  | lam => exact (Decode.not_lam h₁).elim
  | pair => exact (Decode.not_pair h₁).elim
  | top | star | «refl» | u =>
    obtain rfl := Tm.decode_absent _ (by simp [Tm.VarAbsent]) hbdd hag ag₁ ag₂ h₁ h₂
    exact ⟨fun _ _ _ r => r, fun _ _ _ r => r⟩
  | fst | snd | id | j | topElim | mu | ctor | elim =>
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain rfl := Tm.decode_absent _ (Tm.varAbsent_of_rigid rfl (.inl hp)) hbdd hag ag₁ ag₂ h₁ h₂
      exact fun _ _ r => r
    · obtain rfl := Tm.decode_absent _ (Tm.varAbsent_of_rigid rfl (.inr hn)) hbdd hag ag₁ ag₂ h₁ h₂
      exact fun _ _ r => r

theorem Tm.decode_mono_set (A : Tm s' 2) {S : World} {X Y : I →ₚ PER D∞} (ha : S a = none)
    (hb : S b = none) (hab : a ≠ b) (hXY : ∀ d x y, x ~ y ∈ₚ X d → x ~ y ∈ₚ Y d)
    (pos : A.VarPositive 1)
    (h₁ : ⊨[S.set a l I X] ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.fam a ∷ i₁) ∼ ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.fam a ∷ i₂) ∈[l] R)
    (h₂ : ⊨[S.set b l I Y] ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.fam b ∷ i₁) ∼ ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.fam b ∷ i₂) ∈[l] R')
    (r : x ~ y ∈ₚ R) : x ~ y ∈ₚ R' := by
  refine (Tm.decode_mono (l := l) _ ?_ ?_ ?_ ?_ hXY rfl rfl ?_ ?_ h₁ h₂).1 pos _ _ r
  · exact World.bddAbove_set ha hb hab I I X Y
  · exact fun _ hℓ => (World.upTo_set ha hℓ I X).trans (World.upTo_set hb hℓ I Y).symm
  all_goals simp [World.set_apply]

theorem Sig.body_mono {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) {X Y : Δ.idx c (Δ.stage c W) →ₚ PER D∞}
    (hXY : ∀ d x y, x ~ y ∈ₚ X d → x ~ y ∈ₚ Y d) (j : Fin (Δ c).arity)
    (r : i ~ i' ∈ₚ Δ.idx c (Δ.stage c W))
    (m : u ~ u' ∈ₚ Decode.per ((Δ.stage c W).set c Δ[c].level _ X)
      (Δ.bodyVal c j (Dinf.fam c) i) (Δ.bodyVal c j (Dinf.fam c) i')) :
    u ~ u' ∈ₚ Decode.per ((Δ.stage c W).set c Δ[c].level _ Y)
      (Δ.bodyVal c j (Dinf.fam c) i) (Δ.bodyVal c j (Dinf.fam c) i') := by
  have := c.isLt
  have hfin := hW.finite.stage Δ c
  have body : ∀ a (Z : Δ.idx c (Δ.stage c W) →ₚ PER D∞), W.Fresh c a → c.val ≤ a →
      ∃ ℓ₀ ≤ Δ[c].level, ∃ R, ⊨[(Δ.stage c W).set a Δ[c].level _ Z]
        Δ.bodyVal c j (Dinf.fam a) i ∼ Δ.bodyVal c j (Dinf.fam a) i' ∈[ℓ₀] R := by
    intro a Z fresh ha
    obtain ⟨sv, lev⟩ := Δ.stageLike_set hW.levels fresh _ Z
    exact ih.body hΔ hW hc sv lev (hfin.set _ _ _ _) ha Z (by simp [World.set_apply]) j r
  obtain ⟨a, hs, ha⟩ := hW.finite.fresh s
  have f₀ : W.Fresh c c.val := .inl rfl
  have f₁ : W.Fresh c a := .inr ⟨hs, ha⟩
  have hne : c.val ≠ a := by omega
  have pos := Sig.body_varPositive hΔ c j
  obtain ⟨_, h₁, R₁, d₁⟩ := body c.val X f₀ le_rfl
  obtain ⟨_, h₂, R₂, d₂⟩ := body a Y f₁ (by omega)
  obtain ⟨_, h₃, R₃, d₃⟩ := body c.val Y f₀ le_rfl
  rw [Decode.per_eq d₁] at m
  rw [Decode.per_eq d₃]
  refine Tm.decode_mono_set _ (Δ.stage_none f₁) (Δ.stage_none f₀) hne.symm (fun _ _ _ r => r) pos
    (d₂.cumul h₂) (d₃.cumul h₃) ?_
  exact Tm.decode_mono_set _ (Δ.stage_none f₀) (Δ.stage_none f₁) hne hXY pos
    (d₁.cumul h₁) (d₂.cumul h₂) m

public theorem Sig.read_mono {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) {X Y : Δ.idx c (Δ.stage c W) →ₚ PER D∞}
    (hXY : ∀ d x y, x ~ y ∈ₚ X d → x ~ y ∈ₚ Y d) (i x y : D∞)
    (h : Δ.read c (Δ.stage c W) X i x y) : Δ.read c (Δ.stage c W) Y i x y := by
  obtain ⟨i', j, u, u', r, rfl, rfl, m⟩ := h
  exact ⟨i', j, u, u', r, rfl, rfl, Sig.body_mono hΔ ih hW hc hXY j r m⟩

public theorem Sig.fix_closed {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) :
    Δ.Closed c (Δ.stage c W) (Δ.fix c (Δ.stage c W)) :=
  fun i x y h _ hX => hX i x y (Sig.read_mono hΔ ih hW hc (fun d _ _ r => Δ.fix_le hX d r) i x y h)

public theorem Sig.fix_intro {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) (j : Fin (Δ c).arity)
    (r : i ~ i' ∈ₚ Δ.idx c (Δ.stage c W))
    (h : ⊨[W] Δ.bodyVal c j (Dinf.fam c) i ∼ Δ.bodyVal c j (Dinf.fam c) i' ∈[K] R)
    (x : u ~ u' ∈ₚ R) :
    Dinf.inj j u ~ Dinf.inj j u' ∈ₚ (Δ.fix c (Δ.stage c W)) i := by
  have := c.isLt
  have fresh : W.Fresh c c.val := .inl rfl
  obtain ⟨sv, lev⟩ := Δ.stageLike_set hW.levels fresh _ (Δ.fix c (Δ.stage c W))
  obtain ⟨_, hle, R', d⟩ := ih.body hΔ hW hc sv lev
    ((hW.finite.stage Δ c).set _ _ _ _) le_rfl (Δ.fix c (Δ.stage c W))
    (by simp [World.set_apply]) j r
  obtain rfl := Decode.left_eq h (Sig.fix_extend hW hc hle d)
  refine Sig.fix_closed hΔ ih hW hc i _ _ ⟨i', j, u, u', r, rfl, rfl, ?_⟩
  rw [Decode.per_eq d]
  exact x

public theorem Sig.read_fix {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) {X : Δ.idx c (Δ.stage c W) →ₚ PER D∞}
    (hX : ∀ d x y, x ~ y ∈ₚ X d → x ~ y ∈ₚ (Δ.fix c (Δ.stage c W)) d) (j : Fin (Δ c).arity)
    (r : i ~ i' ∈ₚ Δ.idx c (Δ.stage c W)) (r' : i ~ i'' ∈ₚ Δ.idx c (Δ.stage c W))
    (r₀ : i₀ ~ i'' ∈ₚ Δ.idx c (Δ.stage c W))
    (m : u ~ u' ∈ₚ Decode.per ((Δ.stage c W).set c Δ[c].level _ X)
      (Δ.bodyVal c j (Dinf.fam c) i) (Δ.bodyVal c j (Dinf.fam c) i')) :
    ∃ ℓB ≤ Δ[c].level, ∃ RB,
      (⊨[W] Δ.bodyVal c j (Dinf.fam c) i₀ ∼ Δ.bodyVal c j (Dinf.fam c) i'' ∈[ℓB] RB) ∧
      u ~ u' ∈ₚ RB := by
  have := c.isLt
  have hfin := (hW.finite.stage Δ c).set c Δ[c].level _ (Δ.fix c (Δ.stage c W))
  obtain ⟨sv, lev⟩ := Δ.stageLike_set hW.levels (.inl rfl : W.Fresh c c) _ (Δ.fix c (Δ.stage c W))
  have e : (Δ.stage c W).set c Δ[c].level _ (Δ.fix c (Δ.stage c W)) c =
      some ⟨Δ[c].level, _, Δ.fix c (Δ.stage c W)⟩ := by
    simp [World.set_apply]
  have mFix := Sig.body_mono hΔ ih hW hc hX j r m
  rw [(ih.decodes hΔ hW hc sv lev hfin le_rfl _ e j).shift r r' r₀] at mFix
  obtain ⟨ℓB, hℓB, RB, dB⟩ := ih.body hΔ hW hc sv lev hfin le_rfl _ e j r₀
  rw [Decode.per_eq dB] at mFix
  exact ⟨ℓB, hℓB, RB, Sig.fix_extend hW hc hℓB dB, mFix⟩

public theorem Sig.fix_tagged {Δ : Sig s} {c : Fin s} {S : World}
    (h : x ~ y ∈ₚ (Δ.fix c S) i) : ∃ j u, x = Dinf.inj j u := by
  let T : PER D∞ :=
    { rel x y := (∃ j u, x = Dinf.inj j u) ∧ ∃ j u, y = Dinf.inj j u
      sym := ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
      tra := ⟨fun _ _ _ h h' => ⟨h.1, h'.2⟩⟩ }
  have closed : Δ.Closed c S (PERRespND.const _ T) := by
    rintro _ _ _ ⟨_, j, u, u', -, rfl, rfl, -⟩
    exact ⟨⟨j, u, rfl⟩, ⟨j, u', rfl⟩⟩
  exact (h _ closed).1


end Realizability
