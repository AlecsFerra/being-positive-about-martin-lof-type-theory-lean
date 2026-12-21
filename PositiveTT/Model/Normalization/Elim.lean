module

public import PositiveTT.Model.Normalization.Body
import PositiveTT.Model.Normalization.Valid
import PositiveTT.Syntax.PolarityProperties
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

namespace Normalization

open Normalization

public theorem Tm.mapDen_app_absent {f a : Tm s m} (h : (f a).VarAbsent i) (ρ : ValEnv m)
    (g : D∞ →ₛ D∞ →ₛ D∞) (y : D∞) :
    ⟦ Δ ∣ f a ∣ i ⟧⁺ ρ g y = y ∧ ⟦ Δ ∣ f a ∣ i ⟧⁻ ρ g y = y := by
  cases f with
  | var x =>
    by_cases hx : x = i
    · subst hx
      simp [Tm.VarAbsent] at h
      split_ifs at h
    · simp [hx]
  | _ => simp

public theorem Tm.mapDen_indep (A : Tm s m) (i : Fin m) :
    (A.VarPositive i → ∀ ρ ρ' g g', ⟦ Δ ∣ A ∣ i ⟧⁻ ρ g = ⟦ Δ ∣ A ∣ i ⟧⁻ ρ' g') ∧
    (A.VarNegative i → ∀ ρ ρ' g g', ⟦ Δ ∣ A ∣ i ⟧⁺ ρ g = ⟦ Δ ∣ A ∣ i ⟧⁺ ρ' g') := by
  induction A with
  | app f a =>
    refine ⟨fun hp ρ ρ' g g' => ?_, fun hn ρ ρ' g g' => ?_⟩
    · rcases Tm.app_varPolar (.inl hp) with ⟨rfl, -, -⟩ | habs
      · ext y
        simp
      · ext y
        rw [(Tm.mapDen_app_absent habs ρ g y).2, (Tm.mapDen_app_absent habs ρ' g' y).2]
    · rcases Tm.app_varPolar (.inr hn) with ⟨rfl, -, hneg⟩ | habs
      · exact absurd hn hneg
      · ext y
        rw [(Tm.mapDen_app_absent habs ρ g y).1, (Tm.mapDen_app_absent habs ρ' g' y).1]
  | pi τ υ ihτ ihυ =>
    refine ⟨fun hp ρ ρ' g g' => ?_, fun hn ρ ρ' g g' => ?_⟩
    · obtain ⟨nτ, pυ⟩ := Tm.varPolarity_pi_le.mp hp
      ext f
      simp [(ihτ i).2 nτ ρ ρ' g g', fun a => (ihυ i.succ).1 pυ (ρ ∷ a) (ρ' ∷ a) g g']
    · obtain ⟨pτ, nυ⟩ := Tm.varPolarity_pi_le.mp hn
      ext f
      simp [(ihτ i).1 pτ ρ ρ' g g', fun a => (ihυ i.succ).2 nυ (ρ ∷ a) (ρ' ∷ a) g g']
  | sigma τ υ ihτ ihυ =>
    refine ⟨fun hp ρ ρ' g g' => ?_, fun hn ρ ρ' g g' => ?_⟩
    · obtain ⟨pτ, pυ⟩ := Tm.varPolarity_sigma_le.mp hp
      ext f
      simp [(ihτ i).1 pτ ρ ρ' g g', fun a => (ihυ i.succ).1 pυ (ρ ∷ a) (ρ' ∷ a) g g']
    · obtain ⟨nτ, nυ⟩ := Tm.varPolarity_sigma_le.mp hn
      ext f
      simp [(ihτ i).2 nτ ρ ρ' g g', fun a => (ihυ i.succ).2 nυ (ρ ∷ a) (ρ' ∷ a) g g']
  | _ => exact ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

public theorem Decode.strict_lam (h : ⊨[W] ⟦ Δ ∣ ƛ b ⟧ᵈ ρ ∼ x ∈[ℓ] R) : False := by
  simp only [Tm.eval, ScottContinuousF.mk_lam_apply] at h
  exact Decode.not_lam (Decode.unseq_left h)

public theorem Decode.strict_pair (h : ⊨[W] ⟦ Δ ∣ ⸨ a , b ⸩ ⟧ᵈ ρ ∼ x ∈[ℓ] R) : False := by
  simp only [Tm.eval, ScottContinuousF.mk_lam_apply] at h
  exact Decode.not_pair (Decode.unseq_left (Decode.unseq_left h))

public theorem Decode.strict_family (hρ₁ : ρ₁.get i = Dinf.strictFam a)
    (hρ₂ : ρ₂.get i = Dinf.strictFam a) (h : ⊨[V] ⟦ Δ ∣ # i x ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ # i x ⟧ᵈ ρ₂ ∈[k] S) :
    ∃ l I, ∃ X : I →ₚ PER D∞, V a = some ⟨l, I, X⟩ ∧
      ⟦ Δ ∣ x ⟧ᵈ ρ₁ ~ ⟦ Δ ∣ x ⟧ᵈ ρ₂ ∈ₚ I ∧ S = X (⟦ Δ ∣ x ⟧ᵈ ρ₁) := by
  simp only [Tm.eval, ScottContinuousF.mk_lam_apply, hρ₁, hρ₂, Dinf.strictFam,
    Dinf.appNe_lam] at h
  obtain ⟨_, _, _, _, hentry, -, index, e, rfl⟩ := DecodeAt.mu_left
    (Decode.unseq_right (Decode.unseq_right (Decode.unseq_left (Decode.unseq_left h))))
  obtain ⟨-, rfl⟩ := Dinf.mu_inj.mp e
  exact ⟨_, _, _, hentry, index, rfl⟩

public theorem Tm.mapDen_defined (A : Tm s' m) (hX : V a = some ⟨l, I, X⟩) (hW : V.Good)
    (hg : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ X d → g d x ≠ ⊥)
    (hρ₁ : ρ₁.get i = Dinf.strictFam a) (hρ₂ : ρ₂.get i = Dinf.strictFam a)
    (hS : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ ρ₂ ∈[k] S) :
    (∀ x y, x ~ y ∈ₚ S → ⟦ Δ ∣ A ∣ i ⟧⁺ ρ₁ g x ≠ ⊥) ∧
      ⟦ Δ ∣ A ∣ i ⟧⁻ ρ₁ g Dinf.ne ~ Dinf.ne ∈ₚ S := by
  induction A generalizing S with
  | app f b _ _ =>
    have base : (∀ x y, x ~ y ∈ₚ S → x ≠ ⊥) ∧ Dinf.ne ~ Dinf.ne ∈ₚ S :=
      ⟨fun _ _ r => (hS.ne_bot hW r).1, hS.ne_mem hW⟩
    cases f with
    | var x =>
      by_cases hx : x = i
      · subst hx
        obtain ⟨_, _, _, hX', hidx, rfl⟩ := Decode.strict_family hρ₁ hρ₂ hS
        cases hX.symm.trans hX'
        refine ⟨fun x y r => ?_, ?_⟩
        · simp [Dinf.seq_of_ne_bot (base.1 x y r), Dinf.seq_of_ne_bot (hg _ _ x y hidx r)]
        · simpa using base.2
      · simpa [hx] using base
    | _ => simpa using base
  | pi τ υ ihτ ihυ =>
    obtain ⟨AS, FS, domS, codS, rfl⟩ := Decode.strict_pi_inv hS
    have iτ := ihτ hρ₁ hρ₂ domS
    have neS := domS.ne_mem hW
    refine ⟨fun x y r => ?_, ?_⟩
    · have iυ := ihυ (i := i.succ)
        (by simpa using hρ₁) (by simpa using hρ₂) (codS _ _ iτ.2)
      simp only [Tm.mapDen, ScottContinuousF.mk_lam_apply, Dinf.seq_of_ne_bot (domS.ne_bot hW iτ.2).1]
      rw [Dinf.seq_of_ne_bot (iυ.1 _ _ (r _ _ iτ.2))]
      simp
    · have main : ∀ b b', b ~ b' ∈ₚ AS → ⟦ Δ ∣ υ ∣ i.succ ⟧⁻ (ρ₁ ∷ b) g
          (⟦ Δ ∣ τ ∣ i ⟧⁺ ρ₁ g b ⨾ Dinf.appNe Dinf.ne (⟦ Δ ∣ τ ∣ i ⟧⁺ ρ₁ g b)) ~ Dinf.ne
          ∈ₚ FS b := by
        intro b b' rb
        rw [Dinf.appNe_ne, Dinf.seq_of_ne_bot (iτ.1 _ _ rb)]
        refine (ihυ ?_
          ?_ (codS _ _ rb)).2
        · simpa using hρ₁
        · simpa using hρ₂
      simp only [Tm.comapDen, ScottContinuousF.mk_lam_apply,
        Dinf.seq_of_ne_bot ((codS _ _ neS).ne_bot hW (main _ _ neS)).1]
      intro b b' rb
      simpa using main b b' rb
  | sigma τ υ ihτ ihυ =>
    obtain ⟨AS, FS, domS, codS, rfl⟩ := Decode.strict_sigma_inv hS
    have iτ := ihτ hρ₁ hρ₂ domS
    refine ⟨fun x y r => ?_, ?_⟩
    · have iυ := ihυ (i := i.succ)
        (by simpa using hρ₁) (by simpa using hρ₂) (codS _ _ r.1)
      simp only [Tm.mapDen, ScottContinuousF.mk_lam_apply, Dinf.seq_of_ne_bot (iτ.1 _ _ r.1),
        Dinf.seq_of_ne_bot (iυ.1 _ _ r.2)]
      simp
    · have iυ := ihυ (i := i.succ)
        (by simpa using hρ₁) (by simpa using hρ₂) (codS _ _ iτ.2)
      simp only [Tm.comapDen, ScottContinuousF.mk_lam_apply, Dinf.fstNe_ne, Dinf.sndNe_ne,
        Dinf.seq_of_ne_bot (domS.ne_bot hW iτ.2).1, Dinf.seq_of_ne_bot ((codS _ _ iτ.2).ne_bot hW iυ.2).1]
      constructor
      · simpa using iτ.2
      · simpa using iυ.2
  | lam => exact (Decode.strict_lam hS).elim
  | pair => exact (Decode.strict_pair hS).elim
  | _ =>
    refine ⟨fun _ _ r => ?_, ?_⟩
    · simpa using (hS.ne_bot hW r).1
    · simpa using hS.ne_mem hW

public theorem Tm.comap_map (A : Tm s' m) (hX : V a = some ⟨l, I, X⟩) (hW : V.Good)
    (hg : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ X d → g d x ≠ ⊥)
    (hρ₁ : ρ₁.get i = Dinf.strictFam a) (hρ₂ : ρ₂.get i = Dinf.strictFam a)
    (hS : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ ρ₂ ∈[k] S) (hA : A.VarPolar i) :
    ∀ x y, x ~ y ∈ₚ S → ⟦ Δ ∣ A ∣ i ⟧⁻ ρ₁ g (⟦ Δ ∣ A ∣ i ⟧⁺ ρ₁ g x) ~ y ∈ₚ S := by
  induction A generalizing S with
  | app f b _ _ =>
    rcases Tm.app_varPolar hA with ⟨rfl, -, -⟩ | habs
    · obtain ⟨_, _, _, hX', hidx, rfl⟩ := Decode.strict_family hρ₁ hρ₂ hS
      cases hX.symm.trans hX'
      intro x y r
      simpa [Dinf.seq_of_ne_bot (hS.ne_bot hW r).1, Dinf.seq_of_ne_bot (hg _ _ x y hidx r)] using r
    · intro x y r
      rw [(Tm.mapDen_app_absent habs ρ₁ g x).1, (Tm.mapDen_app_absent habs ρ₁ g x).2]
      exact r
  | pi τ υ ihτ ihυ =>
    have dA := Tm.mapDen_defined _ hX hW hg hρ₁ hρ₂ hS
    obtain ⟨AS, FS, domS, codS, rfl⟩ := Decode.strict_pi_inv hS
    obtain ⟨hτ, hυ⟩ := Tm.pi_varPolar hA
    intro x y r
    have hB := Dinf.seq_ne_bot (by simpa only [Tm.mapDen, ScottContinuousF.mk_lam_apply] using dA.1 x y r)
    have main : ∀ b b', b ~ b' ∈ₚ AS → ⟦ Δ ∣ υ ∣ i.succ ⟧⁻ (ρ₁ ∷ b) g
        (⟦ Δ ∣ τ ∣ i ⟧⁺ ρ₁ g b ⨾ Dinf.appNe (⟦ Δ ∣ Π̶ τ υ ∣ i ⟧⁺ ρ₁ g x) (⟦ Δ ∣ τ ∣ i ⟧⁺ ρ₁ g b))
        ~ Dinf.appNe y b' ∈ₚ FS b := by
      intro b b' rb
      have rc := ihτ hρ₁ hρ₂ domS hτ _ _ rb
      have e : FS _ = FS _ := FS.respRelation _ _ (AS.trans rc (AS.symm rb))
      have hz := r _ _ rc
      rw [Dinf.seq_of_ne_bot ((Tm.mapDen_defined τ hX hW hg hρ₁ hρ₂ domS).1 _ _ rb)]
      simp only [Tm.mapDen, ScottContinuousF.mk_lam_apply, Dinf.seq_of_ne_bot hB.1, Dinf.appNe_lam,
        Dinf.seq_of_ne_bot (domS.ne_bot hW rc).1]
      rcases hυ with pυ | nυ
      · rw [(Tm.mapDen_indep υ i.succ).1 pυ (ρ₁ ∷ b)
          (ρ₁ ∷ ⟦ Δ ∣ τ ∣ i ⟧⁻ ρ₁ g (⟦ Δ ∣ τ ∣ i ⟧⁺ ρ₁ g b)) g g, ← e]
        refine ihυ
          ?_ ?_ (codS _ _ rc) (.inl pυ) _ _ hz
        · simpa using hρ₁
        · simpa using hρ₂
      · rw [(Tm.mapDen_indep υ i.succ).2 nυ (ρ₁ ∷ ⟦ Δ ∣ τ ∣ i ⟧⁻ ρ₁ g (⟦ Δ ∣ τ ∣ i ⟧⁺ ρ₁ g b))
          (ρ₁ ∷ b) g g]
        rw [e] at hz
        refine ihυ ?_
          ?_ (codS _ _ rb) (.inr nυ) _ _ hz
        · simpa using hρ₁
        · simpa using hρ₂
    simp only [Tm.comapDen, ScottContinuousF.mk_lam_apply,
      Dinf.seq_of_ne_bot ((codS _ _ (domS.ne_mem hW)).ne_bot hW (main _ _ (domS.ne_mem hW))).1]
    intro b b' rb
    simpa using main b b' rb
  | sigma τ υ ihτ ihυ =>
    obtain ⟨AS, FS, domS, codS, rfl⟩ := Decode.strict_sigma_inv hS
    have dτ := Tm.mapDen_defined τ hX hW hg hρ₁ hρ₂ domS
    obtain ⟨hτ, hυ⟩ := Tm.sigma_varPolar hA
    intro x y r
    have dυ := Tm.mapDen_defined υ (i := i.succ)
      hX hW hg (by simpa using hρ₁) (by simpa using hρ₂) (codS _ _ r.1)
    have rc := ihτ hρ₁ hρ₂ domS hτ _ _ r.1
    have e : FS _ = FS _ := FS.respRelation _ _ (AS.trans rc (AS.symm r.1))
    have key : ⟦ Δ ∣ υ ∣ i.succ ⟧⁻ (ρ₁ ∷ ⟦ Δ ∣ τ ∣ i ⟧⁻ ρ₁ g (⟦ Δ ∣ τ ∣ i ⟧⁺ ρ₁ g (Dinf.fstNe x))) g
        (⟦ Δ ∣ υ ∣ i.succ ⟧⁺ (ρ₁ ∷ Dinf.fstNe x) g (Dinf.sndNe x)) ~ Dinf.sndNe y ∈ₚ
        FS (⟦ Δ ∣ τ ∣ i ⟧⁻ ρ₁ g (⟦ Δ ∣ τ ∣ i ⟧⁺ ρ₁ g (Dinf.fstNe x))) := by
      rcases hυ with pυ | nυ
      · rw [(Tm.mapDen_indep υ i.succ).1 pυ _ (ρ₁ ∷ Dinf.fstNe x) g g, e]
        refine ihυ
          ?_ ?_ (codS _ _ r.1) (.inl pυ) _ _ r.2
        · simpa using hρ₁
        · simpa using hρ₂
      · rw [(Tm.mapDen_indep υ i.succ).2 nυ (ρ₁ ∷ Dinf.fstNe x) _ g g]
        refine ihυ ?_ ?_
          (codS _ _ rc) (.inr nυ) _ _ (e ▸ r.2)
        · simpa using hρ₁
        · simpa using hρ₂
    simp only [Tm.mapDen, Tm.comapDen, ScottContinuousF.mk_lam_apply,
      Dinf.seq_of_ne_bot (dτ.1 _ _ r.1), Dinf.seq_of_ne_bot (dυ.1 _ _ r.2), Dinf.fstNe_pair,
      Dinf.sndNe_pair, Dinf.seq_of_ne_bot (domS.ne_bot hW rc).1,
      Dinf.seq_of_ne_bot ((codS _ _ rc).ne_bot hW key).1]
    constructor
    · simpa using rc
    · simpa using key
  | lam => exact (Decode.strict_lam hS).elim
  | pair => exact (Decode.strict_pair hS).elim
  | _ => exact fun _ _ r => by simpa using r

public theorem Decode.strict_family_left (hρ : ρ₁.get i = Dinf.strictFam a)
    (h : ⊨[V] ⟦ Δ ∣ # i x ⟧ᵈ ρ₁ ∼ t ∈[k] S) :
    ∃ l I, ∃ X : I →ₚ PER D∞, V a = some ⟨l, I, X⟩ ∧ S = X (⟦ Δ ∣ x ⟧ᵈ ρ₁) := by
  simp only [Tm.eval, ScottContinuousF.mk_lam_apply, hρ, Dinf.strictFam,
    Dinf.appNe_lam] at h
  obtain ⟨_, _, _, _, hentry, -, -, -, rfl⟩ := DecodeAt.mu_left
    (Decode.unseq_left (Decode.unseq_left h))
  exact ⟨_, _, _, hentry, rfl⟩

theorem Decode.absent_eq (A : Tm s' m) (habs : A.VarAbsent i) (ag : Env.Agree i ρ σ)
    (hS : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ ρ ∼ u ∈[k] S) (hC : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ σ ∼ v ∈[k'] C) : S = C := by
  rw [Tm.eval_varAbsent _ habs ag] at hS
  exact Decode.left_eq hS hC

theorem Tm.decode_graph (A : Tm s' m) (hW : V.Good) (hX : V a = some ⟨l, I, X⟩)
    (hΓ : V b = some ⟨l, I, Γ⟩)
    (hleaf : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ X d → x ~ y ⨾ g d' y ⨾ Dinf.pair y (g d' y) ∈ₚ Γ d)
    (hρ₁ : ρ₁.get i = Dinf.strictFam a) (hρ₂ : ρ₂.get i = Dinf.strictFam a)
    (hρ₁' : ρ₁'.get i = Dinf.strictFam b) (ag : Env.Agree i ρ₁ ρ₁')
    (hS : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ ρ₂ ∈[k] S)
    (hC : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ ρ₁' ∼ ⟦ Δ ∣ A ⟧ᵈ ρ₂' ∈[k] C) :
    (A.VarPositive i → ∀ x y, x ~ y ∈ₚ S → x ~ ⟦ Δ ∣ A ∣ i ⟧⁺ ρ₂ g y ∈ₚ C) ∧
    (A.VarNegative i → ∀ x y, x ~ y ∈ₚ C → x ~ ⟦ Δ ∣ A ∣ i ⟧⁻ ρ₂ g y ∈ₚ S) := by
  induction A generalizing S C with
  | app f c' _ _ =>
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · rcases Tm.app_varPolar (.inl hp) with ⟨rfl, habs, -⟩ | habs
      · obtain ⟨_, _, _, hX', hidx, rfl⟩ := Decode.strict_family hρ₁ hρ₂ hS
        obtain ⟨_, _, _, hΓ', rfl⟩ := Decode.strict_family_left hρ₁' hC
        cases hX.symm.trans hX'
        cases hΓ.symm.trans hΓ'
        rw [← Tm.eval_varAbsent c' habs ag]
        intro x y r
        simpa using hleaf _ _ x y hidx r
      · obtain rfl := Decode.absent_eq _ habs ag hS hC
        intro _ y r
        rw [(Tm.mapDen_app_absent habs ρ₂ g y).1]
        exact r
    · rcases Tm.app_varPolar (.inr hn) with ⟨rfl, -, hneg⟩ | habs
      · exact absurd hn hneg
      · obtain rfl := Decode.absent_eq _ habs ag hS hC
        intro _ y r
        rw [(Tm.mapDen_app_absent habs ρ₂ g y).2]
        exact r
  | pi τ υ ihτ ihυ =>
    obtain ⟨AS, FS, domS, codS, rfl⟩ := Decode.strict_pi_inv hS
    obtain ⟨AC, FC, domC, codC, rfl⟩ := Decode.strict_pi_inv hC
    have iτ := ihτ hρ₁ hρ₂ hρ₁' ag domS domC
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain ⟨nτ, pυ⟩ := Tm.varPolarity_pi_le.mp hp
      intro x y r
      have main : ∀ e e', e ~ e' ∈ₚ AC → Dinf.appNe x e ~ ⟦ Δ ∣ υ ∣ i.succ ⟧⁺
          (ρ₂ ∷ ⟦ Δ ∣ τ ∣ i ⟧⁻ ρ₂ g e') g (⟦ Δ ∣ τ ∣ i ⟧⁻ ρ₂ g e' ⨾
            Dinf.appNe y (⟦ Δ ∣ τ ∣ i ⟧⁻ ρ₂ g e')) ∈ₚ FC e := by
        intro e e' re
        have rc := iτ.2 nτ e e' re
        rw [Dinf.seq_of_ne_bot (domS.ne_bot hW rc).2]
        refine (ihυ ?_ ?_ ?_
          (ag.cons e) (codS _ _ rc) (codC _ _ re)).1 pυ _ _ (r _ _ rc)
        · simpa using hρ₁
        · simpa using hρ₂
        · simpa using hρ₁'
      simp only [Tm.mapDen, ScottContinuousF.mk_lam_apply,
        Dinf.seq_of_ne_bot ((codC _ _ (domC.ne_mem hW)).ne_bot hW (main _ _ (domC.ne_mem hW))).2]
      intro e e' re
      simpa using main e e' re
    · obtain ⟨pτ, nυ⟩ := Tm.varPolarity_pi_le.mp hn
      intro x y r
      have main : ∀ e e', e ~ e' ∈ₚ AS → Dinf.appNe x e ~ ⟦ Δ ∣ υ ∣ i.succ ⟧⁻ (ρ₂ ∷ e') g
          (⟦ Δ ∣ τ ∣ i ⟧⁺ ρ₂ g e' ⨾ Dinf.appNe y (⟦ Δ ∣ τ ∣ i ⟧⁺ ρ₂ g e')) ∈ₚ FS e := by
        intro e e' re
        have rc := iτ.1 pτ e e' re
        rw [Dinf.seq_of_ne_bot (domC.ne_bot hW rc).2]
        refine (ihυ ?_ ?_
          ?_ (ag.cons e) (codS _ _ re) (codC _ _ rc)).2 nυ _ _ (r _ _ rc)
        · simpa using hρ₁
        · simpa using hρ₂
        · simpa using hρ₁'
      simp only [Tm.comapDen, ScottContinuousF.mk_lam_apply,
        Dinf.seq_of_ne_bot ((codS _ _ (domS.ne_mem hW)).ne_bot hW (main _ _ (domS.ne_mem hW))).2]
      intro e e' re
      simpa using main e e' re
  | sigma τ υ ihτ ihυ =>
    obtain ⟨AS, FS, domS, codS, rfl⟩ := Decode.strict_sigma_inv hS
    obtain ⟨AC, FC, domC, codC, rfl⟩ := Decode.strict_sigma_inv hC
    have iτ := ihτ hρ₁ hρ₂ hρ₁' ag domS domC
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain ⟨pτ, pυ⟩ := Tm.varPolarity_sigma_le.mp hp
      intro x y r
      have rc := iτ.1 pτ _ _ r.1
      have r₂ := (ihυ
        (by simpa using hρ₁) (by simpa using hρ₂) (by simpa using hρ₁') (ag.cons _)
        (codS _ _ r.1) (codC _ _ rc)).1 pυ _ _ r.2
      simp only [Tm.mapDen, ScottContinuousF.mk_lam_apply, Dinf.seq_of_ne_bot (domC.ne_bot hW rc).2,
        Dinf.seq_of_ne_bot ((codC _ _ rc).ne_bot hW r₂).2]
      constructor
      · simpa using rc
      · simpa using r₂
    · obtain ⟨nτ, nυ⟩ := Tm.varPolarity_sigma_le.mp hn
      intro x y r
      have rc := iτ.2 nτ _ _ r.1
      have r₂ := (ihυ (by simpa using hρ₁)
        (by simpa using hρ₂) (by simpa using hρ₁') (ag.cons _) (codS _ _ rc)
        (codC _ _ r.1)).2 nυ _ _ r.2
      simp only [Tm.comapDen, ScottContinuousF.mk_lam_apply, Dinf.seq_of_ne_bot (domS.ne_bot hW rc).2,
        Dinf.seq_of_ne_bot ((codS _ _ rc).ne_bot hW r₂).2]
      constructor
      · simpa using rc
      · simpa using r₂
  | lam => exact (Decode.strict_lam hS).elim
  | pair => exact (Decode.strict_pair hS).elim
  | var x =>
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain rfl := Decode.absent_eq _ (Tm.varAbsent_of_var (.inl hp)) ag hS hC
      intro _ _ r
      simpa using r
    · obtain rfl := Decode.absent_eq _ (Tm.varAbsent_of_var (.inr hn)) ag hS hC
      intro _ _ r
      simpa using r
  | top | star | «refl» | u =>
    obtain rfl := Decode.absent_eq _ (by simp [Tm.VarAbsent]) ag hS hC
    refine ⟨fun _ _ _ r => ?_, fun _ _ _ r => ?_⟩ <;> simpa using r
  | fst | snd | id | j | topElim | mu | ctor | elim =>
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain rfl := Decode.absent_eq _ (Tm.varAbsent_of_rigid rfl (.inl hp)) ag hS hC
      intro _ _ r
      simpa using r
    · obtain rfl := Decode.absent_eq _ (Tm.varAbsent_of_rigid rfl (.inr hn)) ag hS hC
      intro _ _ r
      simpa using r

public theorem Tm.decode_graph_set (A : Tm s' 2) {S : World} {X Y : I →ₚ PER D∞} (hS : S.Good)
    (gX : GoodFam X) (gY : GoodFam Y) (ha : S a = none) (hb : S b = none) (hab : a ≠ b)
    (hleaf : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ X d → x ~ y ⨾ g d' y ⨾ Dinf.pair y (g d' y) ∈ₚ Y d)
    (pos : A.VarPositive 1)
    (h₁ : ⊨[S.set a l I X] ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.strictFam a ∷ i₁)
      ∼ ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.strictFam a ∷ i₂) ∈[l] R)
    (h₂ : ⊨[S.set b l I Y] ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.strictFam b ∷ i₁)
      ∼ ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.strictFam b ∷ i₂) ∈[l] C)
    (r : x ~ y ∈ₚ R) : x ~ ⟦ Δ ∣ A ∣ 1 ⟧⁺ (∅ ∷ Dinf.strictFam a ∷ i₂) g y ∈ₚ C := by
  refine (Tm.decode_graph (l := l) A (World.Good.set (World.Good.set hS gX a l) gY b l) ?_ ?_ hleaf rfl rfl rfl
    (by simp) (Decode.set_left hb hab h₁) (Decode.set_right ha hab h₂)).1 pos _ _ r
  all_goals simp [World.set_apply, hab]

mutual

@[simp, expose]
public noncomputable def Tm.normDen (Δ : ActionEnv s) (L : D∞ →ₛ D∞ →ₛ D∞) :
    Tm s m → Fin m → ValEnv m →ₛ D∞ →ₛ D∞
  | .app # x a, i => if x = i
    then ƛₛ ρ y ↦ L (⟦ Δ ∣ a ⟧ᵈ ρ) y
    else ƛₛ _ y ↦ y
  | Π̶ τ υ, i => ƛₛ ρ f ↦
    Tm.normDen Δ L υ i.succ (ρ ∷ Tm.extDen Δ L τ i ρ Dinf.ne)
        (Dinf.appNe f (Tm.extDen Δ L τ i ρ Dinf.ne)) ⨾
      Dinf.lam (ƛₛ e ↦
        Tm.normDen Δ L υ i.succ (ρ ∷ Tm.extDen Δ L τ i ρ e) (Dinf.appNe f (Tm.extDen Δ L τ i ρ e)))
  | Σ̶ τ υ, i => ƛₛ ρ p ↦
    Tm.normDen Δ L τ i ρ (Dinf.fstNe p) ⨾
      Tm.normDen Δ L υ i.succ (ρ ∷ Tm.normDen Δ L τ i ρ (Dinf.fstNe p)) (Dinf.sndNe p) ⨾
      Dinf.pair (Tm.normDen Δ L τ i ρ (Dinf.fstNe p))
        (Tm.normDen Δ L υ i.succ (ρ ∷ Tm.normDen Δ L τ i ρ (Dinf.fstNe p)) (Dinf.sndNe p))
  | _, _ => ƛₛ _ y ↦ y

@[simp, expose]
public noncomputable def Tm.extDen (Δ : ActionEnv s) (L : D∞ →ₛ D∞ →ₛ D∞) :
    Tm s m → Fin m → ValEnv m →ₛ D∞ →ₛ D∞
  | Π̶ τ υ, i => ƛₛ ρ f ↦ Dinf.lam (ƛₛ e ↦
    Tm.extDen Δ L υ i.succ (ρ ∷ Tm.normDen Δ L τ i ρ e) (Dinf.appNe f (Tm.normDen Δ L τ i ρ e)))
  | Σ̶ τ υ, i => ƛₛ ρ p ↦
    Dinf.pair (Tm.extDen Δ L τ i ρ (Dinf.fstNe p))
      (Tm.extDen Δ L υ i.succ (ρ ∷ Tm.extDen Δ L τ i ρ (Dinf.fstNe p)) (Dinf.sndNe p))
  | _, _ => ƛₛ _ y ↦ y

end

public theorem Tm.normDen_app_absent {f a : Tm s m} (h : (f a).VarAbsent i) (ρ : ValEnv m)
    (y : D∞) : Tm.normDen Δ L (f a) i ρ y = y ∧ Tm.extDen Δ L (f a) i ρ y = y := by
  cases f with
  | var x =>
    by_cases hx : x = i
    · subst hx
      simp [Tm.VarAbsent] at h
      split_ifs at h
    · simp [hx]
  | _ => simp

public theorem Tm.normDen_bot (hL : ∀ d, L d ⊥ = ⊥) (A : Tm s m) (i : Fin m) (ρ : ValEnv m) :
    Tm.normDen Δ L A i ρ ⊥ = ⊥ := by
  induction A with
  | app f a =>
    cases f with
    | var x => by_cases hx : x = i <;> simp [hx, hL]
    | _ => simp
  | pi τ υ _ ihυ => simp [ihυ]
  | sigma τ υ ihτ _ => simp [ihτ]
  | _ => simp

public theorem Tm.normDen_mapDen (hL : ∀ d a b, L d (Dinf.pair a b) = Dinf.pair a b)
    (hL₀ : ∀ d, L d ⊥ = ⊥) (A : Tm s m) : ∀ (i : Fin m) (ρ ρ' : ValEnv m) (g : D∞ →ₛ D∞ →ₛ D∞)
      (y : D∞), Tm.normDen Δ L A i ρ' (⟦ Δ ∣ A ∣ i ⟧⁺ ρ g y) = ⟦ Δ ∣ A ∣ i ⟧⁺ ρ g y ∧
      ⟦ Δ ∣ A ∣ i ⟧⁻ ρ g (Tm.extDen Δ L A i ρ' y) = ⟦ Δ ∣ A ∣ i ⟧⁻ ρ g y := by
  induction A with
  | app f a _ _ =>
    intro i ρ ρ' g y
    cases f with
    | var x =>
      by_cases hx : x = i
      · subst hx
        simp only [Tm.mapDen, Tm.normDen, Tm.extDen, Tm.comapDen, ↓reduceIte,
          ScottContinuousF.mk_lam_apply, and_true]
        simp only [Dinf.seq_eq_ite]
        split_ifs <;> simp [hL, hL₀]
      · simp [hx]
    | _ => simp
  | pi τ υ ihτ ihυ =>
    intro i ρ ρ' g y
    constructor
    · simp only [Tm.mapDen, Tm.normDen, ScottContinuousF.mk_lam_apply, Dinf.appNe_seq,
        Dinf.appNe_lam, fun e => (ihτ i ρ ρ' g e).2]
      by_cases hB : ⟦ Δ ∣ υ ∣ i.succ ⟧⁺ (ρ ∷ ⟦ Δ ∣ τ ∣ i ⟧⁻ ρ g Dinf.ne) g
          (⟦ Δ ∣ τ ∣ i ⟧⁻ ρ g Dinf.ne ⨾ Dinf.appNe y (⟦ Δ ∣ τ ∣ i ⟧⁻ ρ g Dinf.ne)) = ⊥
      · simp [hB, Tm.normDen_bot hL₀]
      · simp only [Dinf.seq_of_ne_bot hB, fun ρ₀ ρ₀' z => (ihυ i.succ ρ₀ ρ₀' g z).1]
    · simp only [Tm.comapDen, Tm.extDen, ScottContinuousF.mk_lam_apply, Dinf.appNe_lam,
        fun e => (ihτ i ρ ρ' g e).1]
      congr 1
      · by_cases hm₀ : ⟦ Δ ∣ τ ∣ i ⟧⁺ ρ g Dinf.ne = ⊥
        · simp [hm₀]
        · simp [Dinf.seq_of_ne_bot hm₀, (ihυ i.succ _ _ g _).2]
      · congr 1
        refine ScottContinuousF.ext fun e => ?_
        by_cases hme : ⟦ Δ ∣ τ ∣ i ⟧⁺ ρ g e = ⊥
        · simp [hme]
        · simp [Dinf.seq_of_ne_bot hme, (ihυ i.succ _ _ g _).2]
  | sigma τ υ ihτ ihυ =>
    intro i ρ ρ' g y
    constructor
    · by_cases hM : ⟦ Δ ∣ Σ̶ τ υ ∣ i ⟧⁺ ρ g y = ⊥
      · rw [hM, Tm.normDen_bot hL₀]
      · have hM' := hM
        simp only [Tm.mapDen, ScottContinuousF.mk_lam_apply] at hM' ⊢
        obtain ⟨m₁, hM'⟩ := Dinf.seq_ne_bot hM'
        obtain ⟨m₂, -⟩ := Dinf.seq_ne_bot hM'
        simp only [Dinf.seq_of_ne_bot m₁, Dinf.seq_of_ne_bot m₂, Tm.normDen,
          ScottContinuousF.mk_lam_apply, Dinf.fstNe_pair, Dinf.sndNe_pair, (ihτ i ρ ρ' g _).1,
          (ihυ i.succ _ _ g _).1]
    · simp [(ihτ i ρ ρ' g _).2, (ihυ i.succ _ _ g _).2]
  | _ =>
    intro i ρ ρ' g y
    simp

public theorem Tm.normDen_agree (A : Tm s' m) (hA : A.VarPolar i) (ag : Env.Agree i ρ ρ') :
    Tm.normDen Δ L A i ρ = Tm.normDen Δ L A i ρ' ∧ Tm.extDen Δ L A i ρ = Tm.extDen Δ L A i ρ' := by
  induction A with
  | app f b _ _ =>
    rcases Tm.app_varPolar hA with ⟨rfl, hab, -⟩ | hab
    · simp [Tm.eval_varAbsent b hab ag]
    · refine ⟨?_, ?_⟩ <;> ext y
      · rw [(Tm.normDen_app_absent hab ρ y).1, (Tm.normDen_app_absent hab ρ' y).1]
      · rw [(Tm.normDen_app_absent hab ρ y).2, (Tm.normDen_app_absent hab ρ' y).2]
  | pi τ υ ihτ ihυ =>
    obtain ⟨pτ, pυ⟩ := Tm.pi_varPolar hA
    refine ⟨?_, ?_⟩ <;> apply ScottContinuousF.ext <;> intro x <;>
      simp [(ihτ pτ ag).1, (ihτ pτ ag).2, (ihυ pυ (ag.cons _)).1, (ihυ pυ (ag.cons _)).2]
  | sigma τ υ ihτ ihυ =>
    obtain ⟨pτ, pυ⟩ := Tm.sigma_varPolar hA
    refine ⟨?_, ?_⟩ <;> apply ScottContinuousF.ext <;> intro x <;>
      simp [(ihτ pτ ag).1, (ihτ pτ ag).2, (ihυ pυ (ag.cons _)).1, (ihυ pυ (ag.cons _)).2]
  | _ => exact ⟨rfl, rfl⟩

theorem Tm.decode_norm_self (A : Tm s' m) (hW : V.Good) (hX : V a = some ⟨l, I, X⟩)
    (hleaf : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ X d → x ~ L d' y ∈ₚ X d)
    (hρ₁ : ρ₁.get i = Dinf.strictFam a) (hρ₂ : ρ₂.get i = Dinf.strictFam a)
    (hS : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ ρ₂ ∈[k] S) :
    (A.VarPositive i → ∀ x y, x ~ y ∈ₚ S → x ~ Tm.normDen Δ L A i ρ₂ y ∈ₚ S) ∧
    (A.VarNegative i → ∀ x y, x ~ y ∈ₚ S → x ~ Tm.extDen Δ L A i ρ₂ y ∈ₚ S) := by
  induction A generalizing S with
  | app f b _ _ =>
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · rcases Tm.app_varPolar (.inl hp) with ⟨rfl, -, -⟩ | habs
      · obtain ⟨_, _, _, hX', hidx, rfl⟩ := Decode.strict_family hρ₁ hρ₂ hS
        cases hX.symm.trans hX'
        intro x y r
        simpa using hleaf _ _ x y hidx r
      · intro _ y r
        rw [(Tm.normDen_app_absent habs ρ₂ y).1]
        exact r
    · rcases Tm.app_varPolar (.inr hn) with ⟨rfl, -, hneg⟩ | habs
      · exact absurd hn hneg
      · intro _ y r
        rw [(Tm.normDen_app_absent habs ρ₂ y).2]
        exact r
  | pi τ υ ihτ ihυ =>
    obtain ⟨AS, FS, domS, codS, rfl⟩ := Decode.strict_pi_inv hS
    have iτ := ihτ hρ₁ hρ₂ domS
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain ⟨nτ, pυ⟩ := Tm.varPolarity_pi_le.mp hp
      intro x y r
      have main : ∀ e e', e ~ e' ∈ₚ AS → Dinf.appNe x e ~ Tm.normDen Δ L υ i.succ
          (ρ₂ ∷ Tm.extDen Δ L τ i ρ₂ e') (Dinf.appNe y (Tm.extDen Δ L τ i ρ₂ e')) ∈ₚ FS e := by
        intro e e' re
        have rc := iτ.2 nτ e e' re
        refine (ihυ ?_
          ?_ (codS _ _ rc)).1 pυ _ _ (r _ _ rc)
        · simpa using hρ₁
        · simpa using hρ₂
      simp only [Tm.normDen, ScottContinuousF.mk_lam_apply,
        Dinf.seq_of_ne_bot ((codS _ _ (domS.ne_mem hW)).ne_bot hW (main _ _ (domS.ne_mem hW))).2]
      intro e e' re
      simpa using main e e' re
    · obtain ⟨pτ, nυ⟩ := Tm.varPolarity_pi_le.mp hn
      intro x y r e e' re
      have rc := iτ.1 pτ e e' re
      simpa using (ihυ (by simpa using hρ₁)
        (by simpa using hρ₂) (codS _ _ rc)).2 nυ _ _ (r _ _ rc)
  | sigma τ υ ihτ ihυ =>
    obtain ⟨AS, FS, domS, codS, rfl⟩ := Decode.strict_sigma_inv hS
    have iτ := ihτ hρ₁ hρ₂ domS
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain ⟨pτ, pυ⟩ := Tm.varPolarity_sigma_le.mp hp
      intro x y r
      have rc := iτ.1 pτ _ _ r.1
      have r₂ := (ihυ (by simpa using hρ₁) (by simpa using hρ₂)
        (codS _ _ rc)).1 pυ _ _ r.2
      simp only [Tm.normDen, ScottContinuousF.mk_lam_apply, Dinf.seq_of_ne_bot (domS.ne_bot hW rc).2,
        Dinf.seq_of_ne_bot ((codS _ _ rc).ne_bot hW r₂).2]
      constructor
      · simpa using rc
      · simpa using r₂
    · obtain ⟨nτ, nυ⟩ := Tm.varPolarity_sigma_le.mp hn
      intro x y r
      have rc := iτ.2 nτ _ _ r.1
      have r₂ := (ihυ (by simpa using hρ₁) (by simpa using hρ₂)
        (codS _ _ rc)).2 nυ _ _ r.2
      constructor
      · simpa using rc
      · simpa using r₂
  | lam => exact (Decode.strict_lam hS).elim
  | pair => exact (Decode.strict_pair hS).elim
  | _ => exact ⟨fun _ _ _ r => by simpa using r, fun _ _ _ r => by simpa using r⟩

theorem Tm.decode_norm (A : Tm s' m) (hW : V.Good) (hX : V a = some ⟨l, I, X⟩)
    (hT : V b = some ⟨l, I, T⟩)
    (hleaf : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ X d → L d x ~ L d' y ∈ₚ T d)
    (hX' : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ X d → x ~ L d' y ∈ₚ X d)
    (hT' : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ T d → x ~ L d' y ∈ₚ T d)
    (hρ₁ : ρ₁.get i = Dinf.strictFam a) (hρ₂ : ρ₂.get i = Dinf.strictFam a)
    (hσ₁ : σ₁.get i = Dinf.strictFam b) (hσ₂ : σ₂.get i = Dinf.strictFam b)
    (ag₁ : Env.Agree i ρ₁ σ₁) (ag₂ : Env.Agree i ρ₂ σ₂)
    (hS : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ ρ₂ ∈[k] S)
    (hC : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ σ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ σ₂ ∈[k] C) :
    (A.VarPositive i → ∀ x y, x ~ y ∈ₚ S →
      Tm.normDen Δ L A i ρ₁ x ~ Tm.normDen Δ L A i ρ₂ y ∈ₚ C) ∧
    (A.VarNegative i → ∀ x y, x ~ y ∈ₚ C →
      Tm.extDen Δ L A i ρ₁ x ~ Tm.extDen Δ L A i ρ₂ y ∈ₚ S) := by
  induction A generalizing S C with
  | app f b _ _ =>
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · rcases Tm.app_varPolar (.inl hp) with ⟨rfl, habs, -⟩ | habs
      · obtain ⟨_, _, _, hX', hidx, rfl⟩ := Decode.strict_family hρ₁ hρ₂ hS
        obtain ⟨_, _, _, hT'', rfl⟩ := Decode.strict_family_left hσ₁ hC
        cases hX.symm.trans hX'
        cases hT.symm.trans hT''
        rw [← Tm.eval_varAbsent b habs ag₁]
        intro x y r
        simpa using hleaf _ _ x y hidx r
      · obtain rfl := Decode.absent_eq _ habs ag₁ hS hC
        intro x y r
        rw [(Tm.normDen_app_absent habs ρ₁ x).1, (Tm.normDen_app_absent habs ρ₂ y).1]
        exact r
    · rcases Tm.app_varPolar (.inr hn) with ⟨rfl, -, hneg⟩ | habs
      · exact absurd hn hneg
      · obtain rfl := Decode.absent_eq _ habs ag₁ hS hC
        intro x y r
        rw [(Tm.normDen_app_absent habs ρ₁ x).2, (Tm.normDen_app_absent habs ρ₂ y).2]
        exact r
  | pi τ υ ihτ ihυ =>
    obtain ⟨AS, FS, domS, codS, rfl⟩ := Decode.strict_pi_inv hS
    obtain ⟨AC, FC, domC, codC, rfl⟩ := Decode.strict_pi_inv hC
    have iτ := ihτ hρ₁ hρ₂ hσ₁ hσ₂ ag₁ ag₂ domS domC
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain ⟨nτ, pυ⟩ := Tm.varPolarity_pi_le.mp hp
      intro x y r
      have core : ∀ k k', k ~ k' ∈ₚ AC →
          Tm.normDen Δ L υ i.succ (ρ₁ ∷ Tm.extDen Δ L τ i ρ₁ k) (Dinf.appNe x (Tm.extDen Δ L τ i ρ₁ k))
          ~ Tm.normDen Δ L υ i.succ (ρ₂ ∷ Tm.extDen Δ L τ i ρ₂ k')
            (Dinf.appNe y (Tm.extDen Δ L τ i ρ₂ k')) ∈ₚ FC k := by
        intro k k' rk
        have ke : k' ~ Tm.extDen Δ L τ i ρ₁ k ∈ₚ AC :=
          (Tm.normDen_agree τ (.inr nτ) ag₁).2 ▸
            (Tm.decode_norm_self τ hW hT hT' hσ₂ hσ₁ domC.symm).2 nτ _ _ (AC.symm rk)
        have ke' : k ~ Tm.extDen Δ L τ i ρ₂ k' ∈ₚ AC :=
          (Tm.normDen_agree τ (.inr nτ) ag₂).2 ▸
            (Tm.decode_norm_self τ hW hT hT' hσ₁ hσ₂ domC).2 nτ _ _ rk
        have rc := iτ.2 nτ k k' rk
        rw [FC.congr (AC.trans rk ke)]
        refine (ihυ ?_ ?_
          ?_ ?_ (ag₁.cons _) (ag₂.cons _)
          (codS _ _ rc) (codC _ _ (AC.trans (AC.symm ke) (AC.trans (AC.symm rk) ke')))).1
          pυ _ _ (r _ _ rc)
        · simpa using hρ₁
        · simpa using hρ₂
        · simpa using hσ₁
        · simpa using hσ₂
      simp only [Tm.normDen, ScottContinuousF.mk_lam_apply, Dinf.seq_of_ne_bot, ne_eq,
        not_false_eq_true, (codC _ _ (domC.ne_mem hW)).ne_bot hW (core _ _ (domC.ne_mem hW))]
      intro k k' rk
      simpa using core k k' rk
    · obtain ⟨pτ, nυ⟩ := Tm.varPolarity_pi_le.mp hn
      intro x y r a₁ a₂ ra
      have an : a₂ ~ Tm.normDen Δ L τ i ρ₁ a₁ ∈ₚ AS :=
        (Tm.decode_norm_self τ hW hX hX' hρ₂ hρ₁ domS.symm).1 pτ _ _ (AS.symm ra)
      have an' : a₁ ~ Tm.normDen Δ L τ i ρ₂ a₂ ∈ₚ AS :=
        (Tm.decode_norm_self τ hW hX hX' hρ₁ hρ₂ domS).1 pτ _ _ ra
      have rn := iτ.1 pτ a₁ a₂ ra
      rw [FS.congr (AS.trans ra an)]
      simpa using (ihυ (by simpa using hρ₁) (by simpa using hρ₂)
        (by simpa using hσ₁) (by simpa using hσ₂) (ag₁.cons _) (ag₂.cons _)
        (codS _ _ (AS.trans (AS.symm an) (AS.trans (AS.symm ra) an'))) (codC _ _ rn)).2
        nυ _ _ (r _ _ rn)
  | sigma τ υ ihτ ihυ =>
    obtain ⟨AS, FS, domS, codS, rfl⟩ := Decode.strict_sigma_inv hS
    obtain ⟨AC, FC, domC, codC, rfl⟩ := Decode.strict_sigma_inv hC
    have iτ := ihτ hρ₁ hρ₂ hσ₁ hσ₂ ag₁ ag₂ domS domC
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain ⟨pτ, pυ⟩ := Tm.varPolarity_sigma_le.mp hp
      intro x y r
      have an : Dinf.fstNe y ~ Tm.normDen Δ L τ i ρ₁ (Dinf.fstNe x) ∈ₚ AS :=
        (Tm.decode_norm_self τ hW hX hX' hρ₂ hρ₁ domS.symm).1 pτ _ _ (AS.symm r.1)
      have an' : Dinf.fstNe x ~ Tm.normDen Δ L τ i ρ₂ (Dinf.fstNe y) ∈ₚ AS :=
        (Tm.decode_norm_self τ hW hX hX' hρ₁ hρ₂ domS).1 pτ _ _ r.1
      have rn := iτ.1 pτ _ _ r.1
      have key := (ihυ (by simpa using hρ₁) (by simpa using hρ₂)
        (by simpa using hσ₁) (by simpa using hσ₂) (ag₁.cons _) (ag₂.cons _)
        (codS _ _ (AS.trans (AS.symm an) (AS.trans (AS.symm r.1) an'))) (codC _ _ rn)).1 pυ _ _
        (FS.congr (AS.trans r.1 an) ▸ r.2)
      simp only [Tm.normDen, ScottContinuousF.mk_lam_apply, Dinf.seq_of_ne_bot, ne_eq,
        not_false_eq_true, domC.ne_bot hW rn, (codC _ _ rn).ne_bot hW key]
      constructor
      · simpa using rn
      · simpa using key
    · obtain ⟨nτ, nυ⟩ := Tm.varPolarity_sigma_le.mp hn
      intro x y r
      have ke : Dinf.fstNe y ~ Tm.extDen Δ L τ i ρ₁ (Dinf.fstNe x) ∈ₚ AC :=
        (Tm.normDen_agree τ (.inr nτ) ag₁).2 ▸
          (Tm.decode_norm_self τ hW hT hT' hσ₂ hσ₁ domC.symm).2 nτ _ _ (AC.symm r.1)
      have ke' : Dinf.fstNe x ~ Tm.extDen Δ L τ i ρ₂ (Dinf.fstNe y) ∈ₚ AC :=
        (Tm.normDen_agree τ (.inr nτ) ag₂).2 ▸
          (Tm.decode_norm_self τ hW hT hT' hσ₁ hσ₂ domC).2 nτ _ _ r.1
      have rc := iτ.2 nτ _ _ r.1
      constructor
      · simpa using rc
      · simpa using (ihυ (by simpa using hρ₁) (by simpa using hρ₂)
          (by simpa using hσ₁) (by simpa using hσ₂) (ag₁.cons _) (ag₂.cons _)
          (codS _ _ rc) (codC _ _ (AC.trans (AC.symm ke) (AC.trans (AC.symm r.1) ke')))).2 nυ _ _
          (FC.congr (AC.trans r.1 ke) ▸ r.2)
  | lam => exact (Decode.strict_lam hS).elim
  | pair => exact (Decode.strict_pair hS).elim
  | var x =>
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain rfl := Decode.absent_eq _ (Tm.varAbsent_of_var (.inl hp)) ag₁ hS hC
      intro _ _ r
      simpa using r
    · obtain rfl := Decode.absent_eq _ (Tm.varAbsent_of_var (.inr hn)) ag₁ hS hC
      intro _ _ r
      simpa using r
  | top | star | «refl» | u =>
    obtain rfl := Decode.absent_eq _ (by simp [Tm.VarAbsent]) ag₁ hS hC
    refine ⟨fun _ _ _ r => ?_, fun _ _ _ r => ?_⟩ <;> simpa using r
  | fst | snd | id | j | topElim | mu | ctor | elim =>
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain rfl := Decode.absent_eq _ (Tm.varAbsent_of_rigid rfl (.inl hp)) ag₁ hS hC
      intro _ _ r
      simpa using r
    · obtain rfl := Decode.absent_eq _ (Tm.varAbsent_of_rigid rfl (.inr hn)) ag₁ hS hC
      intro _ _ r
      simpa using r

public theorem Tm.decode_norm_set (A : Tm s' 2) {S : World} {X Y : I →ₚ PER D∞} (hS : S.Good)
    (gX : GoodFam X) (gY : GoodFam Y) (ha : S a = none) (hb : S b = none) (hab : a ≠ b)
    (hleaf : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ X d → L d x ~ L d' y ∈ₚ Y d)
    (hX : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ X d → x ~ L d' y ∈ₚ X d)
    (hY : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ Y d → x ~ L d' y ∈ₚ Y d)
    (pos : A.VarPositive 1)
    (h₁ : ⊨[S.set a l I X] ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.strictFam a ∷ i₁)
      ∼ ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.strictFam a ∷ i₂) ∈[l] R)
    (h₂ : ⊨[S.set b l I Y] ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.strictFam b ∷ i₁)
      ∼ ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.strictFam b ∷ i₂) ∈[l] C)
    (r : x ~ y ∈ₚ R) :
    Tm.normDen Δ L A 1 (∅ ∷ Dinf.strictFam a ∷ i₁) x ~
      Tm.normDen Δ L A 1 (∅ ∷ Dinf.strictFam a ∷ i₂) y ∈ₚ C := by
  refine (Tm.decode_norm (l := l) A (World.Good.set (World.Good.set hS gX a l) gY b l) ?_ ?_ hleaf hX hY
    rfl rfl rfl rfl (by simp) (by simp) (Decode.set_left hb hab h₁)
    (Decode.set_right ha hab h₂)).1 pos _ _ r
  all_goals simp [World.set_apply, hab]

theorem Tm.decode_absent_extend (A : Tm s' m) (habs : A.VarAbsent i)
    (hbdd : BddAbove ({W₁, W₂} : Set World)) (hag₁₂ : ∀ ℓ < k, World.Agree ℓ W₁ W₂)
    (hM : W₁ ⊓ W₂ = M) (hle : M ≤ W) (hag : ∀ ℓ < k, World.Agree ℓ M W) (hkK : k ≤ K)
    (e₁ : Env.Agree i ρ₁ ρ₁') (e₂ : Env.Agree i ρ₂ ρ₂')
    (f₁ : Env.Agree i ρ₁ σ₁) (f₂ : Env.Agree i ρ₂ σ₂)
    (h₁ : ⊨[W₁] ⟦ Δ ∣ A ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ ρ₂ ∈[k] R)
    (h₂ : ⊨[W₂] ⟦ Δ ∣ A ⟧ᵈ ρ₁' ∼ ⟦ Δ ∣ A ⟧ᵈ ρ₂' ∈[k] R') :
    ⊨[W] ⟦ Δ ∣ A ⟧ᵈ σ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ σ₂ ∈[K] R := by
  rw [← Tm.eval_varAbsent A habs e₁, ← Tm.eval_varAbsent A habs e₂] at h₂
  rw [← Tm.eval_varAbsent A habs f₁, ← Tm.eval_varAbsent A habs f₂]
  subst hM
  exact (Decode.extend hle hag (Decode.meet hbdd hag₁₂ h₁ h₂)).cumul hkK

theorem Tm.decode_transfer (A : Tm s' m) (hA : A.VarPolar i) (hW : W.Good) (hle : M ≤ W)
    (hag : ∀ ℓ < k, World.Agree ℓ M W) (hkK : k ≤ K) (hI : ∀ d d', d ~ d' ∈ₚ I → d ≠ ⊥)
    (hF : ∀ d d', d ~ d' ∈ₚ I → ⊨[W] Dinf.appNe F₁ d ∼ Dinf.appNe F₂ d' ∈[K] T d)
    (hbdd : BddAbove ({W₁, W₂} : Set World)) (hag₁₂ : ∀ ℓ < k, World.Agree ℓ W₁ W₂)
    (hM : W₁ ⊓ W₂ = M) (hX₁ : W₁ a₁ = some ⟨l, I, T⟩) (hX₂ : W₂ a₂ = some ⟨l, I, T⟩)
    (e₁ : Env.Differ i ρ₁ ρ₁' (Dinf.strictFam a₁) (Dinf.strictFam a₂))
    (e₂ : Env.Differ i ρ₂ ρ₂' (Dinf.strictFam a₁) (Dinf.strictFam a₂))
    (f₁ : Env.Differ i ρ₁ σ₁ (Dinf.strictFam a₁) F₁)
    (f₂ : Env.Differ i ρ₂ σ₂ (Dinf.strictFam a₁) F₂)
    (h₁ : ⊨[W₁] ⟦ Δ ∣ A ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ ρ₂ ∈[k] R)
    (h₂ : ⊨[W₂] ⟦ Δ ∣ A ⟧ᵈ ρ₁' ∼ ⟦ Δ ∣ A ⟧ᵈ ρ₂' ∈[k] R') :
    ⊨[W] ⟦ Δ ∣ A ⟧ᵈ σ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ σ₂ ∈[K] R := by
  induction A generalizing W₁ W₂ a₁ a₂ R R' with
  | app f b _ _ =>
    rcases Tm.app_varPolar hA with ⟨rfl, habs, -⟩ | habs
    · obtain ⟨_, _, _, hentry, hidx, rfl⟩ := Decode.strict_family e₁.left e₂.left h₁
      cases hX₁.symm.trans hentry
      simp only [Tm.eval, ScottContinuousF.mk_lam_apply, f₁.right, f₂.right]
      rw [← Tm.eval_varAbsent b habs f₁.agree, ← Tm.eval_varAbsent b habs f₂.agree]
      exact DecodeAt.seq_both ⟨hI _ _ hidx, hI _ _ (PER.symm _ hidx)⟩ (hF _ _ hidx)
    · exact Tm.decode_absent_extend _ habs hbdd hag₁₂ hM hle hag hkK
        e₁.agree e₂.agree f₁.agree f₂.agree h₁ h₂
  | pi τ υ ihτ ihυ =>
    obtain ⟨pτ, pυ⟩ := Tm.pi_varPolar hA
    obtain ⟨A₁, G₁, dom₁, cod₁, rfl⟩ := Decode.strict_pi_inv h₁
    obtain ⟨A₂, G₂, dom₂, cod₂, rfl⟩ := Decode.strict_pi_inv h₂
    have hbdd' : BddAbove ({W₂, W₁} : Set World) := by rwa [Set.pair_comm]
    have d := ihτ pτ hbdd hag₁₂ hM hX₁ hX₂ e₁ e₂ f₁ f₂ dom₁ dom₂
    have d' := ihτ pτ hbdd' (fun ℓ lt => (hag₁₂ ℓ lt).symm) ((inf_comm W₂ W₁).trans hM)
      hX₂ hX₁ e₁.symm e₂.symm (e₁.trans f₁) (e₂.trans f₂) dom₂ dom₁
    obtain rfl := Decode.left_eq d d'
    exact Decode.strict_pi hW d fun a a' r =>
      ihυ pυ hbdd hag₁₂ hM hX₁ hX₂ (e₁.cons a) (e₂.cons a') (f₁.cons a) (f₂.cons a')
        (cod₁ a a' r) (cod₂ a a' r)
  | sigma τ υ ihτ ihυ =>
    obtain ⟨pτ, pυ⟩ := Tm.sigma_varPolar hA
    obtain ⟨A₁, G₁, dom₁, cod₁, rfl⟩ := Decode.strict_sigma_inv h₁
    obtain ⟨A₂, G₂, dom₂, cod₂, rfl⟩ := Decode.strict_sigma_inv h₂
    have hbdd' : BddAbove ({W₂, W₁} : Set World) := by rwa [Set.pair_comm]
    have d := ihτ pτ hbdd hag₁₂ hM hX₁ hX₂ e₁ e₂ f₁ f₂ dom₁ dom₂
    have d' := ihτ pτ hbdd' (fun ℓ lt => (hag₁₂ ℓ lt).symm) ((inf_comm W₂ W₁).trans hM)
      hX₂ hX₁ e₁.symm e₂.symm (e₁.trans f₁) (e₂.trans f₂) dom₂ dom₁
    obtain rfl := Decode.left_eq d d'
    exact Decode.strict_sigma hW d fun a a' r =>
      ihυ pυ hbdd hag₁₂ hM hX₁ hX₂ (e₁.cons a) (e₂.cons a') (f₁.cons a) (f₂.cons a')
        (cod₁ a a' r) (cod₂ a a' r)
  | lam => exact (Decode.strict_lam h₁).elim
  | pair => exact (Decode.strict_pair h₁).elim
  | var x =>
    exact Tm.decode_absent_extend _ (Tm.varAbsent_of_var hA) hbdd hag₁₂ hM hle hag hkK
      e₁.agree e₂.agree f₁.agree f₂.agree h₁ h₂
  | top | star | «refl» | u =>
    exact Tm.decode_absent_extend _ (by simp [Tm.VarAbsent]) hbdd hag₁₂ hM hle hag hkK
      e₁.agree e₂.agree f₁.agree f₂.agree h₁ h₂
  | fst | snd | id | j | topElim | mu | ctor | elim =>
    exact Tm.decode_absent_extend _ (Tm.varAbsent_of_rigid rfl hA) hbdd hag₁₂ hM hle hag hkK
      e₁.agree e₂.agree f₁.agree f₂.agree h₁ h₂

public theorem Tm.decode_transfer_set (A : Tm s' 2) {S : World} (hA : A.VarPolar 1) (hW : W.Good)
    (ha : S a = none) (hb : S b = none) (hab : a ≠ b) (hle : S ≤ W)
    (hag : ∀ ℓ < l, World.Agree ℓ S W) (hlK : l ≤ K) (hI : ∀ d d', d ~ d' ∈ₚ I → d ≠ ⊥)
    (hF : ∀ d d', d ~ d' ∈ₚ I → ⊨[W] Dinf.appNe F₁ d ∼ Dinf.appNe F₂ d' ∈[K] T d)
    (h₁ : ⊨[S.set a l I T] ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.strictFam a ∷ i₁)
      ∼ ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.strictFam a ∷ i₂) ∈[l] R)
    (h₂ : ⊨[S.set b l I T] ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.strictFam b ∷ i₁)
      ∼ ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.strictFam b ∷ i₂) ∈[l] R') :
    ⊨[W] ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ F₁ ∷ i₁) ∼ ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ F₂ ∷ i₂) ∈[K] R := by
  refine Tm.decode_transfer (l := l) A hA hW hle hag hlK hI hF (World.bddAbove_set ha hb hab I I T T)
    ?_ (World.inf_set ha hb hab I I T T) ?_ ?_ ⟨rfl, rfl, by simp⟩ ⟨rfl, rfl, by simp⟩
    ⟨rfl, rfl, by simp⟩ ⟨rfl, rfl, by simp⟩ h₁ h₂
  · exact fun _ hℓ => (World.upTo_set ha hℓ I T).trans (World.upTo_set hb hℓ I T).symm
  all_goals simp [World.set_apply]



@[expose]
public noncomputable def Sig.recFam {I : PER D∞} (Fx : I →ₚ PER D∞) (W : World) (o : ι)
    (P r : ι → D∞ → D∞ → D∞)
    (hP : ∀ a b i i' v v', i ~ i' ∈ₚ I → v ~ v' ∈ₚ Fx i →
      ∃ k R, ⊨[W] P a i v ∼ P b i' v' ∈[k] R) :
    I →ₚ PER D∞ where
  toFun i :=
    { rel v v' := (v ~ v' ∈ₚ Fx i) ∧ ∀ a b i₀ i₁, i ~ i₀ ∈ₚ I → i ~ i₁ ∈ₚ I →
        r a i₀ v ~ r b i₁ v' ∈ₚ Decode.per W (P a i₀ v) (P b i₁ v')
      sym := by
        constructor
        intro v v' hv
        refine ⟨(Fx i).symm hv.1, fun a b i₀ i₁ h₀ h₁ => ?_⟩
        obtain ⟨_, _, d⟩ := hP b a i₁ i₀ _ _ (I.trans (I.symm h₁) h₀) (Fx.congr h₁ ▸ hv.1)
        rw [Decode.per_eq d.symm]
        exact PER.symm _ (Decode.per_eq d ▸ hv.2 b a i₁ i₀ h₁ h₀)
      tra := by
        constructor
        intro v v' v'' hv hv'
        refine ⟨(Fx i).trans hv.1 hv'.1, fun a b i₀ i₁ h₀ h₁ => ?_⟩
        obtain ⟨_, _, D₁⟩ := hP a o i₀ i _ _ (I.symm h₀) (Fx.congr h₀ ▸ hv.1)
        obtain ⟨_, _, D₂⟩ := hP o b i i₁ _ _ h₁ hv'.1
        obtain ⟨_, _, D₃⟩ := hP a b i₀ i₁ _ _ (I.trans (I.symm h₀) h₁)
          (Fx.congr h₀ ▸ (Fx i).trans hv.1 hv'.1)
        rw [Decode.per_eq D₃, ← Decode.left_eq D₁ D₃]
        refine PER.trans _ (b := r o i v') ?_ ?_
        · exact Decode.per_eq D₁ ▸ hv.2 a o i₀ i h₀ (I.refl_left h₀)
        · rw [Decode.mid_eq D₁ D₂, ← Decode.per_eq D₂]
          exact hv'.2 o b i i₁ (I.refl_left h₀) h₁ }
  respCarrier _ _ _ := rfl
  respRelation _ _ hd := by
    show _ = _
    ext v v'
    constructor
    · rintro ⟨x, y⟩
      refine ⟨?_, fun a b i₀ i₁ h₀ h₁ => y a b i₀ i₁ (I.trans hd h₀) (I.trans hd h₁)⟩
      simpa [Fx.congr hd] using x
    · rintro ⟨x, y⟩
      refine ⟨?_, fun a b i₀ i₁ h₀ h₁ => y a b i₀ i₁ (I.trans (I.symm hd) h₀) (I.trans (I.symm hd) h₁)⟩
      simpa [Fx.congr hd] using x

public theorem Sig.recFam_good {I : PER D∞} {Fx : I →ₚ PER D∞} {o : ι} {P r : ι → D∞ → D∞ → D∞}
    {hP : ∀ a b i i' v v', i ~ i' ∈ₚ I → v ~ v' ∈ₚ Fx i → ∃ k R, ⊨[W] P a i v ∼ P b i' v' ∈[k] R}
    (hW : W.Good) (hF : GoodFam Fx) (hr : ∀ a i, r a i Dinf.ne = Dinf.ne) :
    GoodFam (Sig.recFam Fx W o P r hP) := by
  intro i hi
  refine ⟨?_, fun x y h => (hF i hi).2 x y (show _ ∧ _ from h).1⟩
  change (Dinf.ne ~ Dinf.ne ∈ₚ Fx i) ∧ _
  refine ⟨(hF i hi).1, fun a b i₀ i₁ h₀ h₁ => ?_⟩
  obtain ⟨_, _, d⟩ := hP a b i₀ i₁ _ _ (I.trans (I.symm h₀) h₁) (Fx.congr h₀ ▸ (hF i hi).1)
  rw [hr, hr, Decode.per_eq d]
  exact d.ne_mem hW

public structure Sig.ElimData (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (Γ : Ctx k n) (P : Tm k (n + 2))
    (ℓ : Nat) (e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (W : World)
    (ρ : Bool → ValEnv n) : Prop where
  wf : ⊢ Δ
  sound : Δ.Sound (Fin.castLE hk c) (le_of_lt (Fin.castLE hk c).isLt)
  adm : Δ.Admissible k W
  models : ∀ a b, Δ ⊨[W] ρ a ≡ ρ b ∶ Γ
  motive : Δ ∣ Γ ∷ (Δ.prefix hk)[c].indexTy ∷ μ c # 0 ⊨[W] P ≡ P ∶ 𝓤 ℓ
  methods : ∀ a b j, Δ ∣ Γ ∷ (Δ.prefix hk)[c].indexTy ∷
    ((Δ.prefix hk)[c].body j [/ ⇡ ((Δ.prefix hk)[c].total P) , # 0 ]) ⊨[W]
    e a j ≡ e b j ∶ (Δ.prefix hk)[c].methodTy j P

namespace Sig.ElimData

variable {Δ : Sig s} {hk : k ≤ s} {c : Fin k} {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)}

public theorem index (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) :
    ⊨[W] Sig.indexVal Δ (Fin.castLE hk c) ∼ Sig.indexVal Δ (Fin.castLE hk c)
      ∈[Δ[Fin.castLE hk c].level] Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) :=
  h.sound.index h.wf h.adm c.isLt

theorem idx_ne_bot (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ)
    (r : i ~ i' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) : i ≠ ⊥ ∧ i' ≠ ⊥ :=
  h.index.ne_bot h.adm.good r

theorem ne_idx (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) :
    Dinf.ne ~ Dinf.ne ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) :=
  h.index.ne_mem h.adm.good

theorem index_dec (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) (a b : Bool) :
    ⊨[W] ⟦ Δ ∣ (Δ.prefix hk)[c].indexTy ⟧ᵈ (ρ a) ∼ ⟦ Δ ∣ (Δ.prefix hk)[c].indexTy ⟧ᵈ (ρ b)
      ∈[Δ[Fin.castLE hk c].level] Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) := by
  simpa [Sig.eval_indexTy] using h.index

theorem mu_dec (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) (a b : Bool)
    (r : i ~ i' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) :
    ⊨[W] ⟦ Δ ∣ μ c # 0 ⟧ᵈ (ρ a ∷ i) ∼ ⟦ Δ ∣ μ c # 0 ⟧ᵈ (ρ b ∷ i') ∈[Δ[Fin.castLE hk c].level]
      Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) i := by
  simp only [Tm.eval, ScottContinuousF.mk_lam_apply, Env.get_cons_zero]
  exact DecodeAt.seq_both (h.idx_ne_bot r)
    (Decode.mu (h.adm.fixed (Fin.castLE hk c) c.isLt) le_rfl r)

public theorem motive_dec (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) (a b : Bool)
    (r : i ~ i' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (x : v ~ v' ∈ₚ Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) i) :
    ∃ R, ⊨[W] ⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ i ∷ v) ∼ ⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ i' ∷ v') ∈[ℓ] R := by
  exact (h.motive.types (((h.models a b).cons (h.index_dec a b) r).cons (h.mu_dec a b r) x)).1

public theorem total (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) (a b : Bool)
    (r : d ~ d' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) :
    ∃ F : Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) d →ₚ PER D∞,
      (⊨[W] Dinf.appNe (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ a)) d ∼
        Dinf.appNe (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ b)) d' ∈[max Δ[Fin.castLE hk c].level ℓ]
          SigmaRel Dinf.fstNe Dinf.sndNe _ F) ∧
      ∀ x y p q, x ~ y ∈ₚ Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) d →
        (Dinf.pair x p ~ Dinf.pair y q ∈ₚ SigmaRel Dinf.fstNe Dinf.sndNe _ F ↔
          p ~ q ∈ₚ Decode.per W (⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ d ∷ x)) (⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ d' ∷ y))) := by
  have hW := h.adm.good
  obtain ⟨F, dS, hF⟩ := Decode.sigma_eval hW
    ((h.mu_dec a b r).cumul (le_max_left _ ℓ))
    fun x y rx => have ⟨R, e⟩ := h.motive_dec a b r rx; ⟨R, e.cumul (le_max_right _ ℓ)⟩
  have hne : ∀ g : Bool, ⟦ Δ ∣ Σ̶ (μ c # 0) P ⟧ᵈ (ρ g ∷ Dinf.ne) ≠ ⊥ := fun g => by
    obtain ⟨_, dn, -⟩ := Decode.sigma_eval hW
      ((h.mu_dec g g h.ne_idx).cumul (le_max_left _ ℓ))
      fun x y rx => have ⟨R, e⟩ := h.motive_dec g g h.ne_idx rx; ⟨R, e.cumul (le_max_right _ ℓ)⟩
    exact dn.left_ne_bot.1
  refine ⟨F, ?_, fun x y p q rx => ?_⟩
  · simp only [Decl.total, Sig.decl_code, Tm.eval, ScottContinuousF.mk_lam_apply] at hne dS ⊢
    rw [Dinf.seq_of_ne_bot (hne a), Dinf.seq_of_ne_bot (hne b), Dinf.appNe_lam, Dinf.appNe_lam]
    exact dS
  obtain ⟨R, d⟩ := h.motive_dec a b r rx
  rw [Decode.per_eq d, ← hF x y _ _ rx d]
  constructor
  · rintro ⟨-, hb⟩
    simpa using hb
  · intro hb
    constructor
    · simpa using rx
    · simpa using hb

theorem decodes (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) :
    Decodes W (Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
      (Dinf.appNe (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ false)))
      (Dinf.appNe (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ false))) := by
  intro _ _ r
  obtain ⟨_, d, -⟩ := h.total false false r
  exact ⟨_, _, d⟩

public noncomputable def tot (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) :
    Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) →ₚ PER D∞ :=
  h.decodes.fam

public theorem tot_dec (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) (a b : Bool)
    (r : d ~ d' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) :
    ⊨[W] Dinf.appNe (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ a)) d ∼
      Dinf.appNe (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ b)) d' ∈[max Δ[Fin.castLE hk c].level ℓ]
        h.tot d := by
  have rd := PER.refl_left _ r
  obtain ⟨R, e, -⟩ := h.total a b r
  obtain ⟨R₀, e₀, -⟩ := h.total false a rd
  obtain ⟨R₁, e₁, -⟩ := h.total false false rd
  rw [tot, Decodes.fib_eq h.decodes rd e₁, Decode.left_eq e₁ e₀, Decode.mid_eq e₀ e]
  exact e

public theorem tot_fib (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) (a b : Bool)
    (r : d ~ d' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (hx : x ~ y ∈ₚ Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) d) :
    Dinf.pair x p ~ Dinf.pair y q ∈ₚ h.tot d ↔
      p ~ q ∈ₚ Decode.per W (⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ d ∷ x)) (⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ d' ∷ y)) := by
  obtain ⟨R, e, hR⟩ := h.total a b r
  rw [Decode.left_eq (h.tot_dec a b r) e]
  exact hR x y p q hx

theorem tot_good (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) : GoodFam h.tot := fun _ hd =>
  (h.tot_dec false false hd).good h.adm.good

public theorem tot_leaf (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ)
    (rd : d ~ d₁ ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (hy : x ~ y ∈ₚ h.tot d) (r : D∞ →ₛ D∞ →ₛ D∞) (d' : D∞) : Dinf.graphLeafNe r d' y = y := by
  obtain ⟨F, dd, -⟩ := h.total false false (PER.refl_left _ rd)
  have hy' := hy
  rw [tot, Decodes.fib_eq h.decodes (PER.refl_left _ rd) dd] at hy'
  have hf := (Sig.fix_good Δ _ _ d (PER.refl_left _ rd)).2 _ _ (PER.symm _ hy'.1)
  rcases Dinf.tagOf_of_fstNe (t := (Dinf.fstNe y).tagOf.getD .ne)
    (by cases ht : (Dinf.fstNe y).tagOf <;> simp_all [← Dinf.eq_bot_iff_tagOf]) with hp | rfl
  · exact Dinf.graphLeafNe_of_pair hp r d'
  · exact Dinf.graphLeafNe_ne r d'

@[expose]
public noncomputable def pred (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) :
    Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) →ₚ PER D∞ :=
  Sig.recFam (Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) W false
    (fun a i v => ⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ i ∷ v)) (fun a i v => Sig.recVal Δ hk c P (e a) (ρ a) i v)
    fun a b _ _ _ _ r x => have ⟨R, d⟩ := h.motive_dec a b r x; ⟨ℓ, R, d⟩

public theorem pred_good (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) : GoodFam h.pred :=
  Sig.recFam_good h.adm.good (Sig.fix_good _ _ _) fun _ _ => Sig.recVal_ne ..

theorem body_stand_in (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) (j : Fin (Δ (Fin.castLE hk c)).arity)
    (Z : Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) →ₚ PER D∞) (gZ : GoodFam Z)
    (fresh : W.Fresh (Fin.castLE hk c) a') (ha : (Fin.castLE hk c).val ≤ a')
    (rd : d ~ d' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) :
    ∃ R, ⊨[(Δ.stage (Fin.castLE hk c) W).set a' Δ[Fin.castLE hk c].level _ Z]
      Sig.bodyVal Δ (Fin.castLE hk c) j (Dinf.strictFam a') d ∼
      Sig.bodyVal Δ (Fin.castLE hk c) j (Dinf.strictFam a') d' ∈[Δ[Fin.castLE hk c].level] R :=
  h.sound.body_set h.wf h.adm c.isLt j Z gZ fresh ha rd

public theorem arg_dec (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) (j : Fin (Δ (Fin.castLE hk c)).arity)
    (a b : Bool) (r : i ~ i' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) :
    ⊨[W] Sig.bodyVal Δ (Fin.castLE hk c) j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ a)) i ∼
      Sig.bodyVal Δ (Fin.castLE hk c) j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ b)) i'
        ∈[max Δ[Fin.castLE hk c].level ℓ] Decode.per W
          (Sig.bodyVal Δ (Fin.castLE hk c) j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ a)) i)
          (Sig.bodyVal Δ (Fin.castLE hk c) j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ b)) i') := by
  have := (Fin.castLE hk c).isLt
  obtain ⟨N, hN⟩ := h.adm.finite
  have f₁ : W.Fresh (Fin.castLE hk c) (max N s) := .inr ⟨le_max_right _ _, hN _ (le_max_left _ _)⟩
  have f₂ : W.Fresh (Fin.castLE hk c) (max N s + 1) := .inr ⟨by omega, hN _ (by omega)⟩
  obtain ⟨R₁, d₁⟩ := h.body_stand_in j h.tot h.tot_good f₁ (by simp; omega) r
  obtain ⟨R₂, d₂⟩ := h.body_stand_in j h.tot h.tot_good f₂ (by simp; omega) r
  have d : ⊨[W] Δ.bodyVal (Fin.castLE hk c) j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ a)) i ∼
      Δ.bodyVal (Fin.castLE hk c) j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ b)) i'
        ∈[max Δ[Fin.castLE hk c].level ℓ] _ :=
    Tm.decode_transfer_set _ (.inl (Sig.body_varPositive h.wf _ j)) h.adm.good
      (Δ.stage_none f₁) (Δ.stage_none f₂) (by omega) (Δ.stage_le _ W) (Δ.stage_agree h.adm.levels _)
      (le_max_left _ ℓ) (fun _ _ rd => (h.idx_ne_bot rd).1) (fun _ _ rd => h.tot_dec a b rd) d₁ d₂
  rw [Decode.per_eq d]
  exact d

theorem arg_models (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) (j : Fin (Δ.prefix hk)[c].arity) (a b : Bool)
    (r : i ~ i' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (x : v ~ v' ∈ₚ Decode.per W
      (Sig.bodyVal Δ (Fin.castLE hk c) j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ a)) i)
      (Sig.bodyVal Δ (Fin.castLE hk c) j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ b)) i')) :
    Δ ⊨[W] ρ a ∷ i ∷ v ≡ ρ b ∷ i' ∷ v' ∶ Γ ∷ (Δ.prefix hk)[c].indexTy ∷
      ((Δ.prefix hk)[c].body j [/ ⇡ ((Δ.prefix hk)[c].total P) , # 0 ]) := by
  refine ((h.models a b).cons (h.index_dec a b) r).cons (k := max Δ[Fin.castLE hk c].level ℓ) ?_ x
  rw [Sig.eval_argTotal, Sig.eval_argTotal]
  exact h.arg_dec j a b r

public theorem models_ne (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) (a b : Bool) :
    Δ ⊨[W] ρ a ∷ Dinf.ne ∷ Dinf.ne ≡ ρ b ∷ Dinf.ne ∷ Dinf.ne
      ∶ Γ ∷ (Δ.prefix hk)[c].indexTy ∷ μ c # 0 :=
  ((h.models a b).cons (h.index_dec a b) h.ne_idx).cons (h.mu_dec a b h.ne_idx)
    ((Sig.fix_good Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) _ h.ne_idx).1)

public theorem methods_def (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) (a : Bool) :
    Sig.methodsVal Δ hk c P (e a) (ρ a) ≠ ⊥ := by
  obtain ⟨_, dP⟩ := h.motive_dec a a h.ne_idx
    ((Sig.fix_good Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) _ h.ne_idx).1)
  rw [Sig.methodsVal, Dinf.methodsTest, ScottContinuousF.mk_lam_apply,
    Dinf.seq_of_ne_bot (Decode.left_ne_bot dP).1,
    Dinf.seqFin_of_ne_bot fun j => ((h.methods a a j).ne_bot h.adm.good (h.arg_models j a a h.ne_idx
      ((h.arg_dec j a a h.ne_idx).ne_mem h.adm.good))).1]
  simp

public theorem recFn_eq (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) (a : Bool) (d x : D∞) :
    Sig.recFn Δ hk c P (e a) (ρ a) d x = d ⨾ x ⨾ Sig.recVal Δ hk c P (e a) (ρ a) d x := by
  rw [Sig.recFn_apply, Dinf.seq_of_ne_bot (h.methods_def a)]

end Sig.ElimData

public theorem Sig.mixFam_good {I : PER D∞} {T : I →ₚ PER D∞} {L : D∞ →ₛ D∞ →ₛ D∞}
    (hT : GoodFam T) (hne : ∀ d, L d Dinf.ne = Dinf.ne) (hbot : ∀ d, L d ⊥ = ⊥) :
    GoodFam (Sig.mixFam T L) := by
  intro d hd
  refine ⟨fun d₀ d₁ _ _ => ?_, fun x y h hx => ?_⟩
  · simpa [hne] using (hT d hd).1
  · simpa [hx, hbot] using (hT d hd).2 _ _ (h d d hd hd)

namespace Sig.ElimData

variable {Δ : Sig s} {hk : k ≤ s} {c : Fin k} {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)}

public theorem closed (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) :
    Sig.Closed Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) h.pred := by
  have hΔ := h.wf
  have ih := h.sound
  have hW := h.adm
  have hc : (Fin.castLE hk c).val < k := c.isLt
  have hcs := (Fin.castLE hk c).isLt
  set c₀ := Fin.castLE hk c
  set S := Δ.stage c₀ W
  set lv := Δ[c₀].level
  set I := Sig.idx Δ c₀ S
  set G := h.pred
  set T := h.tot
  set L := Dinf.graphLeafNe (Sig.recFn Δ hk c P (e false) (ρ false))
  set M := Sig.mixFam T L
  have hS : S.Good := hW.good.stage Δ c₀
  have gG : GoodFam G := h.pred_good
  have gT : GoodFam T := h.tot_good
  have gM : GoodFam M := Sig.mixFam_good gT (fun d => Dinf.graphLeafNe_ne _ d)
    (fun d => Dinf.graphLeafNe_bot _ d)
  have fixG : ∀ d x y, x ~ y ∈ₚ G d → x ~ y ∈ₚ Sig.fix Δ c₀ S d :=
    fun _ _ _ g => (show _ ∧ _ from g).1
  have recDef : ∀ g d x y, d ~ d ∈ₚ I → x ~ y ∈ₚ G d →
      Sig.recVal Δ hk c P (e g) (ρ g) d x ≠ ⊥ := fun g d x y rd xy =>
    Decode.per_ne_bot hW.good ((show _ ∧ _ from xy).2 g g d d rd rd)
  have recEq : ∀ g d x y, d ~ d ∈ₚ I → x ~ y ∈ₚ G d →
      Sig.recFn Δ hk c P (e g) (ρ g) d x = Sig.recVal Δ hk c P (e g) (ρ g) d x := fun g d x y rd xy => by
    rw [h.recFn_eq, Dinf.seq_of_ne_bot (h.idx_ne_bot rd).1,
      Dinf.seq_of_ne_bot ((gG d rd).2 _ _ xy)]
  intro i x y hr
  change (x ~ y ∈ₚ Sig.fix Δ c₀ S i) ∧ _
  refine ⟨Sig.fix_closed hΔ ih hW hc i x y
    (Sig.read_mono hΔ ih hW hc gG (Sig.fix_good _ _ _) fixG i x y hr), fun a b i₀ i₁ hi₀ hi₁ => ?_⟩
  obtain ⟨i', j, u, u', r, rfl, rfl, m⟩ := hr
  have i₀₁ : i₀ ~ i₁ ∈ₚ I := I.trans (I.symm hi₀) hi₁
  have pos := Sig.body_varPositive hΔ c₀ j
  obtain ⟨N, hN⟩ := hW.finite
  have fG : W.Fresh c₀ c₀ := .inl rfl
  have fM : W.Fresh c₀ (max N s) := .inr ⟨le_max_right _ _, hN _ (le_max_left _ _)⟩
  have fT : W.Fresh c₀ (max N s + 1) := .inr ⟨by omega, hN _ (by omega)⟩
  have fT' : W.Fresh c₀ (max N s + 2) := .inr ⟨by omega, hN _ (by omega)⟩
  obtain ⟨RG, dG⟩ := h.body_stand_in j G gG fG le_rfl i₀₁
  obtain ⟨_, dG₀⟩ := h.body_stand_in j G gG fG le_rfl (I.refl_left i₀₁)
  obtain ⟨_, d₁⟩ := h.body_stand_in j G gG fG le_rfl r
  obtain ⟨_, d₂⟩ := h.body_stand_in j G gG fG le_rfl hi₁
  obtain ⟨RM, dM⟩ := h.body_stand_in j M gM fM (by omega) i₀₁
  obtain ⟨_, dM₀⟩ := h.body_stand_in j M gM fM (by omega) (I.refl_left i₀₁)
  obtain ⟨RT, dT⟩ := h.body_stand_in j T gT fT (by omega) i₀₁
  obtain ⟨_, dT'⟩ := h.body_stand_in j T gT fT' (by omega) i₀₁
  obtain rfl := Decode.left_eq dG dG₀
  obtain rfl := Decode.left_eq dM dM₀
  have mG : u ~ u' ∈ₚ RG := by
    rw [Decode.per_left d₁ d₂, Decode.per_right d₂ dG, Decode.per_eq dG] at m
    exact m
  have leaf : ∀ g : Bool, ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ G d →
      x ~ y ⨾ Sig.recFn Δ hk c P (e g) (ρ g) d' y ⨾ Dinf.pair y (Sig.recFn Δ hk c P (e g) (ρ g) d' y)
        ∈ₚ M d := by
    intro g d d' x y rd xy d₀ d₁ h₀ h₁
    have xF := fixG _ _ _ xy
    rcases Sig.fix_cases xF with ⟨rfl, rfl⟩ | ⟨kk, v, v', rfl, rfl⟩
    · obtain ⟨F, dd, hF⟩ := h.total false false (I.refl_left rd)
      obtain ⟨_, dP⟩ := h.motive_dec false false (I.refl_left rd) ((Sig.fix_good _ _ _ d
        (I.refl_left rd)).1)
      have hp := (hF _ _ _ _ ((Sig.fix_good _ _ _ d (I.refl_left rd)).1)).2
        (by rw [Decode.per_eq dP]; exact dP.ne_mem hW.good)
      rw [h.recFn_eq, Sig.recVal_ne, Dinf.seq_of_ne_bot (h.idx_ne_bot rd).2]
      simp only [L, Dinf.ne_seq, Dinf.graphLeafNe_ne, Dinf.graphLeafNe_pair,
        show T d = SigmaRel Dinf.fstNe Dinf.sndNe _ F from Decodes.fib_eq h.decodes (I.refl_left rd) dd]
      constructor
      · simpa using (show _ ∧ _ from hp).1
      · simpa using (show _ ∧ _ from hp).2
    · have yG : Dinf.inj c₀ kk v' ~ Dinf.inj c₀ kk v' ∈ₚ G d' := G.congr rd ▸ PER.refl_right _ xy
      rw [recEq g d' _ _ (I.refl_right rd) yG,
        Dinf.seq_of_ne_bot (by simp), Dinf.seq_of_ne_bot (recDef g d' _ _ (I.refl_right rd) yG)]
      simp only [L, Dinf.graphLeafNe_pair, Dinf.graphLeafNe_inj]
      rw [recEq false d₀ _ _ (I.refl_right h₀) (G.congr h₀ ▸ PER.refl_left _ xy), T.congr h₀]
      exact (h.tot_fib false g (I.trans (I.symm h₀) rd) ((Sig.fix Δ c₀ S).congr h₀ ▸ xF)).2
        ((show _ ∧ _ from xy).2 false g d₀ d' h₀ rd)
  have hne₁ : c₀.val ≠ max N s := by omega
  have graph₁ := Tm.decode_graph_set _ hS gG gM (Δ.stage_none fG) (Δ.stage_none fM) hne₁ (leaf b)
    pos dG dM mG
  have graph₀ := Tm.decode_graph_set _ hS gG gM (Δ.stage_none fG) (Δ.stage_none fM) hne₁ (leaf a)
    pos dG₀ dM₀ (RG.refl_left mG)
  have norm := Tm.decode_norm_set _ hS gM gT (Δ.stage_none fM) (Δ.stage_none fT) (by omega)
    (fun d d' x y rd xy => xy d d' (I.refl_left rd) rd)
    (fun d d' x y rd xy d₀ d₁ h₀ h₁ => by rw [Dinf.graphLeafNe_idem]; exact xy d₀ d' h₀ rd)
    (fun d d' x y rd xy => by rw [h.tot_leaf rd xy]; exact xy)
    pos dM dT (RM.trans (RM.symm graph₀) graph₁)
  rw [(Tm.normDen_mapDen (fun _ _ _ => Dinf.graphLeafNe_pair _ _ _ _)
      (fun _ => Dinf.graphLeafNe_bot _ _) _ _ _ _ _ _).1,
    (Tm.normDen_mapDen (fun _ _ _ => Dinf.graphLeafNe_pair _ _ _ _)
      (fun _ => Dinf.graphLeafNe_bot _ _) _ _ _ _ _ _).1] at norm
  have dTot : ⊨[W] Δ.bodyVal c₀ j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ a)) i₀ ∼
      Δ.bodyVal c₀ j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ b)) i₁ ∈[max lv ℓ] RT :=
    Tm.decode_transfer_set _ (.inl pos) hW.good (Δ.stage_none fT) (Δ.stage_none fT')
      (by omega) (Δ.stage_le c₀ W) (Δ.stage_agree hW.levels c₀) (le_max_left lv ℓ)
      (fun _ _ rd => (h.idx_ne_bot rd).1) (fun _ _ rd => h.tot_dec a b rd) dT dT'
  obtain ⟨_, _, dm, xm⟩ := h.methods a b j _ _ (h.arg_models j a b i₀₁ (Decode.per_eq dTot ▸ norm))
  rw [Sig.eval_methodTy Δ hk c j P (ρ a), Sig.eval_methodTy Δ hk c j P (ρ b)] at dm
  have hgDef : ∀ g : Bool, ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ G d →
      Sig.recFn Δ hk c P (e g) (ρ g) d x ≠ ⊥ := fun g d d' x y rd xy => by
    rw [recEq g d x y (I.refl_left rd) xy]
    exact recDef g d x y (I.refl_left rd) xy
  have hset : (S.set c₀ lv I G) c₀ = some ⟨lv, I, G⟩ := by simp [World.set_apply]
  have hSG : (S.set c₀ lv I G).Good := hS.set gG _ _
  have cm₁ := Tm.comap_map _ hset hSG (hgDef a) rfl rfl dG (.inl pos) _ _ mG
  have cm₂ := Tm.comap_map _ hset hSG (hgDef b) rfl rfl dG.symm (.inl pos) _ _ (RG.symm mG)
  have fixIn : ∀ {z z'}, z ~ z' ∈ₚ RG → Dinf.inj c₀ j z ~ Dinf.inj c₀ j z' ∈ₚ Sig.fix Δ c₀ S i₀ := by
    intro z z' hz
    obtain ⟨RB, dB, mB⟩ := Sig.read_fix hΔ ih hW hc gG fixG j i₀₁ i₀₁ i₀₁
      (by rw [Decode.per_eq dG]; exact hz)
    exact Sig.fix_intro hΔ ih hW hc j i₀₁ dB mB
  have t₁ := fixIn cm₁
  have t₃ := fixIn mG
  have ea : ⟦ Δ ∣ (Δ (Fin.castLE hk c)).body j ∣ 1 ⟧⁻ (∅ ∷ Dinf.strictFam c ∷ i₀)
      (Dinf.callNe Dinf.star) = ⟦ Δ ∣ (Δ c₀).body j ∣ 1 ⟧⁻ (∅ ∷ Dinf.strictFam c₀ ∷ i₀)
        (Sig.recFn Δ hk c P (e a) (ρ a)) :=
    (Tm.mapDen_indep _ 1).1 pos _ _ _ _
  have eb : ⟦ Δ ∣ (Δ (Fin.castLE hk c)).body j ∣ 1 ⟧⁻ (∅ ∷ Dinf.strictFam c ∷ i₁)
      (Dinf.callNe Dinf.star) = ⟦ Δ ∣ (Δ c₀).body j ∣ 1 ⟧⁻ (∅ ∷ Dinf.strictFam c₀ ∷ i₁)
        (Sig.recFn Δ hk c P (e b) (ρ b)) :=
    (Tm.mapDen_indep _ 1).1 pos _ _ _ _
  rw [ea, eb, Dinf.seq_of_ne_bot (dG.ne_bot hSG cm₁).1, Dinf.seq_of_ne_bot (dG.ne_bot hSG cm₂).1]
    at dm
  obtain ⟨_, dP₀⟩ := h.motive_dec a b i₀₁ (PER.trans _ t₁ (PER.trans _ (PER.symm _ t₃) (PER.symm _ (fixIn cm₂))))
  obtain ⟨_, dP₁⟩ := h.motive_dec a b i₀₁ t₁
  obtain ⟨_, dP₃⟩ := h.motive_dec a b i₀₁ t₃
  beta_reduce
  rw [Sig.recVal_fix Δ hk c (e a) (ρ a) j i₀ u, Sig.recVal_fix Δ hk c (e b) (ρ b) j i₁ u',
    ← Decode.per_right dP₁ dP₃, ← Decode.per_left dP₀ dP₁,
    Decode.per_eq dP₀, Decode.left_eq dP₀ dm]
  exact xm

public theorem induction (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ)
    (r : i ~ i' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (x : v ~ v' ∈ₚ Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) i) (a b : Bool) :
    Sig.recVal Δ hk c P (e a) (ρ a) i v ~ Sig.recVal Δ hk c P (e b) (ρ b) i' v' ∈ₚ
      Decode.per W (⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ i ∷ v)) (⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ i' ∷ v')) :=
  (show _ ∧ _ from Sig.fix_le _ _ _ h.pred_good h.closed i x).2 a b i i' (PER.refl_left _ r) r

end Sig.ElimData

public theorem Sig.ElimData.ofPair {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e₁ e₂ : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (hΔ : ⊢ Δ)
    (ih : Δ.Sound (Fin.castLE hk c) (le_of_lt (Fin.castLE hk c).isLt))
    (hW : Δ.Admissible k W) (hρ : Δ ⊨[W] ρ₁ ≡ ρ₂ ∶ Γ)
    (vP : Δ ∣ Γ ∷ (Δ.prefix hk)[c].indexTy ∷ μ c # 0 ⊨[W] P ≡ P ∶ 𝓤 ℓ)
    (ve : ∀ j, Δ ∣ Γ ∷ (Δ.prefix hk)[c].indexTy ∷
      ((Δ.prefix hk)[c].body j [/ ⇡ ((Δ.prefix hk)[c].total P) , # 0 ]) ⊨[W]
      e₁ j ≡ e₂ j ∶ (Δ.prefix hk)[c].methodTy j P) :
    Δ.ElimData hk c Γ P ℓ (fun a => cond a e₂ e₁) W (fun a => cond a ρ₂ ρ₁) where
  wf := hΔ
  sound := ih
  adm := hW
  models a b := by
    cases a <;> cases b
    · exact hρ.refl_left
    · exact hρ
    · exact hρ.symm
    · exact hρ.symm.refl_left
  motive := vP
  methods a b j := by
    cases a <;> cases b
    · exact (ve j).trans (ve j).symm
    · exact ve j
    · exact (ve j).symm
    · exact (ve j).symm.trans (ve j)

@[expose]
public def Sig.etaMethods (Δ : Sig s) (hk : k ≤ s) (c : Fin k) :
    Fin (Δ.prefix hk)[c].arity → Tm k (n + 2) :=
  fun κ => Tm.ctor c κ ((Δ.prefix hk)[c].down κ # 1 # 0)

public theorem Sig.eval_etaMethods (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (κ : Fin (Δ.prefix hk)[c].arity) (ρ : ValEnv n) (d v : D∞) :
    ⟦ Δ ∣ Sig.etaMethods Δ hk c κ ⟧ᵈ (ρ ∷ d ∷ v) =
      ⟦ Δ ∣ (Δ (Fin.castLE hk c)).body κ ∣ 1 ⟧⁻ (∅ ∷ Dinf.strictFam c ∷ d) (Dinf.callNe Dinf.star) v ⨾
        Dinf.inj c κ (⟦ Δ ∣ (Δ (Fin.castLE hk c)).body κ ∣ 1 ⟧⁻ (∅ ∷ Dinf.strictFam c ∷ d)
          (Dinf.callNe Dinf.star) v) := by
  simp [Sig.etaMethods, Sig.eval_down]

public theorem Sig.etaMethods_def {Δ : Sig s} {hk : k ≤ s} {c : Fin k} (hΔ : ⊢ Δ)
    (ih : Δ.Sound (Fin.castLE hk c) (le_of_lt (Fin.castLE hk c).isLt))
    (hW : Δ.Admissible k W) (ρ : ValEnv n) :
    Sig.methodsVal Δ hk c (μ c # 1) (Sig.etaMethods Δ hk c) ρ ≠ ⊥ := by
  have hc : (Fin.castLE hk c).val < k := c.isLt
  have gF := Sig.fix_good Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)
  have hne : ∀ κ, ⟦ Δ ∣ Sig.etaMethods Δ hk c κ ⟧ᵈ (ρ ∷ Dinf.ne ∷ Dinf.ne) ≠ ⊥ := fun κ => by
    obtain ⟨R, dB⟩ := ih.body_set hΔ hW hc κ _ gF (.inl rfl) le_rfl (ih.ne_idx hΔ hW hc)
    have hV := World.Good.set (World.Good.stage hW.good Δ (Fin.castLE hk c)) gF
      (Fin.castLE hk c) Δ[Fin.castLE hk c].level
    have hD := (Tm.mapDen_defined (g := ƛₛ _ x ↦ x)
      (l := Δ[Fin.castLE hk c].level) (i := 1) _
      (by simp [World.set_apply]) hV
      (fun d d' x y rd xy => ((gF d (PER.refl_left _ rd)).2 x y xy)) rfl rfl dB).2
    rw [← (Tm.mapDen_indep _ 1).1 (Sig.body_varPositive hΔ _ κ) _ _ (Dinf.callNe Dinf.star)] at hD
    rw [Sig.eval_etaMethods, Dinf.seq_of_ne_bot (dB.ne_bot hV hD).1]
    simp
  rw [Sig.methodsVal, Dinf.methodsTest, ScottContinuousF.mk_lam_apply, Dinf.seqFin_of_ne_bot hne]
  simp [Dinf.seq_of_ne_bot]

@[expose]
public noncomputable def Sig.etaFam (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (hW : Δ.Admissible k W) (ρ : Bool → ValEnv n) :
    Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) →ₚ PER D∞ :=
  Sig.recFam (Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) W none
    (fun _ i _ => Dinf.mu c i)
    (fun a i v => a.elim v fun b => Sig.recVal Δ hk c (μ c # 1) (Sig.etaMethods Δ hk c) (ρ b) i v)
    fun _ _ _ _ _ _ r _ => ⟨_, _, Decode.mu (hW.fixed (Fin.castLE hk c) c.isLt) le_rfl r⟩

public theorem Sig.eta_closed {Δ : Sig s} {hk : k ≤ s} {c : Fin k} (hΔ : ⊢ Δ)
    (ih : Δ.Sound (Fin.castLE hk c) (le_of_lt (Fin.castLE hk c).isLt))
    (hW : Δ.Admissible k W) (ρ : Bool → ValEnv n) :
    Sig.Closed Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) (Δ.etaFam hk c hW ρ) := by
  have hc : (Fin.castLE hk c).val < k := c.isLt
  set S := Δ.stage (Fin.castLE hk c) W
  set I := Sig.idx Δ (Fin.castLE hk c) S
  set G := Δ.etaFam hk c hW ρ
  have hS : S.Good := hW.good.stage Δ (Fin.castLE hk c)
  have gG : GoodFam G := Sig.recFam_good hW.good (Sig.fix_good _ _ _) fun a _ => by
    cases a with
    | none => rfl
    | some b => exact Sig.recVal_ne ..
  have fixG : ∀ d x y, x ~ y ∈ₚ G d → x ~ y ∈ₚ Sig.fix Δ (Fin.castLE hk c) S d :=
    fun _ _ _ g => (show _ ∧ _ from g).1
  have hgDef : ∀ g : Bool, ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ G d →
      Sig.recFn Δ hk c (μ c # 1) (Sig.etaMethods Δ hk c) (ρ g) d x ≠ ⊥ := fun g d d' x y rd xy => by
    obtain ⟨_, _, dR, rR⟩ := (show _ ∧ _ from xy).2 (some g) (some g) d d (I.refl_left rd) (I.refl_left rd)
    rw [Sig.recFn_apply, Dinf.seq_of_ne_bot (Sig.etaMethods_def hΔ ih hW _),
      Dinf.seq_of_ne_bot ((ih.index_stage hΔ hW hc).ne_bot hS rd).1,
      Dinf.seq_of_ne_bot ((Sig.fix_good _ _ _ d (I.refl_left rd)).2 x y (fixG _ _ _ xy))]
    exact (dR.ne_bot hW.good rR).1
  intro i x y hr
  change (x ~ y ∈ₚ Sig.fix Δ (Fin.castLE hk c) S i) ∧ _
  refine ⟨Sig.fix_closed hΔ ih hW hc i x y
    (Sig.read_mono hΔ ih hW hc gG (Sig.fix_good _ _ _) fixG i x y hr), fun a b i₀ i₁ hi₀ hi₁ => ?_⟩
  obtain ⟨i', j, u, u', r, rfl, rfl, m⟩ := hr
  have i₀₁ : i₀ ~ i₁ ∈ₚ I := I.trans (I.symm hi₀) hi₁
  have pos := Sig.body_varPositive hΔ (Fin.castLE hk c) j
  obtain ⟨RG, dG⟩ := ih.body_set hΔ hW hc j G gG (.inl rfl) le_rfl i₀₁
  obtain ⟨_, d₁⟩ := ih.body_set hΔ hW hc j G gG (.inl rfl) le_rfl r
  obtain ⟨_, d₂⟩ := ih.body_set hΔ hW hc j G gG (.inl rfl) le_rfl hi₁
  have mG : u ~ u' ∈ₚ RG := by
    rw [Decode.per_left d₁ d₂, Decode.per_right d₂ dG, Decode.per_eq dG] at m
    exact m
  have hset : (S.set (Fin.castLE hk c) Δ[Fin.castLE hk c].level I G) (Fin.castLE hk c) = some ⟨Δ[Fin.castLE hk c].level, I, G⟩ := by
    simp [World.set_apply]
  have hSG : (S.set (Fin.castLE hk c) Δ[Fin.castLE hk c].level I G).Good := hS.set gG _ _
  have fixIn : ∀ {z z'}, z ~ z' ∈ₚ RG → Dinf.inj (Fin.castLE hk c) j z ~ Dinf.inj (Fin.castLE hk c) j z' ∈ₚ Sig.fix Δ (Fin.castLE hk c) S i₀ := by
    intro z z' hz
    obtain ⟨RB, dB, mB⟩ := Sig.read_fix hΔ ih hW hc gG fixG j i₀₁ i₀₁ i₀₁
      (by rw [Decode.per_eq dG]; exact hz)
    exact Sig.fix_intro hΔ ih hW hc j i₀₁ dB mB
  beta_reduce
  rw [Decode.per_eq (Decode.mu (hW.fixed (Fin.castLE hk c) c.isLt) le_rfl i₀₁ :
    ⊨[W] Dinf.mu c i₀ ∼ Dinf.mu c i₁ ∈[Δ[Fin.castLE hk c].level] Sig.fix Δ (Fin.castLE hk c) S i₀)]
  refine PER.trans _ ?_ (PER.trans _ (PER.symm _ (fixIn mG)) ?_)
  · cases a with
    | none => exact fixIn mG
    | some g =>
      have cm := Tm.comap_map _ hset hSG (hgDef g) rfl rfl dG (.inl pos) _ _ mG
      rw [← (Tm.mapDen_indep _ 1).1 pos _ _ (Dinf.callNe Dinf.star)] at cm
      simp only [Fin.val_castLE] at cm
      rw [Option.elim_some, Sig.recVal_fix Δ hk c _ (ρ g) j i₀ u, Sig.eval_etaMethods Δ hk c j,
        Dinf.seq_of_ne_bot (dG.ne_bot hSG cm).1]
      exact fixIn cm
  · cases b with
    | none => exact fixIn mG
    | some g =>
      have cm := Tm.comap_map _ hset hSG (hgDef g) rfl rfl dG.symm (.inl pos) _ _ (RG.symm mG)
      rw [← (Tm.mapDen_indep _ 1).1 pos _ _ (Dinf.callNe Dinf.star)] at cm
      simp only [Fin.val_castLE] at cm
      rw [Option.elim_some, Sig.recVal_fix Δ hk c _ (ρ g) j i₁ u', Sig.eval_etaMethods Δ hk c j,
        Dinf.seq_of_ne_bot (dG.symm.ne_bot hSG cm).1]
      exact PER.symm _ (fixIn cm)

end Normalization
