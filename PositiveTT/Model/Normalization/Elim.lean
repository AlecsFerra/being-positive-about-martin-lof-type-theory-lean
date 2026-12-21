module

public import PositiveTT.Model.Normalization.Body
import PositiveTT.Model.Normalization.Valid
import PositiveTT.Syntax.PolarityProperties
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

namespace Normalization

open Normalization

public theorem Tm.mapDen_app_absent {f a : Tm s m} (h : (f a).VarAbsent i) (ρ ρ' : ValEnv m)
    (g : D∞ →ₛ D∞ →ₛ D∞) (y : D∞) :
    ⟦ Δ ∣ f a ∣ i ⟧⁺ H ρ ρ' g y = y ∧ ⟦ Δ ∣ f a ∣ i ⟧⁻ H ρ ρ' g y = y := by
  cases f with
  | var x =>
    by_cases hx : x = i
    · subst hx
      simp [Tm.VarAbsent] at h
      split_ifs at h
    · simp [hx]
  | _ => simp

public theorem Tm.mapDen_indep (A : Tm s m) (i : Fin m) :
    (A.VarPositive i → ∀ ρ ρ' g g', ⟦ Δ ∣ A ∣ i ⟧⁻ H ρ ρ' g = ⟦ Δ ∣ A ∣ i ⟧⁻ H ρ ρ' g') ∧
    (A.VarNegative i → ∀ ρ ρ' g g', ⟦ Δ ∣ A ∣ i ⟧⁺ H ρ ρ' g = ⟦ Δ ∣ A ∣ i ⟧⁺ H ρ ρ' g') := by
  induction A with
  | app f a =>
    refine ⟨fun hp ρ ρ' g g' => ?_, fun hn ρ ρ' g g' => ?_⟩
    · rcases Tm.app_varPolar (.inl hp) with ⟨rfl, -, -⟩ | habs
      · ext y
        simp
      · ext y
        rw [(Tm.mapDen_app_absent habs ρ ρ' g y).2, (Tm.mapDen_app_absent habs ρ ρ' g' y).2]
    · rcases Tm.app_varPolar (.inr hn) with ⟨rfl, -, hneg⟩ | habs
      · exact absurd hn hneg
      · ext y
        rw [(Tm.mapDen_app_absent habs ρ ρ' g y).1, (Tm.mapDen_app_absent habs ρ ρ' g' y).1]
  | pi τ υ ihτ ihυ =>
    refine ⟨fun hp ρ ρ' g g' => ?_, fun hn ρ ρ' g g' => ?_⟩
    · obtain ⟨nτ, pυ⟩ := Tm.varPolarity_pi_le.mp hp
      ext f
      simp [fun r r' => (ihτ i).2 nτ r r' g g', fun r r' => (ihυ i.succ).1 pυ r r' g g']
    · obtain ⟨pτ, nυ⟩ := Tm.varPolarity_pi_le.mp hn
      ext f
      simp [fun r r' => (ihτ i).1 pτ r r' g g', fun r r' => (ihυ i.succ).2 nυ r r' g g']
  | sigma τ υ ihτ ihυ =>
    refine ⟨fun hp ρ ρ' g g' => ?_, fun hn ρ ρ' g g' => ?_⟩
    · obtain ⟨pτ, pυ⟩ := Tm.varPolarity_sigma_le.mp hp
      ext f
      simp [fun r r' => (ihτ i).1 pτ r r' g g', fun r r' => (ihυ i.succ).1 pυ r r' g g']
    · obtain ⟨nτ, nυ⟩ := Tm.varPolarity_sigma_le.mp hn
      ext f
      simp [fun r r' => (ihτ i).2 nτ r r' g g', fun r r' => (ihυ i.succ).2 nυ r r' g g']
  | _ => exact ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

public theorem Decode.strict_lam (h : ⊨[W] ⟦ Δ ∣ ƛ τ b ⟧ᵈ ρ ∼ x ∈[ℓ] R) : False := by
  simp at h
  exact Decode.not_lam (Decode.unseq_left (Decode.unseq_left h))

public theorem Decode.strict_pair (h : ⊨[W] ⟦ Δ ∣ ⸨ a , b ⸩[ υ ] ⟧ᵈ ρ ∼ x ∈[ℓ] R) : False := by
  simp at h
  exact Decode.not_pair (Decode.unseq_left (Decode.unseq_left (Decode.unseq_left h)))

public theorem Decode.strict_family (hρ₁ : ρ₁.get i = Dinf.strictFam a)
    (hρ₂ : ρ₂.get i = Dinf.strictFam a) (h : ⊨[V] ⟦ Δ ∣ # i x ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ # i x ⟧ᵈ ρ₂ ∈[k] S) :
    ∃ l I, ∃ X : I →ₚ PER D∞, V a = some ⟨l, I, X⟩ ∧
      ⟦ Δ ∣ x ⟧ᵈ ρ₁ ~ ⟦ Δ ∣ x ⟧ᵈ ρ₂ ∈ₚ I ∧ S = X (⟦ Δ ∣ x ⟧ᵈ ρ₁) := by
  simp [hρ₁, hρ₂, Dinf.strictFam, Dinf.appNe_lam] at h
  obtain ⟨_, _, _, _, hentry, -, index, e, rfl⟩ := DecodeAt.mu_left
    (Decode.unseq_right (Decode.unseq_left h))
  obtain ⟨-, rfl⟩ := Dinf.mu_inj.mp e
  exact ⟨_, _, _, hentry, index, rfl⟩

public theorem Decode.strict_family_left (hρ : ρ₁.get i = Dinf.strictFam a)
    (h : ⊨[V] ⟦ Δ ∣ # i x ⟧ᵈ ρ₁ ∼ t ∈[k] S) :
    ∃ l I, ∃ X : I →ₚ PER D∞, V a = some ⟨l, I, X⟩ ∧ ⟦ Δ ∣ x ⟧ᵈ ρ₁ ~ ⟦ Δ ∣ x ⟧ᵈ ρ₁ ∈ₚ I ∧
      S = X (⟦ Δ ∣ x ⟧ᵈ ρ₁) := by
  simp [hρ, Dinf.strictFam, Dinf.appNe_lam] at h
  obtain ⟨_, _, _, _, hentry, -, index, -, rfl⟩ := DecodeAt.mu_left (Decode.unseq_left h)
  exact ⟨_, _, _, hentry, PER.refl_left _ index, rfl⟩

theorem Decode.absent_eq (A : Tm s' m) (habs : A.VarAbsent i) (ag : Env.Agree i ρ σ)
    (hS : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ ρ ∼ u ∈[k] S) (hC : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ σ ∼ v ∈[k'] C) : S = C := by
  rw [Tm.eval_varAbsent _ habs ag] at hS
  exact Decode.left_eq hS hC

public theorem Tm.eval_ne_bot_transfer (A : Tm s' m) (hW : V.Good) (hA : A.VarPolar i)
    (hb : V b = some ⟨l, I, Γ⟩) (hρ : ρ₁.get i = Dinf.strictFam b) (ag : Env.Agree i ρ₁ ρ₃)
    (hF : ∀ d, d ~ d ∈ₚ I → Dinf.appNe (ρ₃.get i) d ≠ ⊥)
    (h : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ ρ₂ ∈[k] S) : ⟦ Δ ∣ A ⟧ᵈ ρ₃ ≠ ⊥ := by
  induction A generalizing S k with
  | app f c _ _ =>
    rcases Tm.app_varPolar hA with ⟨rfl, habs, -⟩ | habs
    · obtain ⟨_, _, _, hb', hidx, -⟩ := Decode.strict_family_left hρ h
      cases hb.symm.trans hb'
      have h₁ := h.left_ne_bot.1
      simp at h₁ ⊢
      rw [← Tm.eval_varAbsent c habs ag, Dinf.seq_of_ne_bot (Dinf.seq_ne_bot h₁).1]
      exact hF _ hidx
    · rw [← Tm.eval_varAbsent _ habs ag]
      exact h.left_ne_bot.1
  | pi τ υ ihτ ihυ =>
    obtain ⟨pτ, pυ⟩ := Tm.pi_varPolar hA
    obtain ⟨AS, FS, domS, codS, -⟩ := Decode.strict_pi_inv h
    have h₁ := ihτ pτ hρ ag hF domS
    have h₂ := ihυ pυ (by simpa using hρ) (ag.cons Dinf.ne) (by simpa using hF)
      (codS _ _ (domS.ne_mem hW))
    simp [Dinf.seq_of_ne_bot h₁, Dinf.seq_of_ne_bot h₂]
  | sigma τ υ ihτ ihυ =>
    obtain ⟨pτ, pυ⟩ := Tm.sigma_varPolar hA
    obtain ⟨AS, FS, domS, codS, -⟩ := Decode.strict_sigma_inv h
    have h₁ := ihτ pτ hρ ag hF domS
    have h₂ := ihυ pυ (by simpa using hρ) (ag.cons Dinf.ne) (by simpa using hF)
      (codS _ _ (domS.ne_mem hW))
    simp [Dinf.seq_of_ne_bot h₁, Dinf.seq_of_ne_bot h₂]
  | lam => exact (Decode.strict_lam h).elim
  | pair => exact (Decode.strict_pair h).elim
  | var x =>
    rw [← Tm.eval_varAbsent _ (Tm.varAbsent_of_var hA) ag]
    exact h.left_ne_bot.1
  | top | star | u =>
    rw [← Tm.eval_varAbsent _ (by simp [Tm.VarAbsent]) ag]
    exact h.left_ne_bot.1
  | fst | snd | id | «refl» | j | topElim | mu | ctor | elim =>
    rw [← Tm.eval_varAbsent _ (Tm.varAbsent_of_rigid rfl hA) ag]
    exact h.left_ne_bot.1

theorem Tm.decode_graph (A : Tm s' m) (hW : V.Good) (hX : V a = some ⟨l, I, X⟩)
    (hΓ : V b = some ⟨l, I, Γ⟩)
    (hleaf : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ X d → x ~ H d' Dinf.ne ⨾ y ⨾ g d' y ⨾ Dinf.pair y (g d' y) ∈ₚ Γ d)
    (hρ₁ : ρ₁.get i = Dinf.strictFam a) (hρ₂ : ρ₂.get i = Dinf.strictFam a)
    (hρ₁' : ρ₁'.get i = Dinf.strictFam b) (hρ₂' : ρ₂'.get i = Dinf.strictFam b)
    (ag : Env.Agree i ρ₁ ρ₁') (agσ : Env.Agree i ρ₂' σ)
    (hF : ∀ d, d ~ d ∈ₚ I → Dinf.appNe (σ.get i) d ≠ ⊥)
    (hS : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ ρ₂ ∈[k] S)
    (hC : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ ρ₁' ∼ ⟦ Δ ∣ A ⟧ᵈ ρ₂' ∈[k] C) :
    (A.VarPositive i → ∀ x y, x ~ y ∈ₚ S → x ~ ⟦ Δ ∣ A ∣ i ⟧⁺ H ρ₂ σ g y ∈ₚ C) ∧
    (A.VarNegative i → ∀ x y, x ~ y ∈ₚ C → x ~ ⟦ Δ ∣ A ∣ i ⟧⁻ H ρ₂ σ g y ∈ₚ S) := by
  induction A generalizing S C with
  | app f c' _ _ =>
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · rcases Tm.app_varPolar (.inl hp) with ⟨rfl, habs, -⟩ | habs
      · obtain ⟨_, _, _, hX', hidx, rfl⟩ := Decode.strict_family hρ₁ hρ₂ hS
        obtain ⟨_, _, _, hΓ', -, rfl⟩ := Decode.strict_family_left hρ₁' hC
        cases hX.symm.trans hX'
        cases hΓ.symm.trans hΓ'
        rw [← Tm.eval_varAbsent c' habs ag]
        intro x y r
        simpa using hleaf _ _ x y hidx r
      · obtain rfl := Decode.absent_eq _ habs ag hS hC
        intro _ y r
        rw [(Tm.mapDen_app_absent habs ρ₂ σ g y).1]
        exact r
    · rcases Tm.app_varPolar (.inr hn) with ⟨rfl, -, hneg⟩ | habs
      · exact absurd hn hneg
      · obtain rfl := Decode.absent_eq _ habs ag hS hC
        intro _ y r
        rw [(Tm.mapDen_app_absent habs ρ₂ σ g y).2]
        exact r
  | pi τ υ ihτ ihυ =>
    obtain ⟨AS, FS, domS, codS, rfl⟩ := Decode.strict_pi_inv hS
    obtain ⟨AC, FC, domC, codC, rfl⟩ := Decode.strict_pi_inv hC
    have iτ := ihτ hρ₁ hρ₂ hρ₁' hρ₂' ag agσ hF domS domC
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain ⟨nτ, pυ⟩ := Tm.varPolarity_pi_le.mp hp
      intro x y r
      have main : ∀ e e', e ~ e' ∈ₚ AC → Dinf.appNe x e ~ ⟦ Δ ∣ υ ∣ i.succ ⟧⁺ H
          (ρ₂ ∷ ⟦ Δ ∣ τ ∣ i ⟧⁻ H ρ₂ σ g e') (σ ∷ e') g (⟦ Δ ∣ τ ∣ i ⟧⁻ H ρ₂ σ g e' ⨾
            Dinf.appNe y (⟦ Δ ∣ τ ∣ i ⟧⁻ H ρ₂ σ g e')) ∈ₚ FC e := by
        intro e e' re
        have rc := iτ.2 nτ e e' re
        rw [Dinf.seq_of_ne_bot (domS.ne_bot hW rc).2]
        refine (ihυ ?_ ?_ ?_ ?_ (ag.cons e) (agσ.cons e') ?_ (codS _ _ rc) (codC _ _ re)).1
          pυ _ _ (r _ _ rc)
        · simpa using hρ₁
        · simpa using hρ₂
        · simpa using hρ₁'
        · simpa using hρ₂'
        · simpa using hF
      have ht := Tm.eval_ne_bot_transfer τ hW (.inr nτ) hΓ hρ₂' agσ hF domC.symm
      simp [Tm.mapDen, Dinf.seq_of_ne_bot ht,
        Dinf.seq_of_ne_bot ((codC _ _ (domC.ne_mem hW)).ne_bot hW (main _ _ (domC.ne_mem hW))).2]
      intro e e' re
      simpa using main e e' re
    · obtain ⟨pτ, nυ⟩ := Tm.varPolarity_pi_le.mp hn
      intro x y r
      have main : ∀ e e', e ~ e' ∈ₚ AS → Dinf.appNe x e ~ ⟦ Δ ∣ υ ∣ i.succ ⟧⁻ H (ρ₂ ∷ e')
          (σ ∷ ⟦ Δ ∣ τ ∣ i ⟧⁺ H ρ₂ σ g e') g (⟦ Δ ∣ τ ∣ i ⟧⁺ H ρ₂ σ g e' ⨾
            Dinf.appNe y (⟦ Δ ∣ τ ∣ i ⟧⁺ H ρ₂ σ g e')) ∈ₚ FS e := by
        intro e e' re
        have rc := iτ.1 pτ e e' re
        rw [Dinf.seq_of_ne_bot (domC.ne_bot hW rc).2]
        refine (ihυ ?_ ?_ ?_ ?_ (ag.cons e) (agσ.cons _) ?_ (codS _ _ re) (codC _ _ rc)).2
          nυ _ _ (r _ _ rc)
        · simpa using hρ₁
        · simpa using hρ₂
        · simpa using hρ₁'
        · simpa using hρ₂'
        · simpa using hF
      simp [Tm.comapDen, Dinf.seq_of_ne_bot domS.left_ne_bot.2,
        Dinf.seq_of_ne_bot ((codS _ _ (domS.ne_mem hW)).ne_bot hW (main _ _ (domS.ne_mem hW))).2]
      intro e e' re
      simpa using main e e' re
  | sigma τ υ ihτ ihυ =>
    obtain ⟨AS, FS, domS, codS, rfl⟩ := Decode.strict_sigma_inv hS
    obtain ⟨AC, FC, domC, codC, rfl⟩ := Decode.strict_sigma_inv hC
    have iτ := ihτ hρ₁ hρ₂ hρ₁' hρ₂' ag agσ hF domS domC
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain ⟨pτ, pυ⟩ := Tm.varPolarity_sigma_le.mp hp
      intro x y r
      have rc := iτ.1 pτ _ _ r.1
      have r₂ := (ihυ (by simpa using hρ₁) (by simpa using hρ₂) (by simpa using hρ₁')
        (by simpa using hρ₂') (ag.cons _) (agσ.cons _) (by simpa using hF)
        (codS _ _ r.1) (codC _ _ rc)).1 pυ _ _ r.2
      have hυ := Tm.eval_ne_bot_transfer υ hW (.inl pυ) hΓ (by simpa using hρ₂') (agσ.cons Dinf.ne)
        (by simpa using hF) (codC _ _ (domC.ne_mem hW)).symm
      simp [Tm.mapDen, Dinf.seq_of_ne_bot hυ,
        Dinf.seq_of_ne_bot (domC.ne_bot hW rc).2, Dinf.seq_of_ne_bot ((codC _ _ rc).ne_bot hW r₂).2]
      constructor
      · simpa using rc
      · simpa using r₂
    · obtain ⟨nτ, nυ⟩ := Tm.varPolarity_sigma_le.mp hn
      intro x y r
      have rc := iτ.2 nτ _ _ r.1
      have r₂ := (ihυ (by simpa using hρ₁) (by simpa using hρ₂) (by simpa using hρ₁')
        (by simpa using hρ₂') (ag.cons _) (agσ.cons _) (by simpa using hF)
        (codS _ _ rc) (codC _ _ r.1)).2 nυ _ _ r.2
      simp [Tm.comapDen,
        Dinf.seq_of_ne_bot (codS _ _ (domS.ne_mem hW)).left_ne_bot.2,
        Dinf.seq_of_ne_bot (domS.ne_bot hW rc).2, Dinf.seq_of_ne_bot ((codS _ _ rc).ne_bot hW r₂).2]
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
  | top | star | u =>
    obtain rfl := Decode.absent_eq _ (by simp [Tm.VarAbsent]) ag hS hC
    refine ⟨fun _ _ _ r => ?_, fun _ _ _ r => ?_⟩ <;> simpa using r
  | fst | snd | id | «refl» | j | topElim | mu | ctor | elim =>
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain rfl := Decode.absent_eq _ (Tm.varAbsent_of_rigid rfl (.inl hp)) ag hS hC
      intro _ _ r
      simpa using r
    · obtain rfl := Decode.absent_eq _ (Tm.varAbsent_of_rigid rfl (.inr hn)) ag hS hC
      intro _ _ r
      simpa using r

@[expose]
public def Sig.projFam {I : PER D∞} (G : I →ₚ PER D∞) : I →ₚ PER D∞ where
  toFun d :=
    { rel x y := Dinf.fstNe x ~ Dinf.fstNe y ∈ₚ G d
      sym := ⟨fun _ _ h => (G d).symm h⟩
      tra := ⟨fun _ _ _ h h' => (G d).trans h h'⟩ }
  respCarrier _ _ _ := rfl
  respRelation _ _ hd := by
    have e : G _ = G _ := G.respRelation _ _ hd
    show _ = _
    ext x y
    constructor
    · intro h
      show _ ~ _ ∈ₚ G _
      rw [← e]
      exact h
    · intro h
      show _ ~ _ ∈ₚ G _
      rw [e]
      exact h

theorem Tm.decode_mono (A : Tm s' m) (hX : V a = some ⟨l, I, X⟩) (hΓ : V p = some ⟨l, I, Γ⟩)
    (hsub : ∀ d x y, d ~ d ∈ₚ I → x ~ y ∈ₚ X d → x ~ y ∈ₚ Γ d)
    (hs₁ : s₁.get i = Dinf.strictFam a) (hs₂ : s₂.get i = Dinf.strictFam a)
    (hc₁ : c₁.get i = Dinf.strictFam p) (ag : Env.Agree i s₁ c₁)
    (hS : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ s₁ ∼ ⟦ Δ ∣ A ⟧ᵈ s₂ ∈[k] S)
    (hC : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ c₁ ∼ ⟦ Δ ∣ A ⟧ᵈ c₂ ∈[k] C) :
    (A.VarPositive i → ∀ x y, x ~ y ∈ₚ S → x ~ y ∈ₚ C) ∧
    (A.VarNegative i → ∀ x y, x ~ y ∈ₚ C → x ~ y ∈ₚ S) := by
  induction A generalizing S C with
  | app f c' _ _ =>
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · rcases Tm.app_varPolar (.inl hp) with ⟨rfl, habs, -⟩ | habs
      · obtain ⟨_, _, _, hX', hidx, rfl⟩ := Decode.strict_family hs₁ hs₂ hS
        obtain ⟨_, _, _, hΓ', -, rfl⟩ := Decode.strict_family_left hc₁ hC
        cases hX.symm.trans hX'
        cases hΓ.symm.trans hΓ'
        rw [← Tm.eval_varAbsent c' habs ag]
        exact fun x y r => hsub _ x y (PER.refl_left _ hidx) r
      · obtain rfl := Decode.absent_eq _ habs ag hS hC
        exact fun _ _ r => r
    · rcases Tm.app_varPolar (.inr hn) with ⟨rfl, -, hneg⟩ | habs
      · exact absurd hn hneg
      · obtain rfl := Decode.absent_eq _ habs ag hS hC
        exact fun _ _ r => r
  | pi τ υ ihτ ihυ =>
    obtain ⟨AS, FS, domS, codS, rfl⟩ := Decode.strict_pi_inv hS
    obtain ⟨AC, FC, domC, codC, rfl⟩ := Decode.strict_pi_inv hC
    have iτ := ihτ hs₁ hs₂ hc₁ ag domS domC
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain ⟨nτ, pυ⟩ := Tm.varPolarity_pi_le.mp hp
      intro x y r v v' rv
      have rs := iτ.2 nτ v v' rv
      exact (ihυ (by simpa using hs₁) (by simpa using hs₂) (by simpa using hc₁) (ag.cons v)
        (codS _ _ rs) (codC _ _ rv)).1 pυ _ _ (r _ _ rs)
    · obtain ⟨pτ, nυ⟩ := Tm.varPolarity_pi_le.mp hn
      intro x y r z z' rz
      have rc := iτ.1 pτ z z' rz
      exact (ihυ (by simpa using hs₁) (by simpa using hs₂) (by simpa using hc₁) (ag.cons z)
        (codS _ _ rz) (codC _ _ rc)).2 nυ _ _ (r _ _ rc)
  | sigma τ υ ihτ ihυ =>
    obtain ⟨AS, FS, domS, codS, rfl⟩ := Decode.strict_sigma_inv hS
    obtain ⟨AC, FC, domC, codC, rfl⟩ := Decode.strict_sigma_inv hC
    have iτ := ihτ hs₁ hs₂ hc₁ ag domS domC
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain ⟨pτ, pυ⟩ := Tm.varPolarity_sigma_le.mp hp
      intro x y r
      have rc := iτ.1 pτ _ _ r.1
      exact ⟨rc, (ihυ (by simpa using hs₁) (by simpa using hs₂) (by simpa using hc₁)
        (ag.cons _) (codS _ _ r.1) (codC _ _ rc)).1 pυ _ _ r.2⟩
    · obtain ⟨nτ, nυ⟩ := Tm.varPolarity_sigma_le.mp hn
      intro x y r
      have rs := iτ.2 nτ _ _ r.1
      exact ⟨rs, (ihυ (by simpa using hs₁) (by simpa using hs₂) (by simpa using hc₁)
        (ag.cons _) (codS _ _ rs) (codC _ _ r.1)).2 nυ _ _ r.2⟩
  | lam => exact (Decode.strict_lam hS).elim
  | pair => exact (Decode.strict_pair hS).elim
  | var x =>
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain rfl := Decode.absent_eq _ (Tm.varAbsent_of_var (.inl hp)) ag hS hC
      exact fun _ _ r => r
    · obtain rfl := Decode.absent_eq _ (Tm.varAbsent_of_var (.inr hn)) ag hS hC
      exact fun _ _ r => r
  | top | star | u =>
    obtain rfl := Decode.absent_eq _ (by simp [Tm.VarAbsent]) ag hS hC
    exact ⟨fun _ _ _ r => r, fun _ _ _ r => r⟩
  | fst | snd | id | «refl» | j | topElim | mu | ctor | elim =>
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain rfl := Decode.absent_eq _ (Tm.varAbsent_of_rigid rfl (.inl hp)) ag hS hC
      exact fun _ _ r => r
    · obtain rfl := Decode.absent_eq _ (Tm.varAbsent_of_rigid rfl (.inr hn)) ag hS hC
      exact fun _ _ r => r

theorem Tm.decode_proj (A : Tm s' m) (hW : V.Good) (hX : V a = some ⟨l, I, X⟩)
    (hΓ : V p = some ⟨l, I, Γ⟩)
    (hfix : ∀ d x y, d ~ d ∈ₚ I → x ~ y ∈ₚ X d → Dinf.fstNe x = x)
    (hproj : ∀ d z z', d ~ d ∈ₚ I → z ~ z' ∈ₚ Γ d → Dinf.fstNe z ~ Dinf.fstNe z' ∈ₚ X d)
    (hidem : ∀ d z z', d ~ d ∈ₚ I → z ~ z' ∈ₚ Γ d → Dinf.fstNe z ~ z' ∈ₚ Γ d)
    (hsub : ∀ d x y, d ~ d ∈ₚ I → x ~ y ∈ₚ X d → x ~ y ∈ₚ Γ d)
    (hs₁ : s₁.get i = Dinf.strictFam a) (hs₂ : s₂.get i = Dinf.strictFam a)
    (hp₁ : p₁.get i = Dinf.strictFam a)
    (hc₁ : c₁.get i = Dinf.strictFam p) (hc₂ : c₂.get i = Dinf.strictFam p)
    (ht₁ : t₁.get i = Dinf.strictFam p)
    (ag : Env.Agree i s₁ c₁) (agt : Env.Agree i t₁ σ₁) (agc : Env.Agree i c₂ σ₂)
    (hF₁ : ∀ d, d ~ d ∈ₚ I → Dinf.appNe (σ₁.get i) d ≠ ⊥)
    (hF₂ : ∀ d, d ~ d ∈ₚ I → Dinf.appNe (σ₂.get i) d ≠ ⊥)
    (hS : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ s₁ ∼ ⟦ Δ ∣ A ⟧ᵈ s₂ ∈[k] S)
    (hC : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ c₁ ∼ ⟦ Δ ∣ A ⟧ᵈ c₂ ∈[k] C)
    (hP : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ p₁ ∼ ⟦ Δ ∣ A ⟧ᵈ s₁ ∈[k] S')
    (hT : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ c₁ ∼ ⟦ Δ ∣ A ⟧ᵈ t₁ ∈[k] C') :
    (A.VarPositive i → ∀ z z', z ~ z' ∈ₚ C →
      ⟦ Δ ∣ A ∣ i ⟧⁻ H p₁ σ₁ g z ~ ⟦ Δ ∣ A ∣ i ⟧⁻ H s₂ σ₂ g z' ∈ₚ S) ∧
    (A.VarNegative i → ∀ x y, x ~ y ∈ₚ S →
      ⟦ Δ ∣ A ∣ i ⟧⁺ H p₁ σ₁ g x ~ ⟦ Δ ∣ A ∣ i ⟧⁺ H s₂ σ₂ g y ∈ₚ C) ∧
    (A.VarPositive i → ∀ x y, x ~ y ∈ₚ S → ⟦ Δ ∣ A ∣ i ⟧⁻ H p₁ σ₁ g x ~ y ∈ₚ S) ∧
    (A.VarNegative i → ∀ x y, x ~ y ∈ₚ S → ⟦ Δ ∣ A ∣ i ⟧⁺ H p₁ σ₁ g x ~ y ∈ₚ S) ∧
    (A.VarPositive i → ∀ z z', z ~ z' ∈ₚ C → ⟦ Δ ∣ A ∣ i ⟧⁻ H p₁ σ₁ g z ~ z' ∈ₚ C) ∧
    (A.VarNegative i → ∀ z z', z ~ z' ∈ₚ C → ⟦ Δ ∣ A ∣ i ⟧⁺ H p₁ σ₁ g z ~ z' ∈ₚ C) := by
  induction A generalizing S C S' C' with
  | app f c' _ _ =>
    refine ⟨fun hp => ?_, fun hn => ?_, fun hp => ?_, fun hn => ?_, fun hp => ?_, fun hn => ?_⟩
    · rcases Tm.app_varPolar (.inl hp) with ⟨rfl, habs, -⟩ | habs
      · obtain ⟨_, _, _, hX', hidx, rfl⟩ := Decode.strict_family hs₁ hs₂ hS
        obtain ⟨_, _, _, hΓ', -, rfl⟩ := Decode.strict_family_left hc₁ hC
        cases hX.symm.trans hX'
        cases hΓ.symm.trans hΓ'
        rw [← Tm.eval_varAbsent c' habs ag]
        intro z z' rz
        simpa using hproj _ z z' (PER.refl_left _ hidx) rz
      · obtain rfl := Decode.absent_eq _ habs ag hS hC
        intro z z' rz
        rw [(Tm.mapDen_app_absent habs p₁ σ₁ g z).2, (Tm.mapDen_app_absent habs s₂ σ₂ g z').2]
        exact rz
    · rcases Tm.app_varPolar (.inr hn) with ⟨rfl, -, hneg⟩ | habs
      · exact absurd hn hneg
      · obtain rfl := Decode.absent_eq _ habs ag hS hC
        intro x y r
        rw [(Tm.mapDen_app_absent habs p₁ σ₁ g x).1, (Tm.mapDen_app_absent habs s₂ σ₂ g y).1]
        exact r
    · rcases Tm.app_varPolar (.inl hp) with ⟨rfl, habs, -⟩ | habs
      · obtain ⟨_, _, _, hX', hidx, rfl⟩ := Decode.strict_family hs₁ hs₂ hS
        cases hX.symm.trans hX'
        intro x y r
        simpa [hfix _ x y (PER.refl_left _ hidx) r] using r
      · intro x y r
        rw [(Tm.mapDen_app_absent habs p₁ σ₁ g x).2]
        exact r
    · rcases Tm.app_varPolar (.inr hn) with ⟨rfl, -, hneg⟩ | habs
      · exact absurd hn hneg
      · intro x y r
        rw [(Tm.mapDen_app_absent habs p₁ σ₁ g x).1]
        exact r
    · rcases Tm.app_varPolar (.inl hp) with ⟨rfl, habs, -⟩ | habs
      · obtain ⟨_, _, _, hΓ', hidx, rfl⟩ := Decode.strict_family_left hc₁ hC
        cases hΓ.symm.trans hΓ'
        intro z z' rz
        simpa using hidem _ z z' hidx rz
      · intro z z' rz
        rw [(Tm.mapDen_app_absent habs p₁ σ₁ g z).2]
        exact rz
    · rcases Tm.app_varPolar (.inr hn) with ⟨rfl, -, hneg⟩ | habs
      · exact absurd hn hneg
      · intro z z' rz
        rw [(Tm.mapDen_app_absent habs p₁ σ₁ g z).1]
        exact rz
  | pi τ υ ihτ ihυ =>
    obtain ⟨AS, FS, domS, codS, rfl⟩ := Decode.strict_pi_inv hS
    obtain ⟨AC, FC, domC, codC, rfl⟩ := Decode.strict_pi_inv hC
    obtain ⟨AS', FS', domP, codP, -⟩ := Decode.strict_pi_inv hP
    obtain ⟨AC', FC', domT, codT, -⟩ := Decode.strict_pi_inv hT
    obtain rfl := (Decode.mid_eq domP domS).symm
    obtain rfl := Decode.left_eq domC domT
    obtain ⟨Bp, Bn, Ip, In, Jp, Jn⟩ :=
      ihτ hs₁ hs₂ hp₁ hc₁ hc₂ ht₁ ag agt agc hF₁ hF₂ domS domC domP domT
    have mono := Tm.decode_mono τ hX hΓ hsub hs₁ hs₂ hc₁ ag domS domC
    have IH := fun (w s r q q' : D∞) (h₁ : w ~ s ∈ₚ AS) (h₂ : w ~ q' ∈ₚ AC) (h₃ : r ~ w ∈ₚ AS)
        (h₄ : w ~ q ∈ₚ AC) =>
      ihυ (by simpa using hs₁) (by simpa using hs₂) (by simpa using hp₁) (by simpa using hc₁)
        (by simpa using hc₂) (by simpa using ht₁) (ag.cons w) (agt.cons q) (agc.cons q')
        (by simpa using hF₁) (by simpa using hF₂) (codS _ _ h₁) (codC _ _ h₂) (codP _ _ h₃)
        (codT _ _ h₄)
    have tp : ⟦ Δ ∣ υ ⟧ᵈ (p₁ ∷ Dinf.ne) ≠ ⊥ := (codP _ _ (domP.ne_mem hW)).left_ne_bot.1
    have ts : ⟦ Δ ∣ υ ⟧ᵈ (s₂ ∷ Dinf.ne) ≠ ⊥ := (codS _ _ (domS.ne_mem hW)).left_ne_bot.2
    have tσ₁ : υ.VarNegative i.succ → ⟦ Δ ∣ υ ⟧ᵈ (σ₁ ∷ Dinf.ne) ≠ ⊥ := fun nυ =>
      Tm.eval_ne_bot_transfer υ hW (.inr nυ) hΓ (by simpa using ht₁) (agt.cons Dinf.ne)
        (by simpa using hF₁) (codT _ _ (domT.ne_mem hW)).symm
    have tσ₂ : υ.VarNegative i.succ → ⟦ Δ ∣ υ ⟧ᵈ (σ₂ ∷ Dinf.ne) ≠ ⊥ := fun nυ =>
      Tm.eval_ne_bot_transfer υ hW (.inr nυ) hΓ (by simpa using hc₂) (agc.cons Dinf.ne)
        (by simpa using hF₂) (codC _ _ (domC.ne_mem hW)).symm
    refine ⟨fun hp => ?_, fun hn => ?_, fun hp => ?_, fun hn => ?_, fun hp => ?_, fun hn => ?_⟩
    · obtain ⟨nτ, pυ⟩ := Tm.varPolarity_pi_le.mp hp
      intro z z' rz
      have main : ∀ b b', b ~ b' ∈ₚ AS →
          ⟦ Δ ∣ υ ∣ i.succ ⟧⁻ H (p₁ ∷ b) (σ₁ ∷ ⟦ Δ ∣ τ ∣ i ⟧⁺ H p₁ σ₁ g b) g
            (⟦ Δ ∣ τ ∣ i ⟧⁺ H p₁ σ₁ g b ⨾ Dinf.appNe z (⟦ Δ ∣ τ ∣ i ⟧⁺ H p₁ σ₁ g b)) ~
          ⟦ Δ ∣ υ ∣ i.succ ⟧⁻ H (s₂ ∷ b') (σ₂ ∷ ⟦ Δ ∣ τ ∣ i ⟧⁺ H s₂ σ₂ g b') g
            (⟦ Δ ∣ τ ∣ i ⟧⁺ H s₂ σ₂ g b' ⨾ Dinf.appNe z' (⟦ Δ ∣ τ ∣ i ⟧⁺ H s₂ σ₂ g b')) ∈ₚ FS b := by
        intro b b' rb
        have m₁₂ := Bn nτ b b' rb
        have m₁ := In nτ b b' rb
        have mb : ⟦ Δ ∣ τ ∣ i ⟧⁺ H p₁ σ₁ g b ~ b ∈ₚ AS := AS.trans m₁ (AS.symm rb)
        rw [Dinf.seq_of_ne_bot (domC.ne_bot hW m₁₂).1, Dinf.seq_of_ne_bot (domC.ne_bot hW m₁₂).2,
          FS.congr (AS.symm mb)]
        exact (IH _ _ _ _ _ m₁ m₁₂ (AS.symm mb) (AC.refl_left m₁₂)).1 pυ _ _ (rz _ _ m₁₂)
      have hne := (codS _ _ (domS.ne_mem hW)).ne_bot hW (main _ _ (domS.ne_mem hW))
      simp [Tm.comapDen, Dinf.seq_of_ne_bot domP.left_ne_bot.1,
        Dinf.seq_of_ne_bot domS.left_ne_bot.2, Dinf.seq_of_ne_bot hne.1, Dinf.seq_of_ne_bot hne.2]
      intro b b' rb
      simpa using main b b' rb
    · obtain ⟨pτ, nυ⟩ := Tm.varPolarity_pi_le.mp hn
      intro x y r
      have main : ∀ e e', e ~ e' ∈ₚ AC →
          ⟦ Δ ∣ υ ∣ i.succ ⟧⁺ H (p₁ ∷ ⟦ Δ ∣ τ ∣ i ⟧⁻ H p₁ σ₁ g e) (σ₁ ∷ e) g
            (⟦ Δ ∣ τ ∣ i ⟧⁻ H p₁ σ₁ g e ⨾ Dinf.appNe x (⟦ Δ ∣ τ ∣ i ⟧⁻ H p₁ σ₁ g e)) ~
          ⟦ Δ ∣ υ ∣ i.succ ⟧⁺ H (s₂ ∷ ⟦ Δ ∣ τ ∣ i ⟧⁻ H s₂ σ₂ g e') (σ₂ ∷ e') g
            (⟦ Δ ∣ τ ∣ i ⟧⁻ H s₂ σ₂ g e' ⨾ Dinf.appNe y (⟦ Δ ∣ τ ∣ i ⟧⁻ H s₂ σ₂ g e')) ∈ₚ FC e := by
        intro e e' re
        have c₁₂ := Bp pτ e e' re
        have ce := Jp pτ e e (AC.refl_left re)
        have ce' := Jp pτ e e' re
        rw [Dinf.seq_of_ne_bot (domS.ne_bot hW c₁₂).1, Dinf.seq_of_ne_bot (domS.ne_bot hW c₁₂).2,
          FC.congr (AC.symm ce)]
        exact (IH _ _ _ _ _ c₁₂ ce' (AS.refl_left c₁₂) ce).2.1 nυ _ _ (r _ _ c₁₂)
      have hne := (codC _ _ (domC.ne_mem hW)).ne_bot hW (main _ _ (domC.ne_mem hW))
      simp [Tm.mapDen,
        Dinf.seq_of_ne_bot (Tm.eval_ne_bot_transfer τ hW (.inl pτ) hΓ ht₁ agt hF₁ domT.symm),
        Dinf.seq_of_ne_bot (Tm.eval_ne_bot_transfer τ hW (.inl pτ) hΓ hc₂ agc hF₂ domC.symm),
        Dinf.seq_of_ne_bot hne.1, Dinf.seq_of_ne_bot hne.2]
      intro e e' re
      simpa using main e e' re
    · obtain ⟨nτ, pυ⟩ := Tm.varPolarity_pi_le.mp hp
      intro x y r
      have main : ∀ b b', b ~ b' ∈ₚ AS →
          ⟦ Δ ∣ υ ∣ i.succ ⟧⁻ H (p₁ ∷ b) (σ₁ ∷ ⟦ Δ ∣ τ ∣ i ⟧⁺ H p₁ σ₁ g b) g
            (⟦ Δ ∣ τ ∣ i ⟧⁺ H p₁ σ₁ g b ⨾ Dinf.appNe x (⟦ Δ ∣ τ ∣ i ⟧⁺ H p₁ σ₁ g b)) ~
            Dinf.appNe y b' ∈ₚ FS b := by
        intro b b' rb
        have m₁₂ := Bn nτ b b' rb
        have m₁ := In nτ b b' rb
        have mb : ⟦ Δ ∣ τ ∣ i ⟧⁺ H p₁ σ₁ g b ~ b ∈ₚ AS := AS.trans m₁ (AS.symm rb)
        rw [Dinf.seq_of_ne_bot (domC.ne_bot hW m₁₂).1, FS.congr (AS.symm mb)]
        exact (IH _ _ _ _ _ m₁ m₁₂ (AS.symm mb) (AC.refl_left m₁₂)).2.2.1 pυ _ _ (r _ _ m₁)
      have hne := (codS _ _ (domS.ne_mem hW)).ne_bot hW (main _ _ (domS.ne_mem hW))
      simp [Tm.comapDen, Dinf.seq_of_ne_bot domP.left_ne_bot.1,
        Dinf.seq_of_ne_bot hne.1]
      intro b b' rb
      simpa using main b b' rb
    · obtain ⟨pτ, nυ⟩ := Tm.varPolarity_pi_le.mp hn
      intro x y r
      have main : ∀ e e', e ~ e' ∈ₚ AS →
          ⟦ Δ ∣ υ ∣ i.succ ⟧⁺ H (p₁ ∷ ⟦ Δ ∣ τ ∣ i ⟧⁻ H p₁ σ₁ g e) (σ₁ ∷ e) g
            (⟦ Δ ∣ τ ∣ i ⟧⁻ H p₁ σ₁ g e ⨾ Dinf.appNe x (⟦ Δ ∣ τ ∣ i ⟧⁻ H p₁ σ₁ g e)) ~
            Dinf.appNe y e' ∈ₚ FS e := by
        intro e e' re
        have cy := Ip pτ e e' re
        have ec := mono.1 pτ e e' re
        have ce := Jp pτ e e (AC.refl_left ec)
        have cs : ⟦ Δ ∣ τ ∣ i ⟧⁻ H p₁ σ₁ g e ~ e ∈ₚ AS := AS.trans cy (AS.symm re)
        rw [Dinf.seq_of_ne_bot (domS.ne_bot hW cy).1, FS.congr (AS.symm cs)]
        exact (IH _ _ _ _ _ cy ce (AS.refl_left cy) ce).2.2.2.1 nυ _ _ (r _ _ cy)
      have hne := (codS _ _ (domS.ne_mem hW)).ne_bot hW (main _ _ (domS.ne_mem hW))
      simp [Tm.mapDen,
        Dinf.seq_of_ne_bot (Tm.eval_ne_bot_transfer τ hW (.inl pτ) hΓ ht₁ agt hF₁ domT.symm),
        Dinf.seq_of_ne_bot hne.1]
      intro e e' re
      simpa using main e e' re
    · obtain ⟨nτ, pυ⟩ := Tm.varPolarity_pi_le.mp hp
      intro z z' rz
      have main : ∀ v v', v ~ v' ∈ₚ AC →
          ⟦ Δ ∣ υ ∣ i.succ ⟧⁻ H (p₁ ∷ v) (σ₁ ∷ ⟦ Δ ∣ τ ∣ i ⟧⁺ H p₁ σ₁ g v) g
            (⟦ Δ ∣ τ ∣ i ⟧⁺ H p₁ σ₁ g v ⨾ Dinf.appNe z (⟦ Δ ∣ τ ∣ i ⟧⁺ H p₁ σ₁ g v)) ~
            Dinf.appNe z' v' ∈ₚ FC v := by
        intro v v' rv
        have vs := mono.2 nτ v v' rv
        have mv := Jn nτ v v' rv
        have ms := In nτ v v' vs
        have mvs : ⟦ Δ ∣ τ ∣ i ⟧⁺ H p₁ σ₁ g v ~ v ∈ₚ AS := AS.trans ms (AS.symm vs)
        have mvc : ⟦ Δ ∣ τ ∣ i ⟧⁺ H p₁ σ₁ g v ~ v ∈ₚ AC := AC.trans mv (AC.symm rv)
        rw [Dinf.seq_of_ne_bot (domC.ne_bot hW mv).1, FC.congr (AC.symm mvc)]
        exact (IH _ _ _ _ _ ms mv (AS.symm mvs) (AC.refl_left mv)).2.2.2.2.1 pυ _ _ (rz _ _ mv)
      have hne := (codC _ _ (domC.ne_mem hW)).ne_bot hW (main _ _ (domC.ne_mem hW))
      simp [Tm.comapDen, Dinf.seq_of_ne_bot domP.left_ne_bot.1,
        Dinf.seq_of_ne_bot hne.1]
      intro v v' rv
      simpa using main v v' rv
    · obtain ⟨pτ, nυ⟩ := Tm.varPolarity_pi_le.mp hn
      intro v v' rv
      have main : ∀ e e', e ~ e' ∈ₚ AC →
          ⟦ Δ ∣ υ ∣ i.succ ⟧⁺ H (p₁ ∷ ⟦ Δ ∣ τ ∣ i ⟧⁻ H p₁ σ₁ g e) (σ₁ ∷ e) g
            (⟦ Δ ∣ τ ∣ i ⟧⁻ H p₁ σ₁ g e ⨾ Dinf.appNe v (⟦ Δ ∣ τ ∣ i ⟧⁻ H p₁ σ₁ g e)) ~
            Dinf.appNe v' e' ∈ₚ FC e := by
        intro e e' re
        have c₁₂ := Bp pτ e e' re
        have ce := Jp pτ e e (AC.refl_left re)
        have ce' := Jp pτ e e' re
        rw [Dinf.seq_of_ne_bot (domS.ne_bot hW c₁₂).1, FC.congr (AC.symm ce)]
        exact (IH _ _ _ _ _ c₁₂ ce' (AS.refl_left c₁₂) ce).2.2.2.2.2 nυ _ _ (rv _ _ ce')
      have hne := (codC _ _ (domC.ne_mem hW)).ne_bot hW (main _ _ (domC.ne_mem hW))
      simp [Tm.mapDen,
        Dinf.seq_of_ne_bot (Tm.eval_ne_bot_transfer τ hW (.inl pτ) hΓ ht₁ agt hF₁ domT.symm),
        Dinf.seq_of_ne_bot hne.1]
      intro e e' re
      simpa using main e e' re
  | sigma τ υ ihτ ihυ =>
    obtain ⟨AS, FS, domS, codS, rfl⟩ := Decode.strict_sigma_inv hS
    obtain ⟨AC, FC, domC, codC, rfl⟩ := Decode.strict_sigma_inv hC
    obtain ⟨AS', FS', domP, codP, -⟩ := Decode.strict_sigma_inv hP
    obtain ⟨AC', FC', domT, codT, -⟩ := Decode.strict_sigma_inv hT
    obtain rfl := (Decode.mid_eq domP domS).symm
    obtain rfl := Decode.left_eq domC domT
    obtain ⟨Bp, Bn, Ip, In, Jp, Jn⟩ :=
      ihτ hs₁ hs₂ hp₁ hc₁ hc₂ ht₁ ag agt agc hF₁ hF₂ domS domC domP domT
    have mono := Tm.decode_mono τ hX hΓ hsub hs₁ hs₂ hc₁ ag domS domC
    have IH := fun (w s r q q' : D∞) (h₁ : w ~ s ∈ₚ AS) (h₂ : w ~ q' ∈ₚ AC) (h₃ : r ~ w ∈ₚ AS)
        (h₄ : w ~ q ∈ₚ AC) =>
      ihυ (by simpa using hs₁) (by simpa using hs₂) (by simpa using hp₁) (by simpa using hc₁)
        (by simpa using hc₂) (by simpa using ht₁) (ag.cons w) (agt.cons q) (agc.cons q')
        (by simpa using hF₁) (by simpa using hF₂) (codS _ _ h₁) (codC _ _ h₂) (codP _ _ h₃)
        (codT _ _ h₄)
    have tp : ⟦ Δ ∣ υ ⟧ᵈ (p₁ ∷ Dinf.ne) ≠ ⊥ := (codP _ _ (domP.ne_mem hW)).left_ne_bot.1
    have ts : ⟦ Δ ∣ υ ⟧ᵈ (s₂ ∷ Dinf.ne) ≠ ⊥ := (codS _ _ (domS.ne_mem hW)).left_ne_bot.2
    have tσ₁ : υ.VarNegative i.succ → ⟦ Δ ∣ υ ⟧ᵈ (σ₁ ∷ Dinf.ne) ≠ ⊥ := fun nυ =>
      Tm.eval_ne_bot_transfer υ hW (.inr nυ) hΓ (by simpa using ht₁) (agt.cons Dinf.ne)
        (by simpa using hF₁) (codT _ _ (domT.ne_mem hW)).symm
    have tσ₂ : υ.VarNegative i.succ → ⟦ Δ ∣ υ ⟧ᵈ (σ₂ ∷ Dinf.ne) ≠ ⊥ := fun nυ =>
      Tm.eval_ne_bot_transfer υ hW (.inr nυ) hΓ (by simpa using hc₂) (agc.cons Dinf.ne)
        (by simpa using hF₂) (codC _ _ (domC.ne_mem hW)).symm
    refine ⟨fun hp => ?_, fun hn => ?_, fun hp => ?_, fun hn => ?_, fun hp => ?_, fun hn => ?_⟩
    · obtain ⟨pτ, pυ⟩ := Tm.varPolarity_sigma_le.mp hp
      intro z z' rz
      have c₁₂ := Bp pτ _ _ rz.1
      have ce' := Jp pτ _ _ rz.1
      have ce := Jp pτ _ _ (AC.refl_left rz.1)
      have k := (IH _ _ _ _ _ c₁₂ ce' (AS.refl_left c₁₂) ce).1 pυ _ _
        (FC.congr (AC.symm ce) ▸ rz.2)
      simp [Tm.comapDen, Dinf.seq_of_ne_bot tp,
        Dinf.seq_of_ne_bot ts, Dinf.seq_of_ne_bot (domS.ne_bot hW c₁₂).1, Dinf.seq_of_ne_bot (domS.ne_bot hW c₁₂).2,
        Dinf.seq_of_ne_bot ((codS _ _ c₁₂).ne_bot hW k).1,
        Dinf.seq_of_ne_bot ((codS _ _ c₁₂).ne_bot hW k).2]
      constructor
      · simpa using c₁₂
      · simpa using k
    · obtain ⟨nτ, nυ⟩ := Tm.varPolarity_sigma_le.mp hn
      intro x y r
      have m₁₂ := Bn nτ _ _ r.1
      have m₁ := In nτ _ _ r.1
      have mx : _ ~ Dinf.fstNe x ∈ₚ AS := AS.trans m₁ (AS.symm r.1)
      have k := (IH _ _ _ _ _ m₁ m₁₂ (AS.symm mx) (AC.refl_left m₁₂)).2.1 nυ _ _
        (FS.congr (AS.symm mx) ▸ r.2)
      simp [Tm.mapDen, Dinf.seq_of_ne_bot (tσ₁ nυ),
        Dinf.seq_of_ne_bot (tσ₂ nυ), Dinf.seq_of_ne_bot (domC.ne_bot hW m₁₂).1, Dinf.seq_of_ne_bot (domC.ne_bot hW m₁₂).2,
        Dinf.seq_of_ne_bot ((codC _ _ m₁₂).ne_bot hW k).1,
        Dinf.seq_of_ne_bot ((codC _ _ m₁₂).ne_bot hW k).2]
      constructor
      · simpa using m₁₂
      · simpa using k
    · obtain ⟨pτ, pυ⟩ := Tm.varPolarity_sigma_le.mp hp
      intro x y r
      have cy := Ip pτ _ _ r.1
      have ec := mono.1 pτ _ _ r.1
      have ce := Jp pτ _ _ (AC.refl_left ec)
      have cs : _ ~ Dinf.fstNe x ∈ₚ AS := AS.trans cy (AS.symm r.1)
      have k := (IH _ _ _ _ _ cy ce (AS.refl_left cy) ce).2.2.1 pυ _ _
        (FS.congr (AS.symm cs) ▸ r.2)
      simp [Tm.comapDen, Dinf.seq_of_ne_bot tp,
        Dinf.seq_of_ne_bot (domS.ne_bot hW cy).1, Dinf.seq_of_ne_bot ((codS _ _ cy).ne_bot hW k).1]
      constructor
      · simpa using cy
      · simpa using k
    · obtain ⟨nτ, nυ⟩ := Tm.varPolarity_sigma_le.mp hn
      intro x y r
      have my := In nτ _ _ r.1
      have m₁₂ := Bn nτ _ _ r.1
      have mx : _ ~ Dinf.fstNe x ∈ₚ AS := AS.trans my (AS.symm r.1)
      have k := (IH _ _ _ _ _ my m₁₂ (AS.symm mx) (AC.refl_left m₁₂)).2.2.2.1 nυ _ _
        (FS.congr (AS.symm mx) ▸ r.2)
      simp [Tm.mapDen, Dinf.seq_of_ne_bot (tσ₁ nυ),
        Dinf.seq_of_ne_bot (domS.ne_bot hW my).1, Dinf.seq_of_ne_bot ((codS _ _ my).ne_bot hW k).1]
      constructor
      · simpa using my
      · simpa using k
    · obtain ⟨pτ, pυ⟩ := Tm.varPolarity_sigma_le.mp hp
      intro z z' rz
      have ce' := Jp pτ _ _ rz.1
      have ce := Jp pτ _ _ (AC.refl_left rz.1)
      have c₁₂ := Bp pτ _ _ rz.1
      have k := (IH _ _ _ _ _ c₁₂ ce' (AS.refl_left c₁₂) ce).2.2.2.2.1 pυ _ _
        (FC.congr (AC.symm ce) ▸ rz.2)
      simp [Tm.comapDen, Dinf.seq_of_ne_bot tp,
        Dinf.seq_of_ne_bot (domC.ne_bot hW ce').1, Dinf.seq_of_ne_bot ((codC _ _ ce').ne_bot hW k).1]
      constructor
      · simpa using ce'
      · simpa using k
    · obtain ⟨nτ, nυ⟩ := Tm.varPolarity_sigma_le.mp hn
      intro z z' rz
      have mz' := Jn nτ _ _ rz.1
      have zs := mono.2 nτ _ _ rz.1
      have ms := In nτ _ _ zs
      have mzs : _ ~ Dinf.fstNe z ∈ₚ AS := AS.trans ms (AS.symm zs)
      have mzc : _ ~ Dinf.fstNe z ∈ₚ AC := AC.trans mz' (AC.symm rz.1)
      have k := (IH _ _ _ _ _ ms mz' (AS.symm mzs) (AC.refl_left mz')).2.2.2.2.2 nυ _ _
        (FC.congr (AC.symm mzc) ▸ rz.2)
      simp [Tm.mapDen, Dinf.seq_of_ne_bot (tσ₁ nυ),
        Dinf.seq_of_ne_bot (domC.ne_bot hW mz').1, Dinf.seq_of_ne_bot ((codC _ _ mz').ne_bot hW k).1]
      constructor
      · simpa using mz'
      · simpa using k
  | lam => exact (Decode.strict_lam hS).elim
  | pair => exact (Decode.strict_pair hS).elim
  | var x =>
    refine ⟨fun hp => ?_, fun hn => ?_, fun hp => ?_, fun hn => ?_, fun hp => ?_, fun hn => ?_⟩
    · obtain rfl := Decode.absent_eq _ (Tm.varAbsent_of_var (.inl hp)) ag hS hC
      exact fun _ _ r => by simpa using r
    · obtain rfl := Decode.absent_eq _ (Tm.varAbsent_of_var (.inr hn)) ag hS hC
      exact fun _ _ r => by simpa using r
    all_goals exact fun _ _ r => by simpa using r
  | top | star | u =>
    obtain rfl := Decode.absent_eq _ (by simp [Tm.VarAbsent]) ag hS hC
    exact ⟨fun _ _ _ r => by simpa using r, fun _ _ _ r => by simpa using r,
      fun _ _ _ r => by simpa using r, fun _ _ _ r => by simpa using r,
      fun _ _ _ r => by simpa using r, fun _ _ _ r => by simpa using r⟩
  | fst | snd | id | «refl» | j | topElim | mu | ctor | elim =>
    refine ⟨fun hp => ?_, fun hn => ?_, fun hp => ?_, fun hn => ?_, fun hp => ?_, fun hn => ?_⟩
    · obtain rfl := Decode.absent_eq _ (Tm.varAbsent_of_rigid rfl (.inl hp)) ag hS hC
      exact fun _ _ r => by simpa using r
    · obtain rfl := Decode.absent_eq _ (Tm.varAbsent_of_rigid rfl (.inr hn)) ag hS hC
      exact fun _ _ r => by simpa using r
    all_goals exact fun _ _ r => by simpa using r

public theorem Tm.decode_graph_set (A : Tm s' 2) {S : World} {X Y : I →ₚ PER D∞} (hS : S.Good)
    (gX : GoodFam X) (gY : GoodFam Y) (ha : S a = none) (hb : S b = none) (hab : a ≠ b)
    (hleaf : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ X d → x ~ H d' Dinf.ne ⨾ y ⨾ g d' y ⨾ Dinf.pair y (g d' y) ∈ₚ Y d)
    (hF : ∀ d, d ~ d ∈ₚ I → Dinf.appNe F d ≠ ⊥) (pos : A.VarPositive 1)
    (h₁ : ⊨[S.set a l I X] ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.strictFam a ∷ i₁)
      ∼ ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.strictFam a ∷ i₂) ∈[l] R)
    (h₂ : ⊨[S.set b l I Y] ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.strictFam b ∷ i₁)
      ∼ ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.strictFam b ∷ i₂) ∈[l] C)
    (r : x ~ y ∈ₚ R) :
    x ~ ⟦ Δ ∣ A ∣ 1 ⟧⁺ H (∅ ∷ Dinf.strictFam a ∷ i₂) (∅ ∷ F ∷ i₂) g y ∈ₚ C := by
  refine (Tm.decode_graph (l := l) A (World.Good.set (World.Good.set hS gX a l) gY b l) ?_ ?_ hleaf
    rfl rfl rfl rfl (by simp) (by simp) (by simpa using hF) (Decode.set_left hb hab h₁)
    (Decode.set_right ha hab h₂)).1 pos _ _ r
  all_goals simp [World.set_apply, hab]

public theorem Sig.projFam_good {I : PER D∞} {X : I →ₚ PER D∞} (gX : GoodFam X) :
    GoodFam (Sig.projFam X) := by
  intro d hd
  refine ⟨?_, fun x y h hx => ?_⟩
  · show Dinf.fstNe Dinf.ne ~ Dinf.fstNe Dinf.ne ∈ₚ X d
    simpa using (gX d hd).1
  · subst hx
    exact (gX d hd).2 _ _ (show Dinf.fstNe ⊥ ~ _ ∈ₚ X d from h) (by simp)

public theorem Tm.comap_map_set (A : Tm s' 2) {S : World} {X : I →ₚ PER D∞} (hS : S.Good)
    (gX : GoodFam X) (ha : S a = none) (hb : S b = none) (hab : a ≠ b)
    (hfix : ∀ d x y, d ~ d ∈ₚ I → x ~ y ∈ₚ X d → Dinf.fstNe x = x)
    (hleaf : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ X d →
      x ~ H d' Dinf.ne ⨾ y ⨾ g d' y ⨾ Dinf.pair y (g d' y) ∈ₚ Sig.projFam X d)
    (hF : ∀ d, d ~ d ∈ₚ I → Dinf.appNe F d ≠ ⊥) (hF' : ∀ d, d ~ d ∈ₚ I → Dinf.appNe F' d ≠ ⊥)
    (pos : A.VarPositive 1)
    (h₁ : ⊨[S.set a l I X] ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.strictFam a ∷ i)
      ∼ ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.strictFam a ∷ i) ∈[l] R)
    (h₂ : ⊨[S.set b l I (Sig.projFam X)] ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.strictFam b ∷ i)
      ∼ ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.strictFam b ∷ i) ∈[l] C)
    (r : x ~ y ∈ₚ R) :
    x ~ ⟦ Δ ∣ A ∣ 1 ⟧⁻ H' (∅ ∷ Dinf.strictFam a ∷ i) (∅ ∷ F' ∷ i) g'
      (⟦ Δ ∣ A ∣ 1 ⟧⁺ H (∅ ∷ Dinf.strictFam a ∷ i) (∅ ∷ F ∷ i) g y) ∈ₚ R := by
  have hV := World.Good.set (World.Good.set hS gX a l) (Sig.projFam_good gX) b l
  have hX : ((S.set a l I X).set b l I (Sig.projFam X)) a = some ⟨l, I, X⟩ := by
    simp [World.set_apply, hab]
  have hΓ : ((S.set a l I X).set b l I (Sig.projFam X)) b = some ⟨l, I, Sig.projFam X⟩ := by
    simp [World.set_apply]
  have d₁ := Decode.set_left (Y := Sig.projFam X) hb hab h₁
  have d₂ := Decode.set_right (X := X) ha hab h₂
  have gr := (Tm.decode_graph (l := l) (i := 1) (ρ₁ := ∅ ∷ Dinf.strictFam a ∷ i)
    (ρ₂ := ∅ ∷ Dinf.strictFam a ∷ i) (ρ₁' := ∅ ∷ Dinf.strictFam b ∷ i)
    (ρ₂' := ∅ ∷ Dinf.strictFam b ∷ i) (σ := ∅ ∷ F ∷ i) A hV hX hΓ hleaf rfl rfl rfl rfl
    (by simp) (by simp)
    (by simpa using hF) d₁ d₂).1 pos _ _ r
  have pr := Tm.decode_proj (H := H') (g := g') (i := 1) (s₁ := ∅ ∷ Dinf.strictFam a ∷ i)
    (s₂ := ∅ ∷ Dinf.strictFam a ∷ i) (p₁ := ∅ ∷ Dinf.strictFam a ∷ i)
    (c₁ := ∅ ∷ Dinf.strictFam b ∷ i) (c₂ := ∅ ∷ Dinf.strictFam b ∷ i)
    (t₁ := ∅ ∷ Dinf.strictFam b ∷ i) (σ₁ := ∅ ∷ F' ∷ i) (σ₂ := ∅ ∷ F' ∷ i)
    A hV hX hΓ hfix (fun _ _ _ _ h => h)
    (fun d z z' hd h => by
      show Dinf.fstNe (Dinf.fstNe z) ~ Dinf.fstNe z' ∈ₚ X d
      rw [hfix d _ _ hd ((X d).refl_left h)]
      exact h)
    (fun d x y hd h => by
      show Dinf.fstNe x ~ Dinf.fstNe y ∈ₚ X d
      rw [hfix d _ _ hd h, hfix d _ _ hd ((X d).refl_right h)]
      exact h)
    rfl rfl rfl rfl rfl rfl (by simp) (by simp) (by simp) (by simpa using hF') (by simpa using hF')
    d₁ d₂ d₁ d₂
  exact R.trans (R.symm (pr.2.2.1 pos _ _ (R.refl_left r))) (pr.1 pos _ _ gr)

public theorem Tm.comap_ne_set (A : Tm s' 2) {S : World} {X : I →ₚ PER D∞} (hS : S.Good)
    (gX : GoodFam X) (ha : S a = none) (hb : S b = none) (hab : a ≠ b)
    (hfix : ∀ d x y, d ~ d ∈ₚ I → x ~ y ∈ₚ X d → Dinf.fstNe x = x)
    (hF : ∀ d, d ~ d ∈ₚ I → Dinf.appNe F d ≠ ⊥) (pos : A.VarPositive 1)
    (h₁ : ⊨[S.set a l I X] ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.strictFam a ∷ i)
      ∼ ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.strictFam a ∷ i) ∈[l] R)
    (h₂ : ⊨[S.set b l I (Sig.projFam X)] ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.strictFam b ∷ i)
      ∼ ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.strictFam b ∷ i) ∈[l] C) :
    ⟦ Δ ∣ A ∣ 1 ⟧⁻ H (∅ ∷ Dinf.strictFam a ∷ i) (∅ ∷ F ∷ i) g' Dinf.ne ~
      ⟦ Δ ∣ A ∣ 1 ⟧⁻ H (∅ ∷ Dinf.strictFam a ∷ i) (∅ ∷ F ∷ i) g' Dinf.ne ∈ₚ R := by
  have hV := World.Good.set (World.Good.set hS gX a l) (Sig.projFam_good gX) b l
  have hX : ((S.set a l I X).set b l I (Sig.projFam X)) a = some ⟨l, I, X⟩ := by
    simp [World.set_apply, hab]
  have hΓ : ((S.set a l I X).set b l I (Sig.projFam X)) b = some ⟨l, I, Sig.projFam X⟩ := by
    simp [World.set_apply]
  have d₁ := Decode.set_left (Y := Sig.projFam X) hb hab h₁
  have d₂ := Decode.set_right (X := X) ha hab h₂
  have pr := Tm.decode_proj (H := H) (g := g') (i := 1) (s₁ := ∅ ∷ Dinf.strictFam a ∷ i)
    (s₂ := ∅ ∷ Dinf.strictFam a ∷ i) (p₁ := ∅ ∷ Dinf.strictFam a ∷ i)
    (c₁ := ∅ ∷ Dinf.strictFam b ∷ i) (c₂ := ∅ ∷ Dinf.strictFam b ∷ i)
    (t₁ := ∅ ∷ Dinf.strictFam b ∷ i) (σ₁ := ∅ ∷ F ∷ i) (σ₂ := ∅ ∷ F ∷ i)
    A hV hX hΓ hfix (fun _ _ _ _ h => h)
    (fun d z z' hd h => by
      show Dinf.fstNe (Dinf.fstNe z) ~ Dinf.fstNe z' ∈ₚ X d
      rw [hfix d _ _ hd ((X d).refl_left h)]
      exact h)
    (fun d x y hd h => by
      show Dinf.fstNe x ~ Dinf.fstNe y ∈ₚ X d
      rw [hfix d _ _ hd h, hfix d _ _ hd ((X d).refl_right h)]
      exact h)
    rfl rfl rfl rfl rfl rfl (by simp) (by simp) (by simp) (by simpa using hF) (by simpa using hF)
    d₁ d₂ d₁ d₂
  exact pr.1 pos _ _ (d₂.ne_mem hV)

public theorem Sig.motiveFn_mu (Δ : Sig s) (c : Fin k) (ρ : ValEnv m) :
    Sig.motiveFn Δ (μ c # 1 : Tm k (m + 2)) ρ = ƛₛ i _ ↦ i ⨾ Dinf.mu c i :=
  ScottContinuousF.ext fun _ => ScottContinuousF.ext fun _ => by simp [Sig.motiveFn]

public theorem Dinf.totalVal_mu_ne_bot (hI : I ≠ ⊥) (hd : d ≠ ⊥) :
    Dinf.appNe (Dinf.totalVal c I (ƛₛ i _ ↦ i ⨾ Dinf.mu c i)) d ≠ ⊥ := by
  simp [Dinf.totalVal, Dinf.sigmaAt, Dinf.appNe_lam, Dinf.seq_of_ne_bot hI,
    Dinf.seq_of_ne_bot hd]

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
      simp [Tm.normDen,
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
      simp [Tm.normDen, Dinf.seq_of_ne_bot (domS.ne_bot hW rc).2,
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
        obtain ⟨_, _, _, hT'', -, rfl⟩ := Decode.strict_family_left hσ₁ hC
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
      simp [Tm.normDen, Dinf.seq_of_ne_bot, (codC _ _ (domC.ne_mem hW)).ne_bot hW (core _ _ (domC.ne_mem hW))]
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
      simp [Tm.normDen, Dinf.seq_of_ne_bot, domC.ne_bot hW rn, (codC _ _ rn).ne_bot hW key]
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
  | top | star | u =>
    obtain rfl := Decode.absent_eq _ (by simp [Tm.VarAbsent]) ag₁ hS hC
    refine ⟨fun _ _ _ r => ?_, fun _ _ _ r => ?_⟩ <;> simpa using r
  | fst | snd | id | «refl» | j | topElim | mu | ctor | elim =>
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain rfl := Decode.absent_eq _ (Tm.varAbsent_of_rigid rfl (.inl hp)) ag₁ hS hC
      intro _ _ r
      simpa using r
    · obtain rfl := Decode.absent_eq _ (Tm.varAbsent_of_rigid rfl (.inr hn)) ag₁ hS hC
      intro _ _ r
      simpa using r


theorem Tm.decode_graph_tot (A : Tm s' m) (hW : V.Good) (hX : V a = some ⟨l, I, X⟩)
    (hΓ : V p = some ⟨l, I, Γ⟩) (hT : V b = some ⟨l, I, T⟩)
    (hleaf : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ X d →
      L d x ~ H d' Dinf.ne ⨾ y ⨾ g d' y ⨾ Dinf.pair y (g d' y) ∈ₚ T d)
    (hsub : ∀ d x y, d ~ d ∈ₚ I → x ~ y ∈ₚ X d → x ~ y ∈ₚ Γ d)
    (hΓT : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ Γ d → L d x ~ L d' y ∈ₚ T d)
    (hΓL : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ Γ d → x ~ L d' y ∈ₚ Γ d)
    (hTL : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ T d → x ~ L d' y ∈ₚ T d)
    (hs₁ : s₁.get i = Dinf.strictFam a) (hs₂ : s₂.get i = Dinf.strictFam a)
    (hl₁ : ℓ₁.get i = Dinf.strictFam p) (hl₂ : ℓ₂.get i = Dinf.strictFam p)
    (ht₁ : t₁.get i = Dinf.strictFam b) (ht₂ : t₂.get i = Dinf.strictFam b)
    (ag : Env.Agree i s₁ ℓ₁) (ag' : Env.Agree i ℓ₂ t₁) (agσ : Env.Agree i t₂ σ)
    (hF : ∀ d, d ~ d ∈ₚ I → Dinf.appNe (σ.get i) d ≠ ⊥)
    (hS : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ s₁ ∼ ⟦ Δ ∣ A ⟧ᵈ s₂ ∈[k] S)
    (hL : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ ℓ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ ℓ₂ ∈[k] R)
    (hC : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ t₁ ∼ ⟦ Δ ∣ A ⟧ᵈ t₂ ∈[k] C) :
    (A.VarPositive i → ∀ x y, x ~ y ∈ₚ S →
      Tm.normDen Δ L A i t₁ x ~ ⟦ Δ ∣ A ∣ i ⟧⁺ H s₂ σ g y ∈ₚ C) ∧
    (A.VarNegative i → ∀ z z', z ~ z' ∈ₚ C →
      Tm.extDen Δ L A i t₁ z ~ ⟦ Δ ∣ A ∣ i ⟧⁻ H s₂ σ g z' ∈ₚ S) := by
  induction A generalizing S R C with
  | app f c' _ _ =>
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · rcases Tm.app_varPolar (.inl hp) with ⟨rfl, habs, -⟩ | habs
      · obtain ⟨_, _, _, hX', hidx, rfl⟩ := Decode.strict_family hs₁ hs₂ hS
        obtain ⟨_, _, _, hΓ', hl, -⟩ := Decode.strict_family hl₁ hl₂ hL
        obtain ⟨_, _, _, hT', -, rfl⟩ := Decode.strict_family_left ht₁ hC
        cases hX.symm.trans hX'
        cases hΓ.symm.trans hΓ'
        cases hT.symm.trans hT'
        rw [← Tm.eval_varAbsent c' habs ag] at hl
        rw [Tm.eval_varAbsent c' habs ag'] at hl
        intro x y r
        have r' : x ~ y ∈ₚ X (⟦ Δ ∣ c' ⟧ᵈ t₁) := X.congr hl ▸ r
        simpa using hleaf _ _ x y (I.trans (I.symm hl) hidx) r'
      · obtain rfl := Decode.absent_eq _ habs ag hS hL
        obtain rfl := Decode.absent_eq _ habs ag' hL.symm hC
        intro x y r
        rw [(Tm.normDen_app_absent habs t₁ x).1, (Tm.mapDen_app_absent habs s₂ σ g y).1]
        exact r
    · rcases Tm.app_varPolar (.inr hn) with ⟨rfl, -, hneg⟩ | habs
      · exact absurd hn hneg
      · obtain rfl := Decode.absent_eq _ habs ag hS hL
        obtain rfl := Decode.absent_eq _ habs ag' hL.symm hC
        intro z z' r
        rw [(Tm.normDen_app_absent habs t₁ z).2, (Tm.mapDen_app_absent habs s₂ σ g z').2]
        exact r
  | pi τ υ ihτ ihυ =>
    obtain ⟨AS, FS, domS, codS, rfl⟩ := Decode.strict_pi_inv hS
    obtain ⟨AL, FL, domL, codL, rfl⟩ := Decode.strict_pi_inv hL
    obtain ⟨AC, FC, domC, codC, rfl⟩ := Decode.strict_pi_inv hC
    have iτ := ihτ hs₁ hs₂ hl₁ hl₂ ht₁ ht₂ ag ag' agσ hF domS domL domC
    have domL₂ := (Decode.trans domL.symm domL).cumul (max_self k).le
    have domC₁ := (Decode.trans domC domC.symm).cumul (max_self k).le
    have TS := Tm.decode_norm_self τ hW hT hTL ht₂ ht₁ domC.symm
    have GS := Tm.decode_norm_self τ hW hΓ hΓL hl₂ hl₂ domL₂
    have NT := Tm.decode_norm τ hW hΓ hT hΓT hΓL hTL hl₂ hl₂ ht₁ ht₁ ag' ag' domL₂ domC₁
    have MO := Tm.decode_mono τ hX hΓ hsub hs₁ hs₂ hl₁ ag domS domL
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain ⟨nτ, pυ⟩ := Tm.varPolarity_pi_le.mp hp
      have eqn := (Tm.normDen_agree (Δ := Δ) (L := L) τ (.inr nτ) ag').2
      intro x y r
      have main : ∀ e e', e ~ e' ∈ₚ AC →
          Tm.normDen Δ L υ i.succ (t₁ ∷ Tm.extDen Δ L τ i t₁ e)
            (Dinf.appNe x (Tm.extDen Δ L τ i t₁ e)) ~
          ⟦ Δ ∣ υ ∣ i.succ ⟧⁺ H (s₂ ∷ ⟦ Δ ∣ τ ∣ i ⟧⁻ H s₂ σ g e') (σ ∷ e') g
            (⟦ Δ ∣ τ ∣ i ⟧⁻ H s₂ σ g e' ⨾ Dinf.appNe y (⟦ Δ ∣ τ ∣ i ⟧⁻ H s₂ σ g e')) ∈ₚ FC e := by
        intro e e' re
        have ce := iτ.2 nτ e e' re
        have te : Tm.extDen Δ L τ i t₁ e ~ e' ∈ₚ AC := AC.symm (TS.2 nτ _ _ (AC.symm re))
        have le : Tm.extDen Δ L τ i t₁ e ~ Tm.extDen Δ L τ i t₁ e ∈ₚ AL := by
          simpa [eqn] using NT.2 nτ _ _ (AC.refl_left re)
        rw [Dinf.seq_of_ne_bot (domS.ne_bot hW ce).2, FC.congr (AC.trans re (AC.symm te))]
        exact (ihυ (by simpa using hs₁) (by simpa using hs₂) (by simpa using hl₁)
          (by simpa using hl₂) (by simpa using ht₁) (by simpa using ht₂) (ag.cons _) (ag'.cons _)
          (agσ.cons e') (by simpa using hF) (codS _ _ ce) (codL _ _ le) (codC _ _ te)).1
          pυ _ _ (r _ _ ce)
      have hne := (codC _ _ (domC.ne_mem hW)).ne_bot hW (main _ _ (domC.ne_mem hW))
      simp [Tm.normDen, Tm.mapDen,
        Dinf.seq_of_ne_bot (Tm.eval_ne_bot_transfer τ hW (.inr nτ) hT ht₂ agσ hF domC.symm),
        Dinf.seq_of_ne_bot hne.1, Dinf.seq_of_ne_bot hne.2]
      intro e e' re
      simpa using main e e' re
    · obtain ⟨pτ, nυ⟩ := Tm.varPolarity_pi_le.mp hn
      have eqn := (Tm.normDen_agree (Δ := Δ) (L := L) τ (.inl pτ) ag').1
      intro z z' rz
      have main : ∀ e e', e ~ e' ∈ₚ AS →
          Tm.extDen Δ L υ i.succ (t₁ ∷ Tm.normDen Δ L τ i t₁ e)
            (Dinf.appNe z (Tm.normDen Δ L τ i t₁ e)) ~
          ⟦ Δ ∣ υ ∣ i.succ ⟧⁻ H (s₂ ∷ e') (σ ∷ ⟦ Δ ∣ τ ∣ i ⟧⁺ H s₂ σ g e') g
            (⟦ Δ ∣ τ ∣ i ⟧⁺ H s₂ σ g e' ⨾ Dinf.appNe z' (⟦ Δ ∣ τ ∣ i ⟧⁺ H s₂ σ g e')) ∈ₚ FS e := by
        intro e e' re
        have nm := iτ.1 pτ e e' re
        have le : e ~ Tm.normDen Δ L τ i t₁ e ∈ₚ AL := by
          simpa [eqn] using GS.1 pτ _ _ (AL.refl_left (MO.1 pτ _ _ re))
        rw [Dinf.seq_of_ne_bot (domC.ne_bot hW nm).2]
        exact (ihυ (by simpa using hs₁) (by simpa using hs₂) (by simpa using hl₁)
          (by simpa using hl₂) (by simpa using ht₁) (by simpa using ht₂) (ag.cons e) (ag'.cons _)
          (agσ.cons _) (by simpa using hF) (codS _ _ re) (codL _ _ le) (codC _ _ nm)).2
          nυ _ _ (rz _ _ nm)
      have hne := (codS _ _ (domS.ne_mem hW)).ne_bot hW (main _ _ (domS.ne_mem hW))
      simp [Tm.extDen, Tm.comapDen,
        Dinf.seq_of_ne_bot domS.left_ne_bot.2, Dinf.seq_of_ne_bot hne.2]
      intro e e' re
      simpa using main e e' re
  | sigma τ υ ihτ ihυ =>
    obtain ⟨AS, FS, domS, codS, rfl⟩ := Decode.strict_sigma_inv hS
    obtain ⟨AL, FL, domL, codL, rfl⟩ := Decode.strict_sigma_inv hL
    obtain ⟨AC, FC, domC, codC, rfl⟩ := Decode.strict_sigma_inv hC
    have iτ := ihτ hs₁ hs₂ hl₁ hl₂ ht₁ ht₂ ag ag' agσ hF domS domL domC
    have domL₂ := (Decode.trans domL.symm domL).cumul (max_self k).le
    have domC₁ := (Decode.trans domC domC.symm).cumul (max_self k).le
    have TS := Tm.decode_norm_self τ hW hT hTL ht₂ ht₁ domC.symm
    have GS := Tm.decode_norm_self τ hW hΓ hΓL hl₂ hl₂ domL₂
    have NT := Tm.decode_norm τ hW hΓ hT hΓT hΓL hTL hl₂ hl₂ ht₁ ht₁ ag' ag' domL₂ domC₁
    have MO := Tm.decode_mono τ hX hΓ hsub hs₁ hs₂ hl₁ ag domS domL
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain ⟨pτ, pυ⟩ := Tm.varPolarity_sigma_le.mp hp
      have eqn := (Tm.normDen_agree (Δ := Δ) (L := L) τ (.inl pτ) ag').1
      intro x y r
      have nm := iτ.1 pτ _ _ r.1
      have le : Dinf.fstNe x ~ Tm.normDen Δ L τ i t₁ (Dinf.fstNe x) ∈ₚ AL := by
        simpa [eqn] using GS.1 pτ _ _ (AL.refl_left (MO.1 pτ _ _ r.1))
      have k₂ := (ihυ (by simpa using hs₁) (by simpa using hs₂) (by simpa using hl₁)
        (by simpa using hl₂) (by simpa using ht₁) (by simpa using ht₂) (ag.cons _) (ag'.cons _)
        (agσ.cons _) (by simpa using hF) (codS _ _ r.1) (codL _ _ le) (codC _ _ nm)).1 pυ _ _ r.2
      have hυ := Tm.eval_ne_bot_transfer υ hW (.inl pυ) hT (by simpa using ht₂) (agσ.cons Dinf.ne)
        (by simpa using hF) (codC _ _ (domC.ne_mem hW)).symm
      simp [Tm.normDen, Tm.mapDen, Dinf.seq_of_ne_bot hυ,
        Dinf.seq_of_ne_bot (domC.ne_bot hW nm).1, Dinf.seq_of_ne_bot (domC.ne_bot hW nm).2,
        Dinf.seq_of_ne_bot ((codC _ _ nm).ne_bot hW k₂).1,
        Dinf.seq_of_ne_bot ((codC _ _ nm).ne_bot hW k₂).2]
      constructor
      · simpa using nm
      · simpa using k₂
    · obtain ⟨nτ, nυ⟩ := Tm.varPolarity_sigma_le.mp hn
      have eqn := (Tm.normDen_agree (Δ := Δ) (L := L) τ (.inr nτ) ag').2
      intro z z' rz
      have ce := iτ.2 nτ _ _ rz.1
      have te : Tm.extDen Δ L τ i t₁ (Dinf.fstNe z) ~ Dinf.fstNe z' ∈ₚ AC :=
        AC.symm (TS.2 nτ _ _ (AC.symm rz.1))
      have le : Tm.extDen Δ L τ i t₁ (Dinf.fstNe z) ~ Tm.extDen Δ L τ i t₁ (Dinf.fstNe z) ∈ₚ AL := by
        simpa [eqn] using NT.2 nτ _ _ (AC.refl_left rz.1)
      have k₂ := (ihυ (by simpa using hs₁) (by simpa using hs₂) (by simpa using hl₁)
        (by simpa using hl₂) (by simpa using ht₁) (by simpa using ht₂) (ag.cons _) (ag'.cons _)
        (agσ.cons _) (by simpa using hF) (codS _ _ ce) (codL _ _ le) (codC _ _ te)).2 nυ _ _
        (FC.congr (AC.trans rz.1 (AC.symm te)) ▸ rz.2)
      simp [Tm.extDen, Tm.comapDen,
        Dinf.seq_of_ne_bot (codS _ _ (domS.ne_mem hW)).left_ne_bot.2,
        Dinf.seq_of_ne_bot (domS.ne_bot hW ce).2, Dinf.seq_of_ne_bot ((codS _ _ ce).ne_bot hW k₂).2]
      constructor
      · simpa using ce
      · simpa using k₂
  | lam => exact (Decode.strict_lam hS).elim
  | pair => exact (Decode.strict_pair hS).elim
  | var x =>
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · have habs := Tm.varAbsent_of_var (.inl hp)
      obtain rfl := Decode.absent_eq _ habs ag hS hL
      obtain rfl := Decode.absent_eq _ habs ag' hL.symm hC
      exact fun _ _ r => by simpa using r
    · have habs := Tm.varAbsent_of_var (.inr hn)
      obtain rfl := Decode.absent_eq _ habs ag hS hL
      obtain rfl := Decode.absent_eq _ habs ag' hL.symm hC
      exact fun _ _ r => by simpa using r
  | top | star | u =>
    obtain rfl := Decode.absent_eq _ (by simp [Tm.VarAbsent]) ag hS hL
    obtain rfl := Decode.absent_eq _ (by simp [Tm.VarAbsent]) ag' hL.symm hC
    exact ⟨fun _ _ _ r => by simpa using r, fun _ _ _ r => by simpa using r⟩
  | fst | snd | id | «refl» | j | topElim | mu | ctor | elim =>
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · have habs := Tm.varAbsent_of_rigid rfl (.inl hp)
      obtain rfl := Decode.absent_eq _ habs ag hS hL
      obtain rfl := Decode.absent_eq _ habs ag' hL.symm hC
      exact fun _ _ r => by simpa using r
    · have habs := Tm.varAbsent_of_rigid rfl (.inr hn)
      obtain rfl := Decode.absent_eq _ habs ag hS hL
      obtain rfl := Decode.absent_eq _ habs ag' hL.symm hC
      exact fun _ _ r => by simpa using r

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
      simp [f₁.right, f₂.right]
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
  | top | star | u =>
    exact Tm.decode_absent_extend _ (by simp [Tm.VarAbsent]) hbdd hag₁₂ hM hle hag hkK
      e₁.agree e₂.agree f₁.agree f₂.agree h₁ h₂
  | fst | snd | id | «refl» | j | topElim | mu | ctor | elim =>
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
    (ρ : Bool → ValEnv n) (Pc : Bool → Tm k (n + 2)) : Prop where
  wf : ⊢ Δ
  sound : Δ.Sound (Fin.castLE hk c) (le_of_lt (Fin.castLE hk c).isLt)
  adm : Δ.Admissible k W
  models : ∀ a b, Δ ⊨[W] ρ a ≡ ρ b ∶ Γ
  motive : Δ ∣ Γ ∷ (Δ.prefix hk)[c].indexTy ∷ μ c # 0 ⊨[W] P ≡ P ∶ 𝓤 ℓ
  motiveC : ∀ a, Δ ∣ Γ ∷ (Δ.prefix hk)[c].indexTy ∷ μ c # 0 ⊨[W] Pc a ≡ P ∶ 𝓤 ℓ
  methods : ∀ a b j, Δ ∣ Γ ∷ (Δ.prefix hk)[c].indexTy ∷
    ((Δ.prefix hk)[c].body j [/ ⇡ ((Δ.prefix hk)[c].total P) , # 0 ]) ⊨[W]
    e a j ≡ e b j ∶ (Δ.prefix hk)[c].methodTy j P

namespace Sig.ElimData

variable {Δ : Sig s} {hk : k ≤ s} {c : Fin k} {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)}

public theorem index (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ Pc) :
    ⊨[W] Sig.indexVal Δ (Fin.castLE hk c) ∼ Sig.indexVal Δ (Fin.castLE hk c)
      ∈[Δ[Fin.castLE hk c].level] Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) :=
  h.sound.index h.wf h.adm c.isLt

theorem idx_ne_bot (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ Pc)
    (r : i ~ i' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) : i ≠ ⊥ ∧ i' ≠ ⊥ :=
  h.index.ne_bot h.adm.good r

theorem ne_idx (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ Pc) :
    Dinf.ne ~ Dinf.ne ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) :=
  h.index.ne_mem h.adm.good

theorem index_dec (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ Pc) (a b : Bool) :
    ⊨[W] ⟦ Δ ∣ (Δ.prefix hk)[c].indexTy ⟧ᵈ (ρ a) ∼ ⟦ Δ ∣ (Δ.prefix hk)[c].indexTy ⟧ᵈ (ρ b)
      ∈[Δ[Fin.castLE hk c].level] Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) := by
  simpa [Sig.eval_indexTy] using h.index

theorem mu_dec (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ Pc) (a b : Bool)
    (r : i ~ i' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) :
    ⊨[W] ⟦ Δ ∣ μ c # 0 ⟧ᵈ (ρ a ∷ i) ∼ ⟦ Δ ∣ μ c # 0 ⟧ᵈ (ρ b ∷ i') ∈[Δ[Fin.castLE hk c].level]
      Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) i := by
  simp [Env.get_cons_zero]
  exact DecodeAt.seq_both (h.idx_ne_bot r)
    (Decode.mu (h.adm.fixed (Fin.castLE hk c) c.isLt) le_rfl r)

public theorem motive_dec (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ Pc) (a b : Bool)
    (r : i ~ i' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (x : v ~ v' ∈ₚ Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) i) :
    ∃ R, ⊨[W] ⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ i ∷ v) ∼ ⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ i' ∷ v') ∈[ℓ] R := by
  exact (h.motive.types (((h.models a b).cons (h.index_dec a b) r).cons (h.mu_dec a b r) x)).1

public theorem total (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ Pc) (a b : Bool)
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
  · have ha := hne a
    have hb := hne b
    simp [Decl.total, Sig.decl_code] at ha hb dS ⊢
    simpa [ha, hb, Dinf.appNe_seq, (h.index_dec a b).left_ne_bot.1,
      (h.index_dec a b).left_ne_bot.2, Dinf.appNe_lam] using dS
  obtain ⟨R, d⟩ := h.motive_dec a b r rx
  rw [Decode.per_eq d, ← hF x y _ _ rx d]
  constructor
  · rintro ⟨-, hb⟩
    simpa using hb
  · intro hb
    constructor
    · simpa using rx
    · simpa using hb

theorem decodes (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ Pc) :
    Decodes W (Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
      (Dinf.appNe (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ false)))
      (Dinf.appNe (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ false))) := by
  intro _ _ r
  obtain ⟨_, d, -⟩ := h.total false false r
  exact ⟨_, _, d⟩

public noncomputable def tot (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ Pc) :
    Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) →ₚ PER D∞ :=
  h.decodes.fam

public theorem tot_dec (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ Pc) (a b : Bool)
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

public theorem tot_fib (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ Pc) (a b : Bool)
    (r : d ~ d' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (hx : x ~ y ∈ₚ Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) d) :
    Dinf.pair x p ~ Dinf.pair y q ∈ₚ h.tot d ↔
      p ~ q ∈ₚ Decode.per W (⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ d ∷ x)) (⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ d' ∷ y)) := by
  obtain ⟨R, e, hR⟩ := h.total a b r
  rw [Decode.left_eq (h.tot_dec a b r) e]
  exact hR x y p q hx

theorem tot_good (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ Pc) : GoodFam h.tot := fun _ hd =>
  (h.tot_dec false false hd).good h.adm.good

public theorem tot_leaf (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ Pc)
    (rd : d ~ d₁ ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (hy : x ~ y ∈ₚ h.tot d) (r : D∞ →ₛ D∞ →ₛ D∞) (d' : D∞) : Dinf.graphLeafNe r d' y = y := by
  obtain ⟨F, dd, hF⟩ := h.total false false (PER.refl_left _ rd)
  have hy' := hy
  rw [tot, Decodes.fib_eq h.decodes (PER.refl_left _ rd) dd] at hy'
  have hf := (Sig.fix_good Δ _ _ d (PER.refl_left _ rd)).2 _ _ (PER.symm _ hy'.1)
  rcases Dinf.tagOf_of_fstNe (t := (Dinf.fstNe y).tagOf.getD .ne)
    (by cases ht : (Dinf.fstNe y).tagOf <;> simp_all [← Dinf.eq_bot_iff_tagOf])
    with hp | rfl | ⟨c', k', hi⟩
  · exact Dinf.graphLeafNe_of_pair hp r d'
  · exact Dinf.graphLeafNe_ne r d'
  · exfalso
    have hy1 : Dinf.fstNe y = y := Dinf.fstNe_of_tagOf_inj hi
    have hs : Dinf.sndNe y = ⊥ := Dinf.sndNe_of_tagOf hi (by simp) (by simp)
    have xy : Dinf.fstNe x ~ y ∈ₚ Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) d :=
      hy1 ▸ hy'.1
    have ry := PER.refl_right _ xy
    have r₂ := PER.refl_right _ hy'.2
    rw [hs, F.congr xy] at r₂
    have hp := (hF y y ⊥ ⊥ ry).mp ⟨by simpa using ry, by simpa using r₂⟩
    exact Decode.per_ne_bot h.adm.good hp rfl

@[expose]
public noncomputable def pred (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ Pc) :
    Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) →ₚ PER D∞ :=
  Sig.recFam (Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) W false
    (fun a i v => ⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ i ∷ v)) (fun a i v => Sig.recVal Δ hk c (Pc a) (e a) (ρ a) i v)
    fun a b _ _ _ _ r x => have ⟨R, d⟩ := h.motive_dec a b r x; ⟨ℓ, R, d⟩

public theorem pred_good (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ Pc) : GoodFam h.pred :=
  Sig.recFam_good h.adm.good (Sig.fix_good _ _ _) fun _ _ => Sig.recVal_ne ..

theorem body_stand_in (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ Pc) (j : Fin (Δ (Fin.castLE hk c)).arity)
    (Z : Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) →ₚ PER D∞) (gZ : GoodFam Z)
    (fresh : W.Fresh (Fin.castLE hk c) a') (ha : (Fin.castLE hk c).val ≤ a')
    (rd : d ~ d' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) :
    ∃ R, ⊨[(Δ.stage (Fin.castLE hk c) W).set a' Δ[Fin.castLE hk c].level _ Z]
      Sig.bodyVal Δ (Fin.castLE hk c) j (Dinf.strictFam a') d ∼
      Sig.bodyVal Δ (Fin.castLE hk c) j (Dinf.strictFam a') d' ∈[Δ[Fin.castLE hk c].level] R :=
  h.sound.body_set h.wf h.adm c.isLt j Z gZ fresh ha rd

public theorem arg_dec (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ Pc) (j : Fin (Δ (Fin.castLE hk c)).arity)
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

theorem arg_models (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ Pc) (j : Fin (Δ.prefix hk)[c].arity) (a b : Bool)
    (r : i ~ i' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (x : v ~ v' ∈ₚ Decode.per W
      (Sig.bodyVal Δ (Fin.castLE hk c) j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ a)) i)
      (Sig.bodyVal Δ (Fin.castLE hk c) j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ b)) i')) :
    Δ ⊨[W] ρ a ∷ i ∷ v ≡ ρ b ∷ i' ∷ v' ∶ Γ ∷ (Δ.prefix hk)[c].indexTy ∷
      ((Δ.prefix hk)[c].body j [/ ⇡ ((Δ.prefix hk)[c].total P) , # 0 ]) := by
  refine ((h.models a b).cons (h.index_dec a b) r).cons (k := max Δ[Fin.castLE hk c].level ℓ) ?_ x
  rw [Sig.eval_argTotal, Sig.eval_argTotal]
  exact h.arg_dec j a b r

public theorem models_ne (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ Pc) (a b : Bool) :
    Δ ⊨[W] ρ a ∷ Dinf.ne ∷ Dinf.ne ≡ ρ b ∷ Dinf.ne ∷ Dinf.ne
      ∶ Γ ∷ (Δ.prefix hk)[c].indexTy ∷ μ c # 0 :=
  ((h.models a b).cons (h.index_dec a b) h.ne_idx).cons (h.mu_dec a b h.ne_idx)
    ((Sig.fix_good Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) _ h.ne_idx).1)

public theorem totalC_def (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ Pc) (g : Bool)
    (rd : d ~ d ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) :
    Dinf.appNe (Dinf.totalVal c (Sig.indexVal Δ (Fin.castLE hk c)) (Sig.motiveFn Δ (Pc g) (ρ g)))
      d ≠ ⊥ := by
  obtain ⟨⟨_, d₁⟩, -⟩ := (h.motiveC g).types (((h.models g g).cons (h.index_dec g g) rd).cons
    (h.mu_dec g g rd) ((Sig.fix_good _ _ _ d rd).1))
  obtain ⟨⟨_, d₀⟩, -⟩ := (h.motiveC g).types (h.models_ne g g)
  simp [Dinf.totalVal, Dinf.sigmaAt, Sig.motiveFn, Dinf.appNe_lam,
    Dinf.seq_of_ne_bot h.index.left_ne_bot.1, Dinf.seq_of_ne_bot (h.idx_ne_bot rd).1,
    Dinf.seq_of_ne_bot d₁.left_ne_bot.1, Dinf.seq_of_ne_bot d₀.left_ne_bot.1]

public theorem methods_def (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ Pc) (a : Bool) :
    Sig.methodsVal Δ hk c (Pc a) (e a) (ρ a) ≠ ⊥ := by
  obtain ⟨⟨_, dP⟩, -⟩ := (h.motiveC a).types (h.models_ne a a)
  rw [Sig.methodsVal, Dinf.methodsTest, ScottContinuousF.mk_lam_apply,
    Dinf.seq_of_ne_bot (Decode.left_ne_bot dP).1,
    Dinf.seqFin_of_ne_bot fun j => ((h.methods a a j).ne_bot h.adm.good (h.arg_models j a a h.ne_idx
      ((h.arg_dec j a a h.ne_idx).ne_mem h.adm.good))).1]
  simp

public theorem recFn_eq (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ Pc) (a : Bool) (d x : D∞) :
    Sig.recFn Δ hk c (Pc a) (e a) (ρ a) d x = d ⨾ x ⨾ Sig.recVal Δ hk c (Pc a) (e a) (ρ a) d x := by
  rw [Sig.recFn_apply, Dinf.seq_of_ne_bot h.index.left_ne_bot.1, Dinf.seq_of_ne_bot (h.methods_def a)]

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

public theorem closed (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ Pc) :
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
  set L := Dinf.graphLeafNe (Sig.recFn Δ hk c (Pc false) (e false) (ρ false))
  set M := Sig.mixFam T L
  have hS : S.Good := hW.good.stage Δ c₀
  have gG : GoodFam G := h.pred_good
  have gT : GoodFam T := h.tot_good
  have gM : GoodFam M := Sig.mixFam_good gT (fun d => Dinf.graphLeafNe_ne _ d)
    (fun d => Dinf.graphLeafNe_bot _ d)
  have fixG : ∀ d x y, x ~ y ∈ₚ G d → x ~ y ∈ₚ Sig.fix Δ c₀ S d :=
    fun _ _ _ g => (show _ ∧ _ from g).1
  have recDef : ∀ g d x y, d ~ d ∈ₚ I → x ~ y ∈ₚ G d →
      Sig.recVal Δ hk c (Pc g) (e g) (ρ g) d x ≠ ⊥ := fun g d x y rd xy =>
    Decode.per_ne_bot hW.good ((show _ ∧ _ from xy).2 g g d d rd rd)
  have recEq : ∀ g d x y, d ~ d ∈ₚ I → x ~ y ∈ₚ G d →
      Sig.recFn Δ hk c (Pc g) (e g) (ρ g) d x = Sig.recVal Δ hk c (Pc g) (e g) (ρ g) d x := fun g d x y rd xy => by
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
      x ~ y ⨾ Sig.recFn Δ hk c (Pc g) (e g) (ρ g) d' y ⨾ Dinf.pair y (Sig.recFn Δ hk c (Pc g) (e g) (ρ g) d' y)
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
      simp [L, Dinf.graphLeafNe_ne, Dinf.graphLeafNe_pair,
        show T d = SigmaRel Dinf.fstNe Dinf.sndNe _ F from Decodes.fib_eq h.decodes (I.refl_left rd) dd]
      constructor
      · simpa using (show _ ∧ _ from hp).1
      · simpa using (show _ ∧ _ from hp).2
    · have yG : Dinf.inj c₀ kk v' ~ Dinf.inj c₀ kk v' ∈ₚ G d' := G.congr rd ▸ PER.refl_right _ xy
      rw [recEq g d' _ _ (I.refl_right rd) yG,
        Dinf.seq_of_ne_bot (by simp), Dinf.seq_of_ne_bot (recDef g d' _ _ (I.refl_right rd) yG)]
      simp [L, Dinf.graphLeafNe_pair, Dinf.graphLeafNe_inj]
      rw [recEq false d₀ _ _ (I.refl_right h₀) (G.congr h₀ ▸ PER.refl_left _ xy), T.congr h₀]
      exact (h.tot_fib false g (I.trans (I.symm h₀) rd) ((Sig.fix Δ c₀ S).congr h₀ ▸ xF)).2
        ((show _ ∧ _ from xy).2 false g d₀ d' h₀ rd)
  have hIv : Sig.indexVal Δ c₀ ⨾ Dinf.strictFam c₀ = Dinf.strictFam c₀ :=
    Dinf.seq_of_ne_bot h.index.left_ne_bot.1 _
  have ec₀ : Fin.castLE hk c = c₀ := rfl
  have ec : ((c : ℕ)) = (c₀ : ℕ) := rfl
  have hFt : ∀ g : Bool, ∀ d, d ~ d ∈ₚ I →
      Dinf.appNe (Dinf.totalVal c₀ (Sig.indexVal Δ c₀) (Sig.motiveFn Δ P (ρ g))) d ≠ ⊥ := by
    intro g d rd
    obtain ⟨_, dd, -⟩ := h.total g g rd
    rw [Sig.eval_total] at dd
    exact dd.left_ne_bot.1
  have hFc : ∀ g : Bool, ∀ d, d ~ d ∈ₚ I →
      Dinf.appNe (Dinf.totalVal c₀ (Sig.indexVal Δ c₀) (Sig.motiveFn Δ (Pc g) (ρ g))) d ≠ ⊥ :=
    fun g _ rd => h.totalC_def g rd
  have hgDef : ∀ g : Bool, ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ G d →
      Sig.recFn Δ hk c (Pc g) (e g) (ρ g) d x ≠ ⊥ := fun g d d' x y rd xy => by
    rw [recEq g d x y (I.refl_left rd) xy]
    exact recDef g d x y (I.refl_left rd) xy
  have Lw : ∀ d y z : D∞, L d (y ⨾ z ⨾ Dinf.pair y z) = y ⨾ z ⨾ Dinf.pair y z := by
    intro d y z
    by_cases hy : y = ⊥
    · simp [hy, L]
    by_cases hz : z = ⊥
    · simp [hz, L]
    simp [Dinf.seq_of_ne_bot hy, Dinf.seq_of_ne_bot hz, L]
  have hfixG : ∀ d x y, d ~ d ∈ₚ I → x ~ y ∈ₚ G d → Dinf.fstNe x = x := by
    intro d x y rd xy
    rcases Sig.fix_cases (fixG _ _ _ xy) with ⟨rfl, -⟩ | ⟨kk, v, v', rfl, -⟩
    · simp
    · exact Dinf.fstNe_of_tagOf_inj (Dinf.tagOf_inj _ _ _)
  have hsub : ∀ d x y, d ~ d ∈ₚ I → x ~ y ∈ₚ G d → x ~ y ∈ₚ M d := by
    intro d x y rd xy d₀ d₁ h₀ h₁
    have xF := fixG _ _ _ xy
    rcases Sig.fix_cases xF with ⟨rfl, rfl⟩ | ⟨kk, v, v', rfl, rfl⟩
    · simpa [L] using (gT d rd).1
    · have x₀ : Dinf.inj c₀ kk v ~ Dinf.inj c₀ kk v ∈ₚ G d₀ := G.congr h₀ ▸ PER.refl_left _ xy
      have y₁ : Dinf.inj c₀ kk v' ~ Dinf.inj c₀ kk v' ∈ₚ G d₁ := G.congr h₁ ▸ PER.refl_right _ xy
      simp [L, Dinf.graphLeafNe_inj]
      rw [recEq false d₀ _ _ (I.refl_right h₀) x₀, recEq false d₁ _ _ (I.refl_right h₁) y₁, T.congr h₀]
      exact (h.tot_fib false false (I.trans (I.symm h₀) h₁) ((Sig.fix Δ c₀ S).congr h₀ ▸ xF)).2
        ((show _ ∧ _ from xy).2 false false d₀ d₁ h₀ h₁)
  have hHc : ∀ g : Bool, ∀ d, d ~ d ∈ₚ I → Sig.motiveCall Δ c₀ (Pc g) (ρ g) d Dinf.ne ≠ ⊥ :=
    fun g d rd => Dinf.callNe_motiveVal_ne_bot (hFc g d rd)
  have hleafT : ∀ g : Bool, ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ G d →
      L d x ~ Sig.motiveCall Δ c₀ (Pc g) (ρ g) d' Dinf.ne ⨾ y ⨾ Sig.recFn Δ hk c (Pc g) (e g) (ρ g) d' y ⨾
        Dinf.pair y (Sig.recFn Δ hk c (Pc g) (e g) (ρ g) d' y) ∈ₚ T d := by
    intro g d d' x y rd xy
    rw [Dinf.seq_of_ne_bot (hHc g d' (I.refl_right rd))]
    simpa [Lw] using leaf g d d' x y rd xy d d (I.refl_left rd) (I.refl_left rd)
  have hleafP : ∀ g : Bool, ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ G d →
      x ~ Sig.motiveCall Δ c₀ (Pc g) (ρ g) d' Dinf.ne ⨾ y ⨾ Sig.recFn Δ hk c (Pc g) (e g) (ρ g) d' y ⨾
        Dinf.pair y (Sig.recFn Δ hk c (Pc g) (e g) (ρ g) d' y) ∈ₚ Sig.projFam G d := by
    intro g d d' x y rd xy
    rw [Dinf.seq_of_ne_bot (hHc g d' (I.refl_right rd))]
    have yG : y ~ y ∈ₚ G d' := G.congr rd ▸ PER.refl_right _ xy
    show Dinf.fstNe x ~ Dinf.fstNe _ ∈ₚ G d
    rw [hfixG d x y (I.refl_left rd) xy, Dinf.seq_of_ne_bot ((gG d (I.refl_left rd)).2 _ _
      (PER.refl_right _ xy)), Dinf.seq_of_ne_bot (hgDef g d' d' y y (I.refl_right rd) yG),
      Dinf.fstNe_pair]
    exact xy
  have hΓT : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ M d → L d x ~ L d' y ∈ₚ T d :=
    fun d d' x y rd xy => xy d d' (I.refl_left rd) rd
  have hΓL : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ M d → x ~ L d' y ∈ₚ M d :=
    fun d d' x y rd xy d₀ d₁ h₀ h₁ => by rw [Dinf.graphLeafNe_idem]; exact xy d₀ d' h₀ rd
  have hTL : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ T d → x ~ L d' y ∈ₚ T d :=
    fun d d' x y rd xy => by rw [h.tot_leaf rd xy]; exact xy
  have fP : W.Fresh c₀ (max N s + 3) := .inr ⟨by omega, hN _ (by omega)⟩
  obtain ⟨_, dT₀⟩ := h.body_stand_in j T gT fT (by omega) (I.refl_left i₀₁)
  obtain ⟨_, dG₁⟩ := h.body_stand_in j G gG fG le_rfl (I.refl_right i₀₁)
  obtain ⟨_, dP₀⟩ := h.body_stand_in j _ (Sig.projFam_good gG) fP (by omega) (I.refl_left i₀₁)
  obtain ⟨_, dP₁⟩ := h.body_stand_in j _ (Sig.projFam_good gG) fP (by omega) (I.refl_right i₀₁)
  obtain rfl := Decode.left_eq dT dT₀
  have nG := Δ.stage_none fG
  have nM := Δ.stage_none fM
  have nT := Δ.stage_none fT
  have n₁ : c₀.val ≠ max N s := by omega
  have n₂ : c₀.val ≠ max N s + 1 := by omega
  have n₃ : max N s ≠ max N s + 1 := by omega
  set V := ((S.set c₀ lv I G).set (max N s) lv I M).set (max N s + 1) lv I T
  have hV : V.Good := ((hS.set gG _ _).set gM _ _).set gT _ _
  have hVG : V c₀ = some ⟨lv, I, G⟩ := by simp [V, World.set_apply, n₁, n₂]
  have hVM : V (max N s) = some ⟨lv, I, M⟩ := by simp [V, World.set_apply]
  have hVT : V (max N s + 1) = some ⟨lv, I, T⟩ := by simp [V, World.set_apply]
  have nV₁ : ((S.set c₀ lv I G).set (max N s) lv I M) (max N s + 1) = none := by
    simp [World.set_apply, Ne.symm n₂]
    exact nT
  have lG : ∀ {u v R}, (⊨[S.set c₀ lv I G] u ∼ v ∈[lv] R) → ⊨[V] u ∼ v ∈[lv] R :=
    fun d => Decode.set nV₁ le_rfl I T (Decode.set_left nM n₁ d)
  have lM : ∀ {u v R}, (⊨[S.set (max N s) lv I M] u ∼ v ∈[lv] R) → ⊨[V] u ∼ v ∈[lv] R :=
    fun d => Decode.set nV₁ le_rfl I T (Decode.set_right nG n₁ d)
  have lT : ∀ {u v R}, (⊨[S.set (max N s + 1) lv I T] u ∼ v ∈[lv] R) → ⊨[V] u ∼ v ∈[lv] R :=
    fun d => Decode.set_right (by simp [World.set_apply, Ne.symm n₁]; exact nM) n₃
      (Decode.set_right nG n₂ d)
  have gr := fun (g : Bool) {i₂ : D∞} {v w : D∞} {R₁ R₂ : PER D∞}
      (d₁ : ⊨[S.set c₀ lv I G] Sig.bodyVal Δ c₀ j (Dinf.strictFam c₀) i₀ ∼
        Sig.bodyVal Δ c₀ j (Dinf.strictFam c₀) i₂ ∈[lv] R₁)
      (d₃ : ⊨[S.set (max N s + 1) lv I T] Sig.bodyVal Δ c₀ j (Dinf.strictFam (max N s + 1)) i₀ ∼
        Sig.bodyVal Δ c₀ j (Dinf.strictFam (max N s + 1)) i₂ ∈[lv] R₂) (rvw : v ~ w ∈ₚ R₁) =>
    (Tm.decode_graph_tot (g := Sig.recFn Δ hk c (Pc g) (e g) (ρ g)) (L := L) (i := 1)
      (s₁ := ∅ ∷ Dinf.strictFam c₀ ∷ i₀) (s₂ := ∅ ∷ Dinf.strictFam c₀ ∷ i₂)
      (ℓ₁ := ∅ ∷ Dinf.strictFam (max N s) ∷ i₀) (ℓ₂ := ∅ ∷ Dinf.strictFam (max N s) ∷ i₀)
      (t₁ := ∅ ∷ Dinf.strictFam (max N s + 1) ∷ i₀) (t₂ := ∅ ∷ Dinf.strictFam (max N s + 1) ∷ i₂)
      (σ := ∅ ∷ Dinf.totalVal c₀ (Sig.indexVal Δ c₀) (Sig.motiveFn Δ (Pc g) (ρ g)) ∷ i₂)
      _ hV hVG hVM hVT (hleafT g) hsub hΓT hΓL hTL rfl rfl rfl rfl rfl rfl (by simp) (by simp)
      (by simp) (by simpa using hFc g) (lG d₁) (lM dM₀) (lT d₃)).1 pos v w rvw
  have norm := RT.trans (RT.symm (gr a dG₀ dT₀ (RG.refl_left mG))) (gr b dG dT mG)
  have dTot : ⊨[W] Δ.bodyVal c₀ j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ a)) i₀ ∼
      Δ.bodyVal c₀ j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ b)) i₁ ∈[max lv ℓ] RT :=
    Tm.decode_transfer_set _ (.inl pos) hW.good (Δ.stage_none fT) (Δ.stage_none fT')
      (by omega) (Δ.stage_le c₀ W) (Δ.stage_agree hW.levels c₀) (le_max_left lv ℓ)
      (fun _ _ rd => (h.idx_ne_bot rd).1) (fun _ _ rd => h.tot_dec a b rd) dT dT'
  obtain ⟨_, _, dm, xm⟩ := h.methods a b j _ _ (h.arg_models j a b i₀₁ (Decode.per_eq dTot ▸ norm))
  rw [Sig.eval_methodTy Δ hk c j P (ρ a), Sig.eval_methodTy Δ hk c j P (ρ b)] at dm
  have hSG : (S.set c₀ lv I G).Good := hS.set gG _ _
  have np : c₀.val ≠ max N s + 3 := by omega
  have cm₁ := Tm.comap_map_set (H' := Sig.motiveCall Δ c₀ P (ρ a)) (g' := Dinf.callNe Dinf.star) _ hS gG nG (Δ.stage_none fP) np hfixG
    (hleafP a) (hFc a) (hFt a) pos dG₀ dP₀ (RG.refl_left mG)
  have cm₂ := Tm.comap_map_set (H' := Sig.motiveCall Δ c₀ P (ρ b)) (g' := Dinf.callNe Dinf.star) _ hS gG nG (Δ.stage_none fP) np hfixG
    (hleafP b) (hFc b) (hFt b) pos dG₁ dP₁
    ((Decode.right_eq dG dG₁) ▸ RG.refl_right mG)
  rw [← Decode.right_eq dG dG₁] at cm₂
  have fixIn : ∀ {z z'}, z ~ z' ∈ₚ RG → Dinf.inj c₀ j z ~ Dinf.inj c₀ j z' ∈ₚ Sig.fix Δ c₀ S i₀ := by
    intro z z' hz
    obtain ⟨RB, dB, mB⟩ := Sig.read_fix hΔ ih hW hc gG fixG j i₀₁ i₀₁ i₀₁
      (by rw [Decode.per_eq dG]; exact hz)
    exact Sig.fix_intro hΔ ih hW hc j i₀₁ dB mB
  have t₃ := fixIn mG
  have t₁ := PER.trans _ (PER.symm _ (fixIn cm₁)) t₃
  have t₂ := PER.trans _ (PER.symm _ (fixIn cm₂)) (PER.symm _ t₃)
  simp [ec₀, ec, hIv, Dinf.seq_of_ne_bot (h.idx_ne_bot i₀₁).1,
    Dinf.seq_of_ne_bot (h.idx_ne_bot i₀₁).2] at dm
  rw [Dinf.seq_of_ne_bot (dG.ne_bot hSG cm₁).2, Dinf.seq_of_ne_bot (dG.ne_bot hSG cm₂).2] at dm
  obtain ⟨_, dP₀'⟩ := h.motive_dec a b i₀₁
    (PER.trans _ t₁ (PER.trans _ (PER.symm _ t₃) (PER.symm _ t₂)))
  obtain ⟨_, dP₁'⟩ := h.motive_dec a b i₀₁ t₁
  obtain ⟨_, dP₃'⟩ := h.motive_dec a b i₀₁ t₃
  beta_reduce
  rw [Sig.recVal_fix Δ hk c (e a) (ρ a) j i₀ u, Sig.recVal_fix Δ hk c (e b) (ρ b) j i₁ u']
  simp [ec₀, ec, hIv]
  rw [← Decode.per_right dP₁' dP₃', ← Decode.per_left dP₀' dP₁',
    Decode.per_eq dP₀', Decode.left_eq dP₀' dm]
  exact xm

public theorem induction (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ Pc)
    (r : i ~ i' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (x : v ~ v' ∈ₚ Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) i) (a b : Bool) :
    Sig.recVal Δ hk c (Pc a) (e a) (ρ a) i v ~ Sig.recVal Δ hk c (Pc b) (e b) (ρ b) i' v' ∈ₚ
      Decode.per W (⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ i ∷ v)) (⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ i' ∷ v')) :=
  (show _ ∧ _ from Sig.fix_le _ _ _ h.pred_good h.closed i x).2 a b i i' (PER.refl_left _ r) r

end Sig.ElimData

public theorem Sig.ElimData.ofPair {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e₁ e₂ : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (hΔ : ⊢ Δ)
    (ih : Δ.Sound (Fin.castLE hk c) (le_of_lt (Fin.castLE hk c).isLt))
    (hW : Δ.Admissible k W) (hρ : Δ ⊨[W] ρ₁ ≡ ρ₂ ∶ Γ)
    (vP : Δ ∣ Γ ∷ (Δ.prefix hk)[c].indexTy ∷ μ c # 0 ⊨[W] P ≡ P ∶ 𝓤 ℓ)
    (vP₂ : Δ ∣ Γ ∷ (Δ.prefix hk)[c].indexTy ∷ μ c # 0 ⊨[W] P₂ ≡ P ∶ 𝓤 ℓ)
    (ve : ∀ j, Δ ∣ Γ ∷ (Δ.prefix hk)[c].indexTy ∷
      ((Δ.prefix hk)[c].body j [/ ⇡ ((Δ.prefix hk)[c].total P) , # 0 ]) ⊨[W]
      e₁ j ≡ e₂ j ∶ (Δ.prefix hk)[c].methodTy j P) :
    Δ.ElimData hk c Γ P ℓ (fun a => cond a e₂ e₁) W (fun a => cond a ρ₂ ρ₁) (fun a => cond a P₂ P) where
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
  motiveC a := by
    cases a
    · exact vP
    · exact vP₂
  methods a b j := by
    cases a <;> cases b
    · exact (ve j).trans (ve j).symm
    · exact ve j
    · exact (ve j).symm
    · exact (ve j).symm.trans (ve j)

@[expose]
public def Sig.etaMethods (Δ : Sig s) (hk : k ≤ s) (c : Fin k) :
    Fin (Δ.prefix hk)[c].arity → Tm k (n + 2) :=
  fun κ => Tm.ctor c κ (# 1) ((Δ.prefix hk)[c].down κ (μ c # 1) # 1 # 0)

public theorem Sig.eval_etaMethods (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (κ : Fin (Δ.prefix hk)[c].arity) (ρ : ValEnv n) (d v : D∞) :
    ⟦ Δ ∣ Sig.etaMethods Δ hk c κ ⟧ᵈ (ρ ∷ d ∷ v) = d ⨾
      ⟦ Δ ∣ (Δ (Fin.castLE hk c)).body κ ∣ 1 ⟧⁻ (Dinf.callNe (Dinf.motiveVal c (Sig.indexVal Δ (Fin.castLE hk c)) (ƛₛ i _ ↦ i ⨾ Dinf.mu c i)))
          (∅ ∷ (Sig.indexVal Δ (Fin.castLE hk c) ⨾ Dinf.strictFam c) ∷ d)
          (∅ ∷ Dinf.totalVal c (Sig.indexVal Δ (Fin.castLE hk c)) (ƛₛ i _ ↦ i ⨾ Dinf.mu c i) ∷ d)
          (Dinf.callNe Dinf.star) v ⨾
        Dinf.inj c κ (⟦ Δ ∣ (Δ (Fin.castLE hk c)).body κ ∣ 1 ⟧⁻ (Dinf.callNe (Dinf.motiveVal c (Sig.indexVal Δ (Fin.castLE hk c)) (ƛₛ i _ ↦ i ⨾ Dinf.mu c i)))
          (∅ ∷ (Sig.indexVal Δ (Fin.castLE hk c) ⨾ Dinf.strictFam c) ∷ d)
          (∅ ∷ Dinf.totalVal c (Sig.indexVal Δ (Fin.castLE hk c)) (ƛₛ i _ ↦ i ⨾ Dinf.mu c i) ∷ d)
          (Dinf.callNe Dinf.star) v) := by
  simp [Sig.etaMethods, Sig.eval_down, Sig.motiveCall, Sig.motiveFn_mu]

public theorem Sig.etaMethods_def {Δ : Sig s} {hk : k ≤ s} {c : Fin k} (hΔ : ⊢ Δ)
    (ih : Δ.Sound (Fin.castLE hk c) (le_of_lt (Fin.castLE hk c).isLt))
    (hW : Δ.Admissible k W) (ρ : ValEnv n) :
    Sig.methodsVal Δ hk c (μ c # 1) (Sig.etaMethods Δ hk c) ρ ≠ ⊥ := by
  have hc : (Fin.castLE hk c).val < k := c.isLt
  have gF := Sig.fix_good Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)
  have hS := hW.good.stage Δ (Fin.castLE hk c)
  have hI := (ih.index hΔ hW hc).left_ne_bot.1
  have hIv : Sig.indexVal Δ (Fin.castLE hk c) ⨾ Dinf.strictFam c = Dinf.strictFam c :=
    Dinf.seq_of_ne_bot hI _
  obtain ⟨N, hN⟩ := hW.finite
  have fP : W.Fresh (Fin.castLE hk c) (max N s) := .inr ⟨le_max_right _ _, hN _ (le_max_left _ _)⟩
  have hfix : ∀ d x y, d ~ d ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) →
      x ~ y ∈ₚ Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) d → Dinf.fstNe x = x := by
    intro d x y rd xy
    rcases Sig.fix_cases xy with ⟨rfl, -⟩ | ⟨kk, v, v', rfl, -⟩
    · simp
    · exact Dinf.fstNe_of_tagOf_inj (Dinf.tagOf_inj _ _ _)
  have hne : ∀ κ, ⟦ Δ ∣ Sig.etaMethods Δ hk c κ ⟧ᵈ (ρ ∷ Dinf.ne ∷ Dinf.ne) ≠ ⊥ := fun κ => by
    obtain ⟨R, dB⟩ := ih.body_set hΔ hW hc κ _ gF (.inl rfl) le_rfl (ih.ne_idx hΔ hW hc)
    obtain ⟨_, dP⟩ := ih.body_set hΔ hW hc κ _ (Sig.projFam_good gF) fP (by omega)
      (ih.ne_idx hΔ hW hc)
    have hD := Tm.comap_ne_set (H := (Dinf.callNe (Dinf.motiveVal c (Sig.indexVal Δ (Fin.castLE hk c)) (ƛₛ i _ ↦ i ⨾ Dinf.mu c i)))) (g' := Dinf.callNe Dinf.star)
      (F := Dinf.totalVal c (Sig.indexVal Δ (Fin.castLE hk c)) (ƛₛ i _ ↦ i ⨾ Dinf.mu c i))
      _ hS gF (Δ.stage_none (.inl rfl)) (Δ.stage_none fP) (by omega) hfix
      (fun d rd => Dinf.totalVal_mu_ne_bot hI ((ih.index_stage hΔ hW hc).ne_bot hS rd).1)
      (Sig.body_varPositive hΔ _ κ) dB dP
    have hV := World.Good.set hS gF (Fin.castLE hk c) Δ[Fin.castLE hk c].level
    simp [Fin.val_castLE] at hD
    rw [Sig.eval_etaMethods, hIv, Dinf.seq_of_ne_bot (dB.ne_bot hV hD).1]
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
  have hI := (ih.index hΔ hW hc).left_ne_bot.1
  have hIv : Sig.indexVal Δ (Fin.castLE hk c) ⨾ Dinf.strictFam c = Dinf.strictFam c :=
    Dinf.seq_of_ne_bot hI _
  have hgDef : ∀ g : Bool, ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ G d →
      Sig.recFn Δ hk c (μ c # 1) (Sig.etaMethods Δ hk c) (ρ g) d x ≠ ⊥ := fun g d d' x y rd xy => by
    obtain ⟨_, _, dR, rR⟩ := (show _ ∧ _ from xy).2 (some g) (some g) d d (I.refl_left rd) (I.refl_left rd)
    rw [Sig.recFn_apply, Dinf.seq_of_ne_bot hI, Dinf.seq_of_ne_bot (Sig.etaMethods_def hΔ ih hW _),
      Dinf.seq_of_ne_bot ((ih.index_stage hΔ hW hc).ne_bot hS rd).1,
      Dinf.seq_of_ne_bot ((Sig.fix_good _ _ _ d (I.refl_left rd)).2 x y (fixG _ _ _ xy))]
    exact (dR.ne_bot hW.good rR).1
  have hfixG : ∀ d x y, d ~ d ∈ₚ I → x ~ y ∈ₚ G d → Dinf.fstNe x = x := by
    intro d x y rd xy
    rcases Sig.fix_cases (fixG _ _ _ xy) with ⟨rfl, -⟩ | ⟨kk, v, v', rfl, -⟩
    · simp
    · exact Dinf.fstNe_of_tagOf_inj (Dinf.tagOf_inj _ _ _)
  have hH : ∀ g : Bool, ∀ d, d ~ d ∈ₚ I →
      Sig.motiveCall Δ (Fin.castLE hk c) (μ c # 1) (ρ g) d Dinf.ne ≠ ⊥ := fun g d rd => by
    rw [Sig.motiveCall, Sig.motiveFn_mu]
    exact Dinf.callNe_motiveVal_ne_bot
      (Dinf.totalVal_mu_ne_bot hI ((ih.index_stage hΔ hW hc).ne_bot hS rd).1)
  have hleafP : ∀ g : Bool, ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ G d →
      x ~ Sig.motiveCall Δ (Fin.castLE hk c) (μ c # 1) (ρ g) d' Dinf.ne ⨾ y ⨾
        Sig.recFn Δ hk c (μ c # 1) (Sig.etaMethods Δ hk c) (ρ g) d' y ⨾
        Dinf.pair y (Sig.recFn Δ hk c (μ c # 1) (Sig.etaMethods Δ hk c) (ρ g) d' y)
        ∈ₚ Sig.projFam G d := by
    intro g d d' x y rd xy
    rw [Dinf.seq_of_ne_bot (hH g d' (I.refl_right rd))]
    have yG : y ~ y ∈ₚ G d' := G.congr rd ▸ PER.refl_right _ xy
    show Dinf.fstNe x ~ Dinf.fstNe _ ∈ₚ G d
    rw [hfixG d x y (I.refl_left rd) xy, Dinf.seq_of_ne_bot ((gG d (I.refl_left rd)).2 _ _
      (PER.refl_right _ xy)), Dinf.seq_of_ne_bot (hgDef g d' d' y y (I.refl_right rd) yG),
      Dinf.fstNe_pair]
    exact xy
  have hF : ∀ d, d ~ d ∈ₚ I → Dinf.appNe (Dinf.totalVal c (Sig.indexVal Δ (Fin.castLE hk c))
      (ƛₛ i _ ↦ i ⨾ Dinf.mu c i)) d ≠ ⊥ :=
    fun d rd => Dinf.totalVal_mu_ne_bot hI ((ih.index_stage hΔ hW hc).ne_bot hS rd).1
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
  obtain ⟨_, dG₀⟩ := ih.body_set hΔ hW hc j G gG (.inl rfl) le_rfl (I.refl_left i₀₁)
  obtain ⟨_, dG₁⟩ := ih.body_set hΔ hW hc j G gG (.inl rfl) le_rfl (I.refl_right i₀₁)
  obtain ⟨N, hN⟩ := hW.finite
  have fP : W.Fresh (Fin.castLE hk c) (max N s) := .inr ⟨le_max_right _ _, hN _ (le_max_left _ _)⟩
  obtain ⟨_, dP₀⟩ := ih.body_set hΔ hW hc j _ (Sig.projFam_good gG) fP (by omega) (I.refl_left i₀₁)
  obtain ⟨_, dP₁⟩ := ih.body_set hΔ hW hc j _ (Sig.projFam_good gG) fP (by omega) (I.refl_right i₀₁)
  have mG : u ~ u' ∈ₚ RG := by
    rw [Decode.per_left d₁ d₂, Decode.per_right d₂ dG, Decode.per_eq dG] at m
    exact m
  obtain rfl := Decode.left_eq dG dG₀
  have hSG : (S.set (Fin.castLE hk c) Δ[Fin.castLE hk c].level I G).Good := hS.set gG _ _
  have fixIn : ∀ {z z'}, z ~ z' ∈ₚ RG → Dinf.inj (Fin.castLE hk c) j z ~ Dinf.inj (Fin.castLE hk c) j z' ∈ₚ Sig.fix Δ (Fin.castLE hk c) S i₀ := by
    intro z z' hz
    obtain ⟨RB, dB, mB⟩ := Sig.read_fix hΔ ih hW hc gG fixG j i₀₁ i₀₁ i₀₁
      (by rw [Decode.per_eq dG]; exact hz)
    exact Sig.fix_intro hΔ ih hW hc j i₀₁ dB mB
  have np : (Fin.castLE hk c).val ≠ max N s := by omega
  beta_reduce
  rw [Decode.per_eq (Decode.mu (hW.fixed (Fin.castLE hk c) c.isLt) le_rfl i₀₁ :
    ⊨[W] Dinf.mu c i₀ ∼ Dinf.mu c i₁ ∈[Δ[Fin.castLE hk c].level] Sig.fix Δ (Fin.castLE hk c) S i₀)]
  refine PER.trans _ ?_ (PER.trans _ (PER.symm _ (fixIn mG)) ?_)
  · cases a with
    | none => exact fixIn mG
    | some g =>
      have cm := Tm.comap_map_set (g := Sig.recFn Δ hk c (μ c # 1) (Sig.etaMethods Δ hk c) (ρ g))
        (H' := (Dinf.callNe (Dinf.motiveVal c (Sig.indexVal Δ (Fin.castLE hk c)) (ƛₛ i _ ↦ i ⨾ Dinf.mu c i)))) (g' := Dinf.callNe Dinf.star) _ hS gG
        (Δ.stage_none (.inl rfl)) (Δ.stage_none fP) np hfixG (hleafP g) hF hF pos dG₀ dP₀
        (RG.refl_left mG)
      simp [Fin.val_castLE] at cm
      rw [Option.elim_some, Sig.recVal_fix Δ hk c _ (ρ g) j i₀ u, Sig.eval_etaMethods Δ hk c j]
      simp [hIv, Sig.motiveFn_mu, Dinf.seq_of_ne_bot ((ih.index_stage hΔ hW hc).ne_bot hS i₀₁).1]
      rw [Dinf.seq_of_ne_bot (dG.ne_bot hSG cm).2]
      exact PER.trans _ (PER.symm _ (fixIn cm)) (fixIn mG)
  · cases b with
    | none => exact fixIn mG
    | some g =>
      have cm := Tm.comap_map_set (g := Sig.recFn Δ hk c (μ c # 1) (Sig.etaMethods Δ hk c) (ρ g))
        (H' := (Dinf.callNe (Dinf.motiveVal c (Sig.indexVal Δ (Fin.castLE hk c)) (ƛₛ i _ ↦ i ⨾ Dinf.mu c i)))) (g' := Dinf.callNe Dinf.star) _ hS gG
        (Δ.stage_none (.inl rfl)) (Δ.stage_none fP) np hfixG (hleafP g) hF hF pos dG₁ dP₁
        ((Decode.right_eq dG dG₁) ▸ RG.refl_right mG)
      rw [← Decode.right_eq dG dG₁] at cm
      simp [Fin.val_castLE] at cm
      rw [Option.elim_some, Sig.recVal_fix Δ hk c _ (ρ g) j i₁ u', Sig.eval_etaMethods Δ hk c j]
      simp [hIv, Sig.motiveFn_mu, Dinf.seq_of_ne_bot ((ih.index_stage hΔ hW hc).ne_bot hS i₀₁).2]
      rw [Dinf.seq_of_ne_bot (dG.ne_bot hSG cm).2]
      exact PER.trans _ (fixIn mG) (fixIn cm)

end Normalization
