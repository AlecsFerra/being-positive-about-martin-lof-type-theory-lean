module

public import PositiveTT.Model.Normalization.Body
import PositiveTT.Model.Normalization.Valid
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

namespace Normalization

open Normalization

private theorem strict_lam_rel {A : PER D∞} {G : A →ₚ PER D∞} (hA : A.Good)
    (hG : ∀ a, a ~ a ∈ₚ A → (G a).Good) {F₁ F₂ : D∞ →ₛ D∞}
    (h : ∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → F₁ a₁ ~ F₂ a₂ ∈ₚ G a₁) :
    (F₁ Dinf.ne ⨾ Dinf.lam F₁) ~ (F₂ Dinf.ne ⨾ Dinf.lam F₂) ∈ₚ PiRel Dinf.appNe A G := by
  have hne := h Dinf.ne Dinf.ne hA.1
  rw [Dinf.seq_of_ne_bot ((hG Dinf.ne hA.1).2 _ _ hne),
    Dinf.seq_of_ne_bot ((hG Dinf.ne hA.1).ne_bot_right hne)]
  intro a₁ a₂ ra
  simpa using h a₁ a₂ ra

private theorem strict_lam_rel_left {A : PER D∞} {G : A →ₚ PER D∞} (hA : A.Good)
    (hG : ∀ a, a ~ a ∈ₚ A → (G a).Good) {F : D∞ →ₛ D∞} {u₂ : D∞}
    (h : ∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → F a₁ ~ Dinf.appNe u₂ a₂ ∈ₚ G a₁) :
    (F Dinf.ne ⨾ Dinf.lam F) ~ u₂ ∈ₚ PiRel Dinf.appNe A G := by
  rw [Dinf.seq_of_ne_bot ((hG Dinf.ne hA.1).2 _ _ (h Dinf.ne Dinf.ne hA.1))]
  intro a₁ a₂ ra
  simpa using h a₁ a₂ ra

private theorem strict_pair_rel {A : PER D∞} {G : A →ₚ PER D∞} (hA : A.Good)
    (hG : ∀ a, a ~ a ∈ₚ A → (G a).Good) {x₁ x₂ y₁ y₂ : D∞}
    (hx : x₁ ~ x₂ ∈ₚ A) (hy : y₁ ~ y₂ ∈ₚ G x₁) :
    (x₁ ⨾ y₁ ⨾ Dinf.pair x₁ y₁) ~ (x₂ ⨾ y₂ ⨾ Dinf.pair x₂ y₂) ∈ₚ SigmaRel Dinf.fstNe Dinf.sndNe A G := by
  rw [Dinf.seq_of_ne_bot (hA.2 _ _ hx), Dinf.seq_of_ne_bot ((hG _ (A.refl_left hx)).2 _ _ hy),
    Dinf.seq_of_ne_bot (hA.ne_bot_right hx),
    Dinf.seq_of_ne_bot ((hG _ (A.refl_left hx)).ne_bot_right hy)]
  exact ⟨by simpa using hx, by simpa using hy⟩

private theorem strict_pair_rel_left {A : PER D∞} {G : A →ₚ PER D∞} (hA : A.Good)
    (hG : ∀ a, a ~ a ∈ₚ A → (G a).Good) {x₁ y₁ u₂ : D∞}
    (hx : x₁ ~ Dinf.fstNe u₂ ∈ₚ A) (hy : y₁ ~ Dinf.sndNe u₂ ∈ₚ G x₁) :
    (x₁ ⨾ y₁ ⨾ Dinf.pair x₁ y₁) ~ u₂ ∈ₚ SigmaRel Dinf.fstNe Dinf.sndNe A G := by
  rw [Dinf.seq_of_ne_bot (hA.2 _ _ hx), Dinf.seq_of_ne_bot ((hG _ (A.refl_left hx)).2 _ _ hy)]
  exact ⟨by simpa using hx, by simpa using hy⟩

private theorem BodyFam.refl_dec {Δ : Sig s} {c : Fin s} {W : World} {φ : BodyFam Δ c W}
    {B : Tm c (m + 1)} {ρ₁ ρ₂ : ValEnv m} {R : PER D∞}
    (d : ⊨[φ.world] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φ.left ρ₁) ∼
      ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φ.right ρ₂) ∈[φ.level] R) :
    ⊨[φ.refl.world] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φ.refl.left ρ₁) ∼
      ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φ.refl.right ρ₁) ∈[φ.refl.level] R := by
  simpa [BodyFam.refl] using d.trans d.symm

public theorem WfBody.actDen_rel {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    {p : Polarity} {Γ : Ctx c m} {B : Tm c (m + 1)}
    (hB : WfBody (Δ.prefix (le_of_lt c.isLt)) (Δ c).index (Δ c).level p Γ B)
    (φ₁ φ₂ : BodyFam Δ c W) {f₁ f₂ : D∞ →ₛ D∞ →ₛ D∞}
    (hf : ∀ d₁ d₂ x₁ x₂, d₁ ~ d₂ ∈ₚ Sig.idx Δ c (Δ.stage c W) → x₁ ~ x₂ ∈ₚ φ₁.fam d₁ →
      f₁ d₁ x₁ ~ f₂ d₂ x₂ ∈ₚ φ₂.fam d₁)
    {ρ₁ ρ₂ : ValEnv m} (hρ : Δ ⊨[Sig.recompute Δ c (Δ.stage c W)] ρ₁ ≡ ρ₂ ∶ Γ)
    {R₁ R₂ : PER D∞}
    (h₁ : ⊨[φ₁.world] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φ₁.left ρ₁) ∼
      ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φ₁.right ρ₂) ∈[φ₁.level] R₁)
    (h₂ : ⊨[φ₂.world] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φ₂.left ρ₁) ∼
      ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φ₂.right ρ₂) ∈[φ₂.level] R₂) :
    ∀ u₁ u₂, u₁ ~ u₂ ∈ₚ p.select R₁ R₂ →
      Tm.actDen Δ p B ρ₁ f₁ u₁ ~ Tm.actDen Δ p B ρ₂ f₂ u₂ ∈ₚ p.select R₂ R₁ := by
  have hS := hW.good.stage Δ c
  have hadm := Sig.recompute_admissible Δ c (Δ.stage_levels hW.levels c) hS
  have hagRS := Sig.recompute_agree hW hc
  have dIR := Decode.agree hagRS.symm (ih.index_stage hΔ hW hc)
  have hconst : ∀ {m p} {Γ : Ctx c m} {B : Tm c (m + 1)}
      (hB : WfBody (Δ.prefix (le_of_lt c.isLt)) (Δ c).index (Δ c).level p Γ B)
      {ρ₁ ρ₂ : ValEnv m} (_ : Δ ⊨[Sig.recompute Δ c (Δ.stage c W)] ρ₁ ≡ ρ₂ ∶ Γ)
      {R₁ R₂ : PER D∞}
      (_ : ⊨[φ₁.world] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φ₁.left ρ₁) ∼
        ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φ₁.right ρ₂) ∈[φ₁.level] R₁)
      (_ : ⊨[φ₂.world] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φ₂.left ρ₁) ∼
        ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φ₂.right ρ₂) ∈[φ₂.level] R₂),
      B.hasVar (Fin.last m) = false →
      ∀ u₁ u₂, u₁ ~ u₂ ∈ₚ p.select R₁ R₂ →
        Tm.actDen Δ p B ρ₁ f₁ u₁ ~ Tm.actDen Δ p B ρ₂ f₂ u₂ ∈ₚ p.select R₂ R₁ := by
    intro _ _ _ _ hB _ _ hρ _ _ h₁ h₂ habs u₁ u₂ ru
    obtain rfl := hB.decode_eq_of_not_hasVar ih hW hc habs φ₁ φ₂ hρ h₁ h₂
    rw [Tm.actDen_of_not_hasVar _ _ _ _ _ habs, Tm.actDen_of_not_hasVar _ _ _ _ _ habs]
    exact ru
  induction hB generalizing R₁ R₂ with
  | const hA => exact hconst (.const hA) hρ h₁ h₂ (Tm.hasVar_castSucc _)
  | recur ha =>
    obtain ⟨_, R, dI', ra⟩ := ih _ _ _ _ _ ha _ hadm ρ₁ ρ₂ hρ
    rw [Sig.eval_index_ofClosed, Sig.eval_index_ofClosed] at dI'
    obtain rfl := Decode.left_eq dI' dIR
    simp only [Tm.eval, ScottContinuousF.mk_lam_apply, Env.get_prepend_last,
      Tm.eval_castSucc_prepend] at h₁ h₂
    obtain rfl := Decode.left_eq (Decode.unseq_left h₁) (φ₁.dec _ _ ra)
    obtain rfl := Decode.left_eq (Decode.unseq_left h₂) (φ₂.dec _ _ ra)
    intro u₁ u₂ ru
    simp only [Tm.actDen_app_var, beq_self_eq_true, ↓reduceIte, Tm.strengthenLast?_rename_castSucc,
      ScottContinuousF.mk_lam_apply]
    exact hf _ _ u₁ u₂ ra ru
  | @piDep m p Γ A B' hA hB' ihB =>
    cases hb : ((A.rename Ren.castSucc).hasVar (Fin.last m) || B'.hasVar (Fin.last (m + 1))) with
    | false => exact hconst (.piDep hA hB') hρ h₁ h₂ (by simpa [Tm.hasVar, Fin.succ_last] using hb)
    | true =>
      obtain ⟨A₁, G₁, dom₁, cod₁, rfl⟩ := Decode.strict_pi_inv h₁
      obtain ⟨A₂, G₂, dom₂, cod₂, rfl⟩ := Decode.strict_pi_inv h₂
      obtain ⟨⟨A_per, dAR⟩, -, -⟩ := (ih _ _ _ _ _ hA _ hadm).types hρ
      obtain rfl := Decode.left_eq
        (by simpa using (Decode.agree hagRS dAR).extend φ₁.le φ₁.agree) dom₁
      obtain rfl := Decode.left_eq
        (by simpa using (Decode.agree hagRS dAR).extend φ₂.le φ₂.agree) dom₂
      intro u₁ u₂ ru
      simp only [Tm.actDen_pi, hb, ↓reduceIte, ScottContinuousF.mk_lam_apply,
        Tm.actDen_rename_castSucc]
      cases p with
      | pos =>
        refine strict_lam_rel (dom₂.good φ₂.good) (fun a ha => (cod₂ a a ha).good φ₂.good) fun a₁ a₂ ra => ?_
        have hnb := dom₁.ne_bot φ₁.good ra
        simpa [Dinf.seq_of_ne_bot hnb.1, Dinf.seq_of_ne_bot hnb.2] using
          ihB (hρ.cons dAR ra) (by simpa [Env.prepend_cons] using cod₁ a₁ a₂ ra)
            (by simpa [Env.prepend_cons] using cod₂ a₁ a₂ ra) _ _ (ru a₁ a₂ ra)
      | neg =>
        refine strict_lam_rel (dom₁.good φ₁.good) (fun a ha => (cod₁ a a ha).good φ₁.good) fun a₁ a₂ ra => ?_
        have hnb := dom₁.ne_bot φ₁.good ra
        simpa [Dinf.seq_of_ne_bot hnb.1, Dinf.seq_of_ne_bot hnb.2] using
          ihB (hρ.cons dAR ra) (by simpa [Env.prepend_cons] using cod₁ a₁ a₂ ra)
            (by simpa [Env.prepend_cons] using cod₂ a₁ a₂ ra) _ _ (ru a₁ a₂ ra)
  | @sigmaDep m p Γ A B' hA hB' ihB =>
    cases hb : ((A.rename Ren.castSucc).hasVar (Fin.last m) || B'.hasVar (Fin.last (m + 1))) with
    | false => exact hconst (.sigmaDep hA hB') hρ h₁ h₂ (by simpa [Tm.hasVar, Fin.succ_last] using hb)
    | true =>
      obtain ⟨A₁, G₁, dom₁, cod₁, rfl⟩ := Decode.strict_sigma_inv h₁
      obtain ⟨A₂, G₂, dom₂, cod₂, rfl⟩ := Decode.strict_sigma_inv h₂
      obtain ⟨⟨A_per, dAR⟩, -, -⟩ := (ih _ _ _ _ _ hA _ hadm).types hρ
      obtain rfl := Decode.left_eq
        (by simpa using (Decode.agree hagRS dAR).extend φ₁.le φ₁.agree) dom₁
      obtain rfl := Decode.left_eq
        (by simpa using (Decode.agree hagRS dAR).extend φ₂.le φ₂.agree) dom₂
      intro u₁ u₂ ru
      simp only [Tm.actDen_sigma, hb, ↓reduceIte, ScottContinuousF.mk_lam_apply,
        Tm.actDen_rename_castSucc]
      cases p with
      | pos =>
        refine strict_pair_rel (dom₂.good φ₂.good) (fun a ha => (cod₂ a a ha).good φ₂.good) ru.1 ?_
        exact ihB (hρ.cons dAR ru.1)
          (by simpa [Env.prepend_cons] using cod₁ _ _ ru.1)
          (by simpa [Env.prepend_cons] using cod₂ _ _ ru.1) _ _ ru.2
      | neg =>
        refine strict_pair_rel (dom₁.good φ₁.good) (fun a ha => (cod₁ a a ha).good φ₁.good) ru.1 ?_
        exact ihB (hρ.cons dAR ru.1)
          (by simpa [Env.prepend_cons] using cod₁ _ _ ru.1)
          (by simpa [Env.prepend_cons] using cod₂ _ _ ru.1) _ _ ru.2
  | @piArr m p Γ B₁ B₂ hB₁ hB₂ ihB₁ ihB₂ =>
    cases hb : (B₁.hasVar (Fin.last m) || (⇡ B₂).hasVar (Fin.last (m + 1))) with
    | false => exact hconst (.piArr hB₁ hB₂) hρ h₁ h₂ (by simpa [Tm.hasVar, Fin.succ_last] using hb)
    | true =>
      obtain ⟨A₁, G₁, dom₁, cod₁, rfl⟩ := Decode.strict_pi_inv h₁
      obtain ⟨A₂, G₂, dom₂, cod₂, rfl⟩ := Decode.strict_pi_inv h₂
      intro u₁ u₂ ru
      simp only [Tm.actDen_pi, hb, ↓reduceIte, ScottContinuousF.mk_lam_apply, Tm.actDen_weaken,
        Polarity.flip]
      cases p with
      | pos =>
        refine strict_lam_rel (dom₂.good φ₂.good) (fun a ha => (cod₂ a a ha).good φ₂.good) fun a₁ a₂ ra => ?_
        have harg := ihB₁ hρ dom₁ dom₂ a₁ a₂ ra
        dsimp only [Polarity.flip, Polarity.select] at harg
        have hnbA := dom₁.ne_bot φ₁.good harg
        simpa [Dinf.seq_of_ne_bot hnbA.1, Dinf.seq_of_ne_bot hnbA.2] using
          ihB₂ hρ (by simpa using cod₁ _ _ harg) (by simpa using cod₂ _ _ ra) _ _ (ru _ _ harg)
      | neg =>
        refine strict_lam_rel (dom₁.good φ₁.good) (fun a ha => (cod₁ a a ha).good φ₁.good) fun a₁ a₂ ra => ?_
        have harg := ihB₁ hρ dom₁ dom₂ a₁ a₂ ra
        dsimp only [Polarity.flip, Polarity.select] at harg
        have hnbA := dom₂.ne_bot φ₂.good harg
        simpa [Dinf.seq_of_ne_bot hnbA.1, Dinf.seq_of_ne_bot hnbA.2] using
          ihB₂ hρ (by simpa using cod₁ _ _ ra) (by simpa using cod₂ _ _ harg) _ _ (ru _ _ harg)
  | @sigmaProd m p Γ B₁ B₂ hB₁ hB₂ ihB₁ ihB₂ =>
    cases hb : (B₁.hasVar (Fin.last m) || (⇡ B₂).hasVar (Fin.last (m + 1))) with
    | false => exact hconst (.sigmaProd hB₁ hB₂) hρ h₁ h₂ (by simpa [Tm.hasVar, Fin.succ_last] using hb)
    | true =>
      obtain ⟨A₁, G₁, dom₁, cod₁, rfl⟩ := Decode.strict_sigma_inv h₁
      obtain ⟨A₂, G₂, dom₂, cod₂, rfl⟩ := Decode.strict_sigma_inv h₂
      intro u₁ u₂ ru
      simp only [Tm.actDen_sigma, hb, ↓reduceIte, ScottContinuousF.mk_lam_apply, Tm.actDen_weaken]
      cases p with
      | pos =>
        have hp₁ := ihB₁ hρ dom₁ dom₂ _ _ ru.1
        refine strict_pair_rel (dom₂.good φ₂.good) (fun a ha => (cod₂ a a ha).good φ₂.good) hp₁ ?_
        exact ihB₂ hρ (by simpa using cod₁ _ _ ru.1) (by simpa using cod₂ _ _ hp₁) _ _ ru.2
      | neg =>
        have hp₁ := ihB₁ hρ dom₁ dom₂ _ _ ru.1
        refine strict_pair_rel (dom₁.good φ₁.good) (fun a ha => (cod₁ a a ha).good φ₁.good) hp₁ ?_
        exact ihB₂ hρ (by simpa using cod₁ _ _ hp₁) (by simpa using cod₂ _ _ ru.1) _ _ ru.2

public theorem WfBody.actDen_cancel {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    {p : Polarity} {Γ : Ctx c m} {B : Tm c (m + 1)}
    (hB : WfBody (Δ.prefix (le_of_lt c.isLt)) (Δ c).index (Δ c).level p Γ B)
    (φX φY φZ : BodyFam Δ c W) {f g : D∞ →ₛ D∞ →ₛ D∞}
    (hf : ∀ d₁ d₂ x₁ x₂, d₁ ~ d₂ ∈ₚ Sig.idx Δ c (Δ.stage c W) → x₁ ~ x₂ ∈ₚ φX.fam d₁ →
      f d₁ x₁ ~ f d₂ x₂ ∈ₚ φY.fam d₁)
    (hg : ∀ d₁ d₂ y₁ y₂, d₁ ~ d₂ ∈ₚ Sig.idx Δ c (Δ.stage c W) → y₁ ~ y₂ ∈ₚ φY.fam d₁ →
      g d₁ y₁ ~ g d₂ y₂ ∈ₚ φZ.fam d₁)
    (hfg : ∀ d₁ d₂ x₁ x₂, d₁ ~ d₂ ∈ₚ Sig.idx Δ c (Δ.stage c W) → x₁ ~ x₂ ∈ₚ φX.fam d₁ →
      g d₁ (f d₁ x₁) ~ x₂ ∈ₚ φZ.fam d₁)
    {ρ₁ ρ₂ : ValEnv m} (hρ : Δ ⊨[Sig.recompute Δ c (Δ.stage c W)] ρ₁ ≡ ρ₂ ∶ Γ)
    {RX RY RZ : PER D∞}
    (dX : ⊨[φX.world] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φX.left ρ₁) ∼
      ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φX.right ρ₂) ∈[φX.level] RX)
    (dY : ⊨[φY.world] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φY.left ρ₁) ∼
      ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φY.right ρ₂) ∈[φY.level] RY)
    (dZ : ⊨[φZ.world] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φZ.left ρ₁) ∼
      ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φZ.right ρ₂) ∈[φZ.level] RZ) :
    ∀ u₁ u₂, u₁ ~ u₂ ∈ₚ p.select RX RZ →
      Tm.actDen Δ p B ρ₁ (p.select g f) (Tm.actDen Δ p B ρ₁ (p.select f g) u₁)
      ~ u₂ ∈ₚ p.select RZ RX := by
  have hS := hW.good.stage Δ c
  have hadm := Sig.recompute_admissible Δ c (Δ.stage_levels hW.levels c) hS
  have hagRS := Sig.recompute_agree hW hc
  have dIR := Decode.agree hagRS.symm (ih.index_stage hΔ hW hc)
  have hconst : ∀ {m p} {Γ : Ctx c m} {B : Tm c (m + 1)}
      (hB : WfBody (Δ.prefix (le_of_lt c.isLt)) (Δ c).index (Δ c).level p Γ B)
      {ρ₁ ρ₂ : ValEnv m} (_ : Δ ⊨[Sig.recompute Δ c (Δ.stage c W)] ρ₁ ≡ ρ₂ ∶ Γ)
      {RX RZ : PER D∞}
      (_ : ⊨[φX.world] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φX.left ρ₁) ∼
        ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φX.right ρ₂) ∈[φX.level] RX)
      (_ : ⊨[φZ.world] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φZ.left ρ₁) ∼
        ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φZ.right ρ₂) ∈[φZ.level] RZ),
      B.hasVar (Fin.last m) = false →
      ∀ u₁ u₂, u₁ ~ u₂ ∈ₚ p.select RX RZ →
        Tm.actDen Δ p B ρ₁ (p.select g f) (Tm.actDen Δ p B ρ₁ (p.select f g) u₁)
        ~ u₂ ∈ₚ p.select RZ RX := by
    intro _ _ _ _ hB _ _ hρ _ _ dX dZ habs u₁ u₂ ru
    obtain rfl := hB.decode_eq_of_not_hasVar ih hW hc habs φX φZ hρ dX dZ
    rw [Tm.actDen_of_not_hasVar _ _ _ _ _ habs, Tm.actDen_of_not_hasVar _ _ _ _ _ habs]
    exact ru
  have hInner : ∀ {m p} {Γ : Ctx c m} {B : Tm c (m + 1)}
      (hB : WfBody (Δ.prefix (le_of_lt c.isLt)) (Δ c).index (Δ c).level p Γ B)
      {ρ₁ ρ₂ : ValEnv m} (_ : Δ ⊨[Sig.recompute Δ c (Δ.stage c W)] ρ₁ ≡ ρ₂ ∶ Γ)
      {RX RY RZ : PER D∞}
      (_ : ⊨[φX.world] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φX.left ρ₁) ∼
        ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φX.right ρ₂) ∈[φX.level] RX)
      (_ : ⊨[φY.world] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φY.left ρ₁) ∼
        ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φY.right ρ₂) ∈[φY.level] RY)
      (_ : ⊨[φZ.world] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φZ.left ρ₁) ∼
        ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φZ.right ρ₂) ∈[φZ.level] RZ)
      {u₁ u₂ : D∞}, u₁ ~ u₂ ∈ₚ p.select RX RZ →
      Tm.actDen Δ p B ρ₁ (p.select f g) u₁ ~ Tm.actDen Δ p B ρ₁ (p.select f g) u₁ ∈ₚ RY := by
    intro _ p _ _ hB _ _ hρ _ _ _ dX dY dZ _ _ ru
    cases p with
    | pos =>
      exact hB.actDen_rel hΔ ih hW hc φX.refl φY.refl hf hρ.refl_left
        (BodyFam.refl_dec dX) (BodyFam.refl_dec dY) _ _ (PER.refl_left _ ru)
    | neg =>
      exact hB.actDen_rel hΔ ih hW hc φY.refl φZ.refl hg hρ.refl_left
        (BodyFam.refl_dec dY) (BodyFam.refl_dec dZ) _ _ (PER.refl_left _ ru)
  induction hB generalizing RX RY RZ with
  | const hA => exact hconst (.const hA) hρ dX dZ (Tm.hasVar_castSucc _)
  | recur ha =>
    obtain ⟨_, R, dI', ra⟩ := ih _ _ _ _ _ ha _ hadm ρ₁ ρ₂ hρ
    rw [Sig.eval_index_ofClosed, Sig.eval_index_ofClosed] at dI'
    obtain rfl := Decode.left_eq dI' dIR
    simp only [Tm.eval, ScottContinuousF.mk_lam_apply, Env.get_prepend_last,
      Tm.eval_castSucc_prepend] at dX dZ
    obtain rfl := Decode.left_eq (Decode.unseq_left dX) (φX.dec _ _ ra)
    obtain rfl := Decode.left_eq (Decode.unseq_left dZ) (φZ.dec _ _ ra)
    intro u₁ u₂ ru
    simp only [Tm.actDen_app_var, beq_self_eq_true, ↓reduceIte, Tm.strengthenLast?_rename_castSucc,
      ScottContinuousF.mk_lam_apply, Polarity.select]
    exact hfg _ _ u₁ u₂ ra ru
  | @piDep m p Γ A B' hA hB' ihB =>
    cases hb : ((A.rename Ren.castSucc).hasVar (Fin.last m) || B'.hasVar (Fin.last (m + 1))) with
    | false => exact hconst (.piDep hA hB') hρ dX dZ (by simpa [Tm.hasVar, Fin.succ_last] using hb)
    | true =>
      obtain ⟨AX, GX, domX, codX, rfl⟩ := Decode.strict_pi_inv dX
      obtain ⟨AY, GY, domY, codY, rfl⟩ := Decode.strict_pi_inv dY
      obtain ⟨AZ, GZ, domZ, codZ, rfl⟩ := Decode.strict_pi_inv dZ
      obtain ⟨⟨A_per, dAR⟩, -, -⟩ := (ih _ _ _ _ _ hA _ hadm).types hρ
      obtain rfl := Decode.left_eq
        (by simpa using (Decode.agree hagRS dAR).extend φX.le φX.agree) domX
      obtain rfl := Decode.left_eq
        (by simpa using (Decode.agree hagRS dAR).extend φY.le φY.agree) domY
      obtain rfl := Decode.left_eq
        (by simpa using (Decode.agree hagRS dAR).extend φZ.le φZ.agree) domZ
      intro u₁ u₂ ru
      have hv₁ := (dY.ne_bot φY.good (hInner (.piDep hA hB') hρ dX dY dZ ru)).1
      simp only [Tm.actDen_pi, hb, ↓reduceIte, ScottContinuousF.mk_lam_apply,
        Tm.actDen_rename_castSucc] at hv₁ ⊢
      simp only [Dinf.seq_of_ne_bot (Dinf.seq_ne_bot hv₁).1]
      cases p with
      | pos =>
        refine strict_lam_rel_left (domZ.good φZ.good) (fun a ha => (codZ a a ha).good φZ.good) fun a₁ a₂ ra => ?_
        have hnb := domX.ne_bot φX.good ra
        simpa [Dinf.seq_of_ne_bot hnb.1, Dinf.appNe_lam] using
          ihB (hρ.cons dAR ra)
            (by simpa [Env.prepend_cons] using codX a₁ a₂ ra)
            (by simpa [Env.prepend_cons] using codY a₁ a₂ ra)
            (by simpa [Env.prepend_cons] using codZ a₁ a₂ ra) _ _ (ru a₁ a₂ ra)
      | neg =>
        refine strict_lam_rel_left (domX.good φX.good) (fun a ha => (codX a a ha).good φX.good) fun a₁ a₂ ra => ?_
        have hnb := domX.ne_bot φX.good ra
        simpa [Dinf.seq_of_ne_bot hnb.1, Dinf.appNe_lam] using
          ihB (hρ.cons dAR ra)
            (by simpa [Env.prepend_cons] using codX a₁ a₂ ra)
            (by simpa [Env.prepend_cons] using codY a₁ a₂ ra)
            (by simpa [Env.prepend_cons] using codZ a₁ a₂ ra) _ _ (ru a₁ a₂ ra)
  | @sigmaDep m p Γ A B' hA hB' ihB =>
    cases hb : ((A.rename Ren.castSucc).hasVar (Fin.last m) || B'.hasVar (Fin.last (m + 1))) with
    | false => exact hconst (.sigmaDep hA hB') hρ dX dZ (by simpa [Tm.hasVar, Fin.succ_last] using hb)
    | true =>
      obtain ⟨AX, GX, domX, codX, rfl⟩ := Decode.strict_sigma_inv dX
      obtain ⟨AY, GY, domY, codY, rfl⟩ := Decode.strict_sigma_inv dY
      obtain ⟨AZ, GZ, domZ, codZ, rfl⟩ := Decode.strict_sigma_inv dZ
      obtain ⟨⟨A_per, dAR⟩, -, -⟩ := (ih _ _ _ _ _ hA _ hadm).types hρ
      obtain rfl := Decode.left_eq
        (by simpa using (Decode.agree hagRS dAR).extend φX.le φX.agree) domX
      obtain rfl := Decode.left_eq
        (by simpa using (Decode.agree hagRS dAR).extend φY.le φY.agree) domY
      obtain rfl := Decode.left_eq
        (by simpa using (Decode.agree hagRS dAR).extend φZ.le φZ.agree) domZ
      intro u₁ u₂ ru
      have hr₁ : Dinf.fstNe u₁ ~ Dinf.fstNe u₂ ∈ₚ A_per := by cases p <;> exact ru.1
      have hv₁ := (dY.ne_bot φY.good (hInner (.sigmaDep hA hB') hρ dX dY dZ ru)).1
      simp only [Tm.actDen_sigma, hb, ↓reduceIte, ScottContinuousF.mk_lam_apply,
        Tm.actDen_rename_castSucc] at hv₁ ⊢
      obtain ⟨hnb₁, hv₁'⟩ := Dinf.seq_ne_bot hv₁
      obtain ⟨hnb₂, -⟩ := Dinf.seq_ne_bot hv₁'
      rw [Dinf.seq_of_ne_bot hnb₁, Dinf.seq_of_ne_bot hnb₂, Dinf.fstNe_pair, Dinf.sndNe_pair]
      cases p with
      | pos =>
        refine strict_pair_rel_left (domZ.good φZ.good) (fun a ha => (codZ a a ha).good φZ.good) hr₁ ?_
        exact ihB (hρ.cons dAR hr₁)
          (by simpa [Env.prepend_cons] using codX _ _ hr₁)
          (by simpa [Env.prepend_cons] using codY _ _ hr₁)
          (by simpa [Env.prepend_cons] using codZ _ _ hr₁) _ _ ru.2
      | neg =>
        refine strict_pair_rel_left (domX.good φX.good) (fun a ha => (codX a a ha).good φX.good) hr₁ ?_
        exact ihB (hρ.cons dAR hr₁)
          (by simpa [Env.prepend_cons] using codX _ _ hr₁)
          (by simpa [Env.prepend_cons] using codY _ _ hr₁)
          (by simpa [Env.prepend_cons] using codZ _ _ hr₁) _ _ ru.2
  | @piArr m p Γ B₁ B₂ hB₁ hB₂ ihB₁ ihB₂ =>
    cases hb : (B₁.hasVar (Fin.last m) || (⇡ B₂).hasVar (Fin.last (m + 1))) with
    | false => exact hconst (.piArr hB₁ hB₂) hρ dX dZ (by simpa [Tm.hasVar, Fin.succ_last] using hb)
    | true =>
      obtain ⟨AX, GX, domX, codX, rfl⟩ := Decode.strict_pi_inv dX
      obtain ⟨AY, GY, domY, codY, rfl⟩ := Decode.strict_pi_inv dY
      obtain ⟨AZ, GZ, domZ, codZ, rfl⟩ := Decode.strict_pi_inv dZ
      intro u₁ u₂ ru
      have hv₁ := (dY.ne_bot φY.good (hInner (.piArr hB₁ hB₂) hρ dX dY dZ ru)).1
      simp only [Tm.actDen_pi, hb, ↓reduceIte, ScottContinuousF.mk_lam_apply, Tm.actDen_weaken,
        Polarity.flip, Polarity.select] at hv₁ ⊢
      rw [Dinf.seq_of_ne_bot (Dinf.seq_ne_bot hv₁).1]
      cases p with
      | pos =>
        refine strict_lam_rel_left (domZ.good φZ.good) (fun a ha => (codZ a a ha).good φZ.good) fun a₁ a₂ ra => ?_
        have hargg := hB₁.actDen_rel hΔ ih hW hc φY.refl φZ.refl hg hρ.refl_left
          (BodyFam.refl_dec domY) (BodyFam.refl_dec domZ) a₁ a₁ (AZ.refl_left ra)
        have hargfg := ihB₁ hρ domX domY domZ a₁ a₂ ra
        dsimp only [Polarity.flip, Polarity.select] at hargg hargfg
        simpa [Dinf.seq_of_ne_bot (domY.ne_bot φY.good hargg).1, Dinf.appNe_lam,
          Dinf.seq_of_ne_bot (domX.ne_bot φX.good hargfg).1] using
          ihB₂ hρ (by simpa using codX _ _ hargfg) (by simpa using codY _ _ hargg)
            (by simpa using codZ _ _ ra) _ _ (ru _ _ hargfg)
      | neg =>
        refine strict_lam_rel_left (domX.good φX.good) (fun a ha => (codX a a ha).good φX.good) fun a₁ a₂ ra => ?_
        have hargf := hB₁.actDen_rel hΔ ih hW hc φX.refl φY.refl hf hρ.refl_left
          (BodyFam.refl_dec domX) (BodyFam.refl_dec domY) a₁ a₁ (AX.refl_left ra)
        have harggf := ihB₁ hρ domX domY domZ a₁ a₂ ra
        dsimp only [Polarity.flip, Polarity.select] at hargf harggf
        simpa [Dinf.seq_of_ne_bot (domY.ne_bot φY.good hargf).1, Dinf.appNe_lam,
          Dinf.seq_of_ne_bot (domZ.ne_bot φZ.good harggf).1] using
          ihB₂ hρ (by simpa using codX _ _ ra) (by simpa using codY _ _ hargf)
            (by simpa using codZ _ _ harggf) _ _ (ru _ _ harggf)
  | @sigmaProd m p Γ B₁ B₂ hB₁ hB₂ ihB₁ ihB₂ =>
    cases hb : (B₁.hasVar (Fin.last m) || (⇡ B₂).hasVar (Fin.last (m + 1))) with
    | false => exact hconst (.sigmaProd hB₁ hB₂) hρ dX dZ (by simpa [Tm.hasVar, Fin.succ_last] using hb)
    | true =>
      obtain ⟨AX, GX, domX, codX, rfl⟩ := Decode.strict_sigma_inv dX
      obtain ⟨AY, GY, domY, codY, rfl⟩ := Decode.strict_sigma_inv dY
      obtain ⟨AZ, GZ, domZ, codZ, rfl⟩ := Decode.strict_sigma_inv dZ
      intro u₁ u₂ ru
      have hrY := hInner (.sigmaProd hB₁ hB₂) hρ dX dY dZ ru
      have hv₁ := (dY.ne_bot φY.good hrY).1
      simp only [Tm.actDen_sigma, hb, ↓reduceIte, ScottContinuousF.mk_lam_apply, Tm.actDen_weaken,
        Polarity.select] at hrY hv₁ ⊢
      obtain ⟨hnb₁, hv₁'⟩ := Dinf.seq_ne_bot hv₁
      obtain ⟨hnb₂, -⟩ := Dinf.seq_ne_bot hv₁'
      rw [Dinf.seq_of_ne_bot hnb₁, Dinf.seq_of_ne_bot hnb₂] at hrY ⊢
      rw [Dinf.fstNe_pair, Dinf.sndNe_pair]
      cases p with
      | pos =>
        have hp₁Y : Tm.actDen Δ ⁺ B₁ ρ₁ f (Dinf.fstNe u₁) ~
            Tm.actDen Δ ⁺ B₁ ρ₁ f (Dinf.fstNe u₁) ∈ₚ AY := by
          simpa using hrY.1
        have hq₁ := ihB₁ hρ domX domY domZ _ _ ru.1
        refine strict_pair_rel_left (domZ.good φZ.good) (fun a ha => (codZ a a ha).good φZ.good) hq₁ ?_
        exact ihB₂ hρ (by simpa using codX _ _ ru.1) (by simpa using codY _ _ hp₁Y)
          (by simpa using codZ _ _ hq₁) _ _ ru.2
      | neg =>
        have hp₁Y : Tm.actDen Δ ⁻ B₁ ρ₁ g (Dinf.fstNe u₁) ~
            Tm.actDen Δ ⁻ B₁ ρ₁ g (Dinf.fstNe u₁) ∈ₚ AY := by
          simpa using hrY.1
        have hq₁ := ihB₁ hρ domX domY domZ _ _ ru.1
        refine strict_pair_rel_left (domX.good φX.good) (fun a ha => (codX a a ha).good φX.good) hq₁ ?_
        exact ihB₂ hρ (by simpa using codX _ _ hq₁) (by simpa using codY _ _ hp₁Y)
          (by simpa using codZ _ _ ru.1) _ _ ru.2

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

@[simp]
public theorem Sig.mem_recFam {I : PER D∞} {Fx : I →ₚ PER D∞} {W : World} {o : ι}
    {P r : ι → D∞ → D∞ → D∞}
    {hP : ∀ a b i i' v v', i ~ i' ∈ₚ I → v ~ v' ∈ₚ Fx i →
      ∃ k R, ⊨[W] P a i v ∼ P b i' v' ∈[k] R} {i v v' : D∞} :
    v ~ v' ∈ₚ Sig.recFam Fx W o P r hP i ↔
      (v ~ v' ∈ₚ Fx i) ∧ ∀ a b i₀ i₁, i ~ i₀ ∈ₚ I → i ~ i₁ ∈ₚ I →
        r a i₀ v ~ r b i₁ v' ∈ₚ Decode.per W (P a i₀ v) (P b i₁ v') :=
  Iff.rfl

public theorem Sig.recFam_good {I : PER D∞} {Fx : I →ₚ PER D∞} {o : ι} {P r : ι → D∞ → D∞ → D∞}
    {hP : ∀ a b i i' v v', i ~ i' ∈ₚ I → v ~ v' ∈ₚ Fx i → ∃ k R, ⊨[W] P a i v ∼ P b i' v' ∈[k] R}
    (hW : W.Good) (hF : GoodFam Fx) (hr : ∀ a i, r a i Dinf.ne = Dinf.ne) :
    GoodFam (Sig.recFam Fx W o P r hP) := by
  intro i hi
  refine ⟨Sig.mem_recFam.mpr ⟨(hF i hi).1, fun a b i₀ i₁ h₀ h₁ => ?_⟩,
    fun x y h => (hF i hi).2 x y (Sig.mem_recFam.mp h).1⟩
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
    ∃ R, ⊨[W] ⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ i ∷ v) ∼ ⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ i' ∷ v') ∈[ℓ] R :=
  (h.motive.types (((h.models a b).cons (h.index_dec a b) r).cons (h.mu_dec a b r) x)).1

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
    exact ⟨by simpa using rx, by simpa using hb⟩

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

@[expose]
public noncomputable def totFam (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) (a b : Bool) :
    BodyFam Δ (Fin.castLE hk c) W where
  world    := W
  level    := max Δ[Fin.castLE hk c].level ℓ
  level_ge := le_max_left _ ℓ
  fam      := h.tot
  left     := ⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ a)
  right    := ⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ b)
  good     := h.adm.good
  le       := Δ.stage_le _ W
  agree    := Δ.stage_agree h.adm.levels _
  dec      := fun _ _ rd => h.tot_dec a b rd

public theorem tot_fib (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) (a b : Bool)
    (r : d ~ d' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (hx : x ~ y ∈ₚ Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) d) :
    Dinf.pair x p ~ Dinf.pair y q ∈ₚ h.tot d ↔
      p ~ q ∈ₚ Decode.per W (⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ d ∷ x)) (⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ d' ∷ y)) := by
  obtain ⟨R, e, hR⟩ := h.total a b r
  rw [Decode.left_eq (h.tot_dec a b r) e]
  exact hR x y p q hx

theorem tot_fst (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ)
    (r : d ~ d' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (hp : p₁ ~ p₂ ∈ₚ h.tot d) :
    Dinf.fstNe p₁ ~ Dinf.fstNe p₂ ∈ₚ Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) d := by
  obtain ⟨F, dd, -⟩ := h.total false false (PER.refl_left _ r)
  rw [tot, Decodes.fib_eq h.decodes (PER.refl_left _ r) dd] at hp
  exact hp.1

@[expose]
public noncomputable def pred (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) :
    Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) →ₚ PER D∞ :=
  Sig.recFam (Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) W false
    (fun a i v => ⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ i ∷ v)) (fun a i v => Sig.recVal Δ hk c (e a) (ρ a) i v)
    fun a b _ _ _ _ r x => have ⟨R, d⟩ := h.motive_dec a b r x; ⟨ℓ, R, d⟩

public theorem pred_good (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) : GoodFam h.pred :=
  Sig.recFam_good h.adm.good (Sig.fix_good _ _ _) fun _ _ => Sig.recVal_ne ..

public theorem arg_dec (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) (j : Fin (Δ (Fin.castLE hk c)).arity)
    (a b : Bool) (r : i ~ i' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) :
    ⊨[W] Sig.bodyVal Δ (Fin.castLE hk c) j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ a)) i ∼
      Sig.bodyVal Δ (Fin.castLE hk c) j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ b)) i'
        ∈[max Δ[Fin.castLE hk c].level ℓ] Decode.per W
          (Sig.bodyVal Δ (Fin.castLE hk c) j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ a)) i)
          (Sig.bodyVal Δ (Fin.castLE hk c) j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ b)) i') := by
  obtain ⟨R, d⟩ := (Sig.body_wf h.wf (Fin.castLE hk c) j).decode h.wf h.sound h.adm c.isLt
    (h.totFam a b) (Sig.models_idx h.wf h.sound h.adm c.isLt r)
  simp only [totFam, Env.prepend_cons, Env.prepend_empty] at d
  change ⊨[W] Sig.bodyVal Δ (Fin.castLE hk c) j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ a)) i ∼
    Sig.bodyVal Δ (Fin.castLE hk c) j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ b)) i'
      ∈[max Δ[Fin.castLE hk c].level ℓ] R at d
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

public theorem methods_def (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) (a : Bool) :
    Sig.methodsVal Δ hk c (e a) (ρ a) ≠ ⊥ := by
  rw [Sig.methodsVal, Dinf.methodsTest, ScottContinuousF.mk_lam_apply,
    Dinf.seqFin_of_ne_bot fun j => ((h.methods a a j).ne_bot h.adm.good (h.arg_models j a a h.ne_idx
      ((h.arg_dec j a a h.ne_idx).ne_mem h.adm.good))).1]
  simp

public theorem recFn_eq (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) (a : Bool) (d x : D∞) :
    Sig.recFn Δ hk c (e a) (ρ a) d x = d ⨾ x ⨾ Sig.recVal Δ hk c (e a) (ρ a) d x := by
  rw [Sig.recFn_apply, Dinf.seq_of_ne_bot (h.methods_def a)]

public theorem closed (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) :
    Sig.Closed Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) h.pred := by
  have hΔ := h.wf
  have ih := h.sound
  have hW := h.adm
  have hc : (Fin.castLE hk c).val < k := c.isLt
  set c₀ := Fin.castLE hk c
  set S := Δ.stage c₀ W
  set I := Sig.idx Δ c₀ S
  set G := h.pred
  set Fix := Sig.fix Δ c₀ S
  have gG : GoodFam G := h.pred_good
  have gFix : GoodFam Fix := Sig.fix_good Δ c₀ S
  let φG := BodyFam.set hΔ ih hW hc G gG
  let φFix := BodyFam.set hΔ ih hW hc Fix gFix
  have fixG : G ≤ Fix := fun _ _ _ g => (Sig.mem_recFam.mp g).1
  have upEq : ∀ a d x, d ~ d ∈ₚ I → x ~ x ∈ₚ G d →
      Dinf.upFn (Sig.recFn Δ hk c (e a) (ρ a)) d x =
        Dinf.pair x (Sig.recVal Δ hk c (e a) (ρ a) d x) := by
    intro a d x rd xx
    have xF := fixG _ xx
    have rVal := (Sig.mem_recFam.mp xx).2 a a d d rd rd
    obtain ⟨_, dP⟩ := h.motive_dec a a rd xF
    rw [Decode.per_eq dP] at rVal
    simp [Dinf.upFn, h.recFn_eq, Dinf.seq_of_ne_bot (h.idx_ne_bot rd).1,
      Dinf.seq_of_ne_bot ((gFix d rd).2 x x xF), Dinf.seq_of_ne_bot (dP.ne_bot hW.good rVal).1]
  have upRel : ∀ a b d₁ d₂ x₁ x₂, d₁ ~ d₂ ∈ₚ I → x₁ ~ x₂ ∈ₚ G d₁ →
      Dinf.upFn (Sig.recFn Δ hk c (e a) (ρ a)) d₁ x₁ ~
      Dinf.upFn (Sig.recFn Δ hk c (e b) (ρ b)) d₂ x₂ ∈ₚ h.tot d₁ := fun a b d₁ d₂ x₁ x₂ rd xy => by
    rw [upEq a d₁ x₁ (I.refl_left rd) (PER.refl_left _ xy),
      upEq b d₂ x₂ (I.refl_right rd) (G.congr rd ▸ PER.refl_right _ xy)]
    exact (h.tot_fib a b rd (fixG _ xy)).mpr ((Sig.mem_recFam.mp xy).2 a b d₁ d₂ (I.refl_left rd) rd)
  have upCancel : ∀ a d₁ d₂ x₁ x₂, d₁ ~ d₂ ∈ₚ I → x₁ ~ x₂ ∈ₚ G d₁ →
      Dinf.downFn d₁ (Dinf.upFn (Sig.recFn Δ hk c (e a) (ρ a)) d₁ x₁) ~ x₂ ∈ₚ Fix d₁ :=
    fun a d₁ d₂ x₁ x₂ rd xy => by
      simpa [Dinf.downFn, upEq a d₁ x₁ (I.refl_left rd) (PER.refl_left _ xy)] using fixG _ xy
  intro i x y hr
  refine Sig.mem_recFam.mpr
    ⟨Sig.fix_closed hΔ ih hW hc i x y (Sig.read_mono hΔ ih hW hc gG gFix fixG i x y hr),
      fun a b i₀ i₁ hi₀ hi₁ => ?_⟩
  obtain ⟨i', j, u, u', r, rfl, rfl, m⟩ := hr
  have i₀₁ : i₀ ~ i₁ ∈ₚ I := I.trans (I.symm hi₀) hi₁
  have hB := Sig.body_wf hΔ c₀ j
  obtain ⟨RG, dG⟩ := ih.body_set hΔ hW hc j G gG i₀₁
  obtain ⟨RFix, dFix⟩ := ih.body_set hΔ hW hc j Fix gFix i₀₁
  have mG : u ~ u' ∈ₚ RG := by
    rwa [(ih.body_decodes hΔ hW hc j G gG).shift r hi₁ i₀₁, Decode.per_eq dG] at m
  have mFix : u ~ u' ∈ₚ RFix := by
    have hm := Sig.body_mono hΔ ih hW hc gG gFix fixG j i₀₁ (Decode.per_eq dG ▸ mG)
    rwa [Decode.per_eq dFix] at hm
  have hup := hB.actDen_rel hΔ ih hW hc φG (h.totFam a b) (upRel a b)
    (Sig.models_idx hΔ ih hW hc i₀₁)
    (by simpa [Sig.bodyVal, φG, BodyFam.set] using dG)
    (by simpa [Sig.bodyVal, totFam] using h.arg_dec j a b i₀₁) u u' mG
  obtain ⟨_, _, dm, xm⟩ := h.methods a b j _ _ (h.arg_models j a b i₀₁ hup)
  rw [Sig.eval_methodTy Δ hk c j P (ρ a), Sig.eval_methodTy Δ hk c j P (ρ b)] at dm
  have cm₁ := hB.actDen_cancel hΔ ih hW hc φG (h.totFam a a) φFix (g := Dinf.downFn)
    (upRel a a) (fun _ _ _ _ rd hp => h.tot_fst rd hp) (upCancel a)
    (Sig.models_idx hΔ ih hW hc i₀₁)
    (by simpa [Sig.bodyVal, φG, BodyFam.set] using dG)
    (by simpa [Sig.bodyVal, totFam] using h.arg_dec j a a i₀₁)
    (by simpa [Sig.bodyVal, φFix, BodyFam.set] using dFix) u u' mG
  have cm₂ := hB.actDen_cancel hΔ ih hW hc φG (h.totFam b b) φFix (g := Dinf.downFn)
    (upRel b b) (fun _ _ _ _ rd hp => h.tot_fst rd hp) (upCancel b)
    (Sig.models_idx hΔ ih hW hc (I.symm i₀₁))
    (by simpa [Sig.bodyVal, φG, BodyFam.set] using dG.symm)
    (by simpa [Sig.bodyVal, totFam] using h.arg_dec j b b (I.symm i₀₁))
    (by simpa [Sig.bodyVal, φFix, BodyFam.set] using dFix.symm) u' u (RG.symm mG)
  dsimp only [Polarity.select] at cm₁ cm₂
  rw [Dinf.seq_of_ne_bot (dFix.ne_bot φFix.good cm₁).1,
    Dinf.seq_of_ne_bot (dFix.symm.ne_bot φFix.good cm₂).1] at dm
  have fixIn : ∀ {z z'}, z ~ z' ∈ₚ RFix → Dinf.inj j z ~ Dinf.inj j z' ∈ₚ Fix i₀ :=
    fun hz => Sig.fix_intro hΔ ih hW hc j i₀₁ (Sig.fix_extend hW hc dFix) hz
  have t₁ := fixIn cm₁
  have t₃ := fixIn mFix
  have t₀ := PER.trans _ t₁ (PER.trans _ (PER.symm _ t₃) (fixIn (RFix.symm cm₂)))
  have hPdec : Decodes W (Fix i₀) (fun v => ⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ i₀ ∷ v))
      (fun v => ⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ i₁ ∷ v)) :=
    fun _ _ hv => let ⟨R, d⟩ := h.motive_dec a b i₀₁ hv; ⟨_, R, d⟩
  obtain ⟨_, dP₀⟩ := h.motive_dec a b i₀₁ t₀
  beta_reduce
  rw [Sig.recVal_fix Δ hk c (e a) (ρ a) j i₀ u, Sig.recVal_fix Δ hk c (e b) (ρ b) j i₁ u',
    ← hPdec.shift t₀ t₁ t₃, Decode.per_eq dP₀, Decode.left_eq dP₀ dm]
  exact xm

public theorem induction (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ)
    (r : i ~ i' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (x : v ~ v' ∈ₚ Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) i) (a b : Bool) :
    Sig.recVal Δ hk c (e a) (ρ a) i v ~ Sig.recVal Δ hk c (e b) (ρ b) i' v' ∈ₚ
      Decode.per W (⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ i ∷ v)) (⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ i' ∷ v')) :=
  (Sig.mem_recFam.mp (Sig.fix_le _ _ _ h.pred_good h.closed i x)).2 a b i i' (PER.refl_left _ r) r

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
      Tm.actDen Δ ⁺ ((Δ (Fin.castLE hk c)).body κ) (∅ ∷ d) Dinf.downFn v ⨾
        Dinf.inj κ (Tm.actDen Δ ⁺ ((Δ (Fin.castLE hk c)).body κ)
          (∅ ∷ d) Dinf.downFn v) := by
  simp [Sig.etaMethods, Sig.eval_down]

@[expose]
public noncomputable def prodFam {I : PER D∞} (F : I →ₚ PER D∞) : I →ₚ PER D∞ where
  toFun d := SigmaRel Dinf.fstNe Dinf.sndNe (F d) (PERRespND.const (F d) (F d))
  respCarrier _ _ _ := rfl
  respRelation _ _ r := by
    show _ = _
    rw [F.congr r]

theorem prodFam_good {I : PER D∞} {F : I →ₚ PER D∞} (hF : GoodFam F) : GoodFam (prodFam F) := by
  intro d hd
  refine ⟨⟨by simpa using (hF d hd).1, ?_⟩, fun p q hp hbot => ?_⟩
  · change Dinf.sndNe Dinf.ne ~ Dinf.sndNe Dinf.ne ∈ₚ F d
    simpa using (hF d hd).1
  · have := (hF d hd).2 _ _ hp.1
    simp [hbot] at this

public theorem Sig.etaMethods_def {Δ : Sig s} {hk : k ≤ s} {c : Fin k} (hΔ : ⊢ Δ)
    (ih : Δ.Sound (Fin.castLE hk c) (le_of_lt (Fin.castLE hk c).isLt))
    (hW : Δ.Admissible k W) (ρ : ValEnv n) :
    Sig.methodsVal Δ hk c (Sig.etaMethods Δ hk c) ρ ≠ ⊥ := by
  have hc : (Fin.castLE hk c).val < k := c.isLt
  set c₀ := Fin.castLE hk c
  set Fix := Sig.fix Δ c₀ (Δ.stage c₀ W)
  have gFix : GoodFam Fix := Sig.fix_good Δ c₀ _
  have gP : GoodFam (prodFam Fix) := prodFam_good gFix
  let φP := BodyFam.set hΔ ih hW hc (prodFam Fix) gP
  let φF := BodyFam.set hΔ ih hW hc Fix gFix
  have hne : ∀ κ, ⟦ Δ ∣ Sig.etaMethods Δ hk c κ ⟧ᵈ (ρ ∷ Dinf.ne ∷ Dinf.ne) ≠ ⊥ := fun κ => by
    obtain ⟨RP, dP⟩ := ih.body_set hΔ hW hc κ (prodFam Fix) gP (ih.ne_idx hΔ hW hc)
    obtain ⟨RF, dF⟩ := ih.body_set hΔ hW hc κ Fix gFix (ih.ne_idx hΔ hW hc)
    have hr := (Sig.body_wf hΔ c₀ κ).actDen_rel hΔ ih hW hc φP φF
      (f₁ := Dinf.downFn) (f₂ := Dinf.downFn) (fun _ _ _ _ _ hp => hp.1)
      (Sig.models_idx hΔ ih hW hc (ih.ne_idx hΔ hW hc))
      (by simpa [Sig.bodyVal, φP, BodyFam.set] using dP)
      (by simpa [Sig.bodyVal, φF, BodyFam.set] using dF)
      Dinf.ne Dinf.ne (dP.ne_mem φP.good)
    rw [Sig.eval_etaMethods, Dinf.seq_of_ne_bot (dF.ne_bot φF.good hr).1]
    simp
  rw [Sig.methodsVal, Dinf.methodsTest, ScottContinuousF.mk_lam_apply, Dinf.seqFin_of_ne_bot hne]
  simp

@[expose]
public noncomputable def Sig.etaFam (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (hW : Δ.Admissible k W) (ρ : Bool → ValEnv n) :
    Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) →ₚ PER D∞ :=
  Sig.recFam (Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) W none
    (fun _ i _ => Dinf.mu c i)
    (fun a i v => a.elim v fun b => Sig.recVal Δ hk c (Sig.etaMethods Δ hk c) (ρ b) i v)
    fun _ _ _ _ _ _ r _ => ⟨_, _, Decode.mu (hW.fixed (Fin.castLE hk c) c.isLt) le_rfl r⟩

public theorem Sig.eta_closed {Δ : Sig s} {hk : k ≤ s} {c : Fin k} (hΔ : ⊢ Δ)
    (ih : Δ.Sound (Fin.castLE hk c) (le_of_lt (Fin.castLE hk c).isLt))
    (hW : Δ.Admissible k W) (ρ : Bool → ValEnv n) :
    Sig.Closed Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) (Δ.etaFam hk c hW ρ) := by
  have hc : (Fin.castLE hk c).val < k := c.isLt
  set c₀ := Fin.castLE hk c
  set S := Δ.stage c₀ W
  set lv := Δ[c₀].level
  set I := Sig.idx Δ c₀ S
  set G := Δ.etaFam hk c hW ρ
  set Fix := Sig.fix Δ c₀ S
  have hS : S.Good := hW.good.stage Δ c₀
  have gFix : GoodFam Fix := Sig.fix_good Δ c₀ S
  have gP : GoodFam (prodFam Fix) := prodFam_good gFix
  have gG : GoodFam G := Sig.recFam_good hW.good gFix fun a _ => by
    cases a with
    | none => rfl
    | some b => exact Sig.recVal_ne ..
  let φG := BodyFam.set hΔ ih hW hc G gG
  let φP := BodyFam.set hΔ ih hW hc (prodFam Fix) gP
  let φFix := BodyFam.set hΔ ih hW hc Fix gFix
  have fixG : G ≤ Fix := fun _ _ _ g => (Sig.mem_recFam.mp g).1
  have upEq : ∀ (g : Bool) d x, d ~ d ∈ₚ I → x ~ x ∈ₚ G d →
      Dinf.upFn (Sig.recFn Δ hk c (Sig.etaMethods Δ hk c) (ρ g)) d x =
        Dinf.pair x (Sig.recVal Δ hk c (Sig.etaMethods Δ hk c) (ρ g) d x) := by
    intro g d x rd xx
    have xF := fixG _ xx
    have rVal := (Sig.mem_recFam.mp xx).2 (some g) (some g) d d rd rd
    simp only [Option.elim_some] at rVal
    rw [Decode.per_eq (Decode.mu (hW.fixed c₀ hc) le_rfl rd :
      ⊨[W] Dinf.mu c d ∼ Dinf.mu c d ∈[lv] Fix d)] at rVal
    simp [Dinf.upFn, Sig.recFn_apply, Dinf.seq_of_ne_bot (Sig.etaMethods_def hΔ ih hW (ρ g)),
      Dinf.seq_of_ne_bot ((ih.index_stage hΔ hW hc).ne_bot hS rd).1,
      Dinf.seq_of_ne_bot ((gFix d rd).2 x x xF), Dinf.seq_of_ne_bot ((gFix d rd).2 _ _ rVal)]
  have upRel : ∀ (g : Bool) d₁ d₂ x₁ x₂, d₁ ~ d₂ ∈ₚ I → x₁ ~ x₂ ∈ₚ G d₁ →
      Dinf.upFn (Sig.recFn Δ hk c (Sig.etaMethods Δ hk c) (ρ g)) d₁ x₁ ~
      Dinf.upFn (Sig.recFn Δ hk c (Sig.etaMethods Δ hk c) (ρ g)) d₂ x₂ ∈ₚ prodFam Fix d₁ := by
    intro g d₁ d₂ x₁ x₂ rd xy
    have rVal := (Sig.mem_recFam.mp xy).2 (some g) (some g) d₁ d₂ (I.refl_left rd) rd
    simp only [Option.elim_some] at rVal
    rw [Decode.per_eq (Decode.mu (hW.fixed c₀ hc) le_rfl rd :
      ⊨[W] Dinf.mu c d₁ ∼ Dinf.mu c d₂ ∈[lv] Fix d₁)] at rVal
    rw [upEq g d₁ x₁ (I.refl_left rd) (PER.refl_left _ xy),
      upEq g d₂ x₂ (I.refl_right rd) (G.congr rd ▸ PER.refl_right _ xy)]
    refine ⟨by simpa using fixG _ xy, ?_⟩
    change Dinf.sndNe (Dinf.pair _ _) ~ Dinf.sndNe (Dinf.pair _ _) ∈ₚ Fix d₁
    simpa using rVal
  have upCancel : ∀ (g : Bool) d₁ d₂ x₁ x₂, d₁ ~ d₂ ∈ₚ I → x₁ ~ x₂ ∈ₚ G d₁ →
      Dinf.downFn d₁ (Dinf.upFn (Sig.recFn Δ hk c (Sig.etaMethods Δ hk c) (ρ g)) d₁ x₁) ~ x₂ ∈ₚ Fix d₁ :=
    fun g d₁ d₂ x₁ x₂ rd xy => by
      simpa [Dinf.downFn, upEq g d₁ x₁ (I.refl_left rd) (PER.refl_left _ xy)] using fixG _ xy
  intro i x y hr
  refine Sig.mem_recFam.mpr
    ⟨Sig.fix_closed hΔ ih hW hc i x y (Sig.read_mono hΔ ih hW hc gG gFix fixG i x y hr),
      fun a b i₀ i₁ hi₀ hi₁ => ?_⟩
  obtain ⟨i', j, u, u', r, rfl, rfl, m⟩ := hr
  have i₀₁ : i₀ ~ i₁ ∈ₚ I := I.trans (I.symm hi₀) hi₁
  have hB := Sig.body_wf hΔ c₀ j
  obtain ⟨RG, dG⟩ := ih.body_set hΔ hW hc j G gG i₀₁
  obtain ⟨RP, dP⟩ := ih.body_set hΔ hW hc j (prodFam Fix) gP i₀₁
  obtain ⟨RFix, dFix⟩ := ih.body_set hΔ hW hc j Fix gFix i₀₁
  have mG : u ~ u' ∈ₚ RG := by
    rwa [(ih.body_decodes hΔ hW hc j G gG).shift r hi₁ i₀₁, Decode.per_eq dG] at m
  have mFix : u ~ u' ∈ₚ RFix := by
    have hm := Sig.body_mono hΔ ih hW hc gG gFix fixG j i₀₁ (Decode.per_eq dG ▸ mG)
    rwa [Decode.per_eq dFix] at hm
  have fixIn : ∀ {z z'}, z ~ z' ∈ₚ RFix → Dinf.inj j z ~ Dinf.inj j z' ∈ₚ Fix i₀ :=
    fun hz => Sig.fix_intro hΔ ih hW hc j i₀₁ (Sig.fix_extend hW hc dFix) hz
  rw [Decode.per_eq (Decode.mu (hW.fixed c₀ hc) le_rfl i₀₁ :
    ⊨[W] Dinf.mu c i₀ ∼ Dinf.mu c i₁ ∈[lv] Fix i₀)]
  refine PER.trans _ ?_ (PER.trans _ (PER.symm _ (fixIn mFix)) ?_)
  · cases a with
    | none => exact fixIn mFix
    | some g =>
      have cm := hB.actDen_cancel hΔ ih hW hc φG φP φFix (g := Dinf.downFn)
        (upRel g) (fun _ _ _ _ _ hp => hp.1) (upCancel g)
        (Sig.models_idx hΔ ih hW hc i₀₁)
        (by simpa [Sig.bodyVal, φG, BodyFam.set] using dG)
        (by simpa [Sig.bodyVal, φP, BodyFam.set] using dP)
        (by simpa [Sig.bodyVal, φFix, BodyFam.set] using dFix) u u' mG
      dsimp only [Polarity.select] at cm
      rw [Option.elim_some, Sig.recVal_fix Δ hk c _ (ρ g) j i₀ u, Sig.eval_etaMethods Δ hk c j,
        Dinf.seq_of_ne_bot (dFix.ne_bot φFix.good cm).1]
      exact fixIn cm
  · cases b with
    | none => exact fixIn mFix
    | some g =>
      have cm := hB.actDen_cancel hΔ ih hW hc φG φP φFix (g := Dinf.downFn)
        (upRel g) (fun _ _ _ _ _ hp => hp.1) (upCancel g)
        (Sig.models_idx hΔ ih hW hc (I.symm i₀₁))
        (by simpa [Sig.bodyVal, φG, BodyFam.set] using dG.symm)
        (by simpa [Sig.bodyVal, φP, BodyFam.set] using dP.symm)
        (by simpa [Sig.bodyVal, φFix, BodyFam.set] using dFix.symm) u' u (RG.symm mG)
      dsimp only [Polarity.select] at cm
      rw [Option.elim_some, Sig.recVal_fix Δ hk c _ (ρ g) j i₁ u', Sig.eval_etaMethods Δ hk c j,
        Dinf.seq_of_ne_bot (dFix.symm.ne_bot φFix.good cm).1]
      exact PER.symm _ (fixIn cm)

end Normalization
