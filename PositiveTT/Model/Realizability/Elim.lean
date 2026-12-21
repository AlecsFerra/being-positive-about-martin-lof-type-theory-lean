module

public import PositiveTT.Model.Realizability.Body
import PositiveTT.Model.Realizability.Valid
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

namespace Realizability

open Realizability

private theorem WfBody.actDen_rel_of_strengthenLast? {Δ : Sig s} {c : Fin s}
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    {p : Polarity} {Γ : Ctx c.val m} {B : Tm c.val (m + 1)} {B₀ : Tm c.val m}
    (hB : WfBody (Δ.prefix (le_of_lt c.isLt)) (Δ c).index (Δ c).level p Γ B)
    (h : B.strengthenLast? = some B₀)
    {ρ₁ ρ₂ : ValEnv m} (hρ : Δ ⊨[Δ.recompute c (Δ.stage c W)] ρ₁ ≡ ρ₂ ∶ Γ)
    (X Y : BodyFam Δ c W) {R_X R_Y : PER D∞}
    (dX : ⊨[X.world] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend X.fn₁ ρ₁) ∼ ⟦ Δ ∣ B ⟧ᵈ (Env.prepend X.fn₂ ρ₂)
      ∈[X.level] R_X)
    (dY : ⊨[Y.world] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend Y.fn₁ ρ₁) ∼ ⟦ Δ ∣ B ⟧ᵈ (Env.prepend Y.fn₂ ρ₂)
      ∈[Y.level] R_Y)
    (f₁ f₂ : D∞ →ₛ D∞ →ₛ D∞) :
    ∀ u₁ u₂, u₁ ~ u₂ ∈ₚ p.select R_X R_Y →
      Tm.actDen Δ p B ρ₁ f₁ u₁ ~ Tm.actDen Δ p B ρ₂ f₂ u₂ ∈ₚ p.select R_Y R_X := by
  obtain rfl := hB.decode_eq_of_strengthenLast? ih hW hc h hρ X Y dX dY
  intro u₁ u₂ hu
  simpa [Tm.actDen_of_strengthenLast? h] using hu

public theorem WfBody.actDen_rel {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    {p : Polarity} {Γ : Ctx c.val m} {B : Tm c.val (m + 1)}
    (hB : WfBody (Δ.prefix (le_of_lt c.isLt)) (Δ c).index (Δ c).level p Γ B)
    {ρ₁ ρ₂ : ValEnv m} (hρ : Δ ⊨[Δ.recompute c (Δ.stage c W)] ρ₁ ≡ ρ₂ ∶ Γ)
    (X Y : BodyFam Δ c W) {R_X R_Y : PER D∞}
    (dX : ⊨[X.world] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend X.fn₁ ρ₁) ∼ ⟦ Δ ∣ B ⟧ᵈ (Env.prepend X.fn₂ ρ₂)
      ∈[X.level] R_X)
    (dY : ⊨[Y.world] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend Y.fn₁ ρ₁) ∼ ⟦ Δ ∣ B ⟧ᵈ (Env.prepend Y.fn₂ ρ₂)
      ∈[Y.level] R_Y)
    {f₁ f₂ : D∞ →ₛ D∞ →ₛ D∞}
    (hf : ∀ d₁ d₂ x₁ x₂, d₁ ~ d₂ ∈ₚ Δ.idx c (Δ.stage c W) → x₁ ~ x₂ ∈ₚ X.fam d₁ →
      f₁ d₁ x₁ ~ f₂ d₂ x₂ ∈ₚ Y.fam d₁) :
    ∀ u₁ u₂, u₁ ~ u₂ ∈ₚ p.select R_X R_Y →
      Tm.actDen Δ p B ρ₁ f₁ u₁ ~ Tm.actDen Δ p B ρ₂ f₂ u₂ ∈ₚ p.select R_Y R_X := by
  induction hB generalizing R_X R_Y with
  | @const _ _ _ A hA =>
    exact (WfBody.const hA).actDen_rel_of_strengthenLast? ih hW hc
      (Tm.strengthenLast?_rename_castSucc A) hρ X Y dX dY f₁ f₂
  | @recur _ _ _ ha =>
    have rd := ih.term_index_stage hΔ hW hc hρ ha
    obtain rfl := Decode.left_eq dX (by simpa using X.decodes _ _ rd)
    obtain rfl := Decode.left_eq dY (by simpa using Y.decodes _ _ rd)
    intro u₁ u₂ hu
    simpa using hf _ _ u₁ u₂ rd hu
  | @piDep _ p _ A B' hA hB' ihB =>
    cases hs : (Π̶ (A.rename Ren.castSucc) B').strengthenLast? with
    | some _ =>
      exact (WfBody.piDep hA hB').actDen_rel_of_strengthenLast? ih hW hc hs hρ X Y dX dY f₁ f₂
    | none =>
      have hv : B'.strengthenLast?.isNone = true := by
        simpa [hs] using (Tm.strengthenLast?_pi_isNone (A.rename Ren.castSucc) B').symm
      obtain ⟨A_S, dAS⟩ := ih.type_recompute hW.levels hρ hA
      obtain ⟨A_X, C_X, domX, codX, rfl⟩ := Decode.pi_inv (by simpa using dX)
      obtain ⟨A_Y, C_Y, domY, codY, rfl⟩ := Decode.pi_inv (by simpa using dY)
      obtain rfl := Decode.left_eq domX (by simpa using X.extend_recompute hW hc dAS)
      obtain rfl := Decode.left_eq domY (by simpa using Y.extend_recompute hW hc dAS)
      cases p <;> intro u₁ u₂ hu a₁ a₂ ra <;>
        simpa [hv] using
          ihB (hρ.cons dAS ra)
            (by simpa [Env.prepend_cons] using codX a₁ a₂ ra)
            (by simpa [Env.prepend_cons] using codY a₁ a₂ ra) _ _ (hu a₁ a₂ ra)
  | @sigmaDep _ p _ A B' hA hB' ihB =>
    cases hs : (Σ̶ (A.rename Ren.castSucc) B').strengthenLast? with
    | some _ =>
      exact (WfBody.sigmaDep hA hB').actDen_rel_of_strengthenLast? ih hW hc hs hρ X Y dX dY f₁ f₂
    | none =>
      have hv : B'.strengthenLast?.isNone = true := by
        simpa [hs] using (Tm.strengthenLast?_sigma_isNone (A.rename Ren.castSucc) B').symm
      obtain ⟨A_S, dAS⟩ := ih.type_recompute hW.levels hρ hA
      obtain ⟨A_X, C_X, domX, codX, rfl⟩ := Decode.sigma_inv (by simpa using dX)
      obtain ⟨A_Y, C_Y, domY, codY, rfl⟩ := Decode.sigma_inv (by simpa using dY)
      obtain rfl := Decode.left_eq domX (by simpa using X.extend_recompute hW hc dAS)
      obtain rfl := Decode.left_eq domY (by simpa using Y.extend_recompute hW hc dAS)
      cases p <;> intro u₁ u₂ hu <;>
        exact ⟨by simpa [hv] using hu.1,
          by simpa [hv] using
            ihB (hρ.cons dAS hu.1)
              (by simpa [Env.prepend_cons] using codX _ _ hu.1)
              (by simpa [Env.prepend_cons] using codY _ _ hu.1) _ _ hu.2⟩
  | @piArr _ p _ B₁ B₂ hB₁ hB₂ ih₁ ih₂ =>
    cases hs : (Π̶ B₁ (⇡ B₂)).strengthenLast? with
    | some _ =>
      exact (WfBody.piArr hB₁ hB₂).actDen_rel_of_strengthenLast? ih hW hc hs hρ X Y dX dY f₁ f₂
    | none =>
      have hb : (B₁.strengthenLast?.isNone || B₂.strengthenLast?.isNone) = true := by
        simpa [hs] using (Tm.strengthenLast?_pi_isNone B₁ (⇡ B₂)).symm
      obtain ⟨A_X, C_X, domX, codX, rfl⟩ := Decode.pi_inv (by simpa using dX)
      obtain ⟨A_Y, C_Y, domY, codY, rfl⟩ := Decode.pi_inv (by simpa using dY)
      cases p with
      | pos =>
        intro u₁ u₂ hu a₁ a₂ ra
        have raX := ih₁ hρ domX domY a₁ a₂ ra
        simpa [hb] using
          ih₂ hρ (by simpa using codX _ _ raX) (by simpa using codY _ _ ra) _ _ (hu _ _ raX)
      | neg =>
        intro u₁ u₂ hu a₁ a₂ ra
        have raY := ih₁ hρ domX domY a₁ a₂ ra
        simpa [hb] using
          ih₂ hρ (by simpa using codX _ _ ra) (by simpa using codY _ _ raY) _ _ (hu _ _ raY)
  | @sigmaProd _ p _ B₁ B₂ hB₁ hB₂ ih₁ ih₂ =>
    cases hs : (Σ̶ B₁ (⇡ B₂)).strengthenLast? with
    | some _ =>
      exact (WfBody.sigmaProd hB₁ hB₂).actDen_rel_of_strengthenLast? ih hW hc hs hρ X Y dX dY f₁ f₂
    | none =>
      have hb : (B₁.strengthenLast?.isNone || B₂.strengthenLast?.isNone) = true := by
        simpa [hs] using (Tm.strengthenLast?_sigma_isNone B₁ (⇡ B₂)).symm
      obtain ⟨A_X, C_X, domX, codX, rfl⟩ := Decode.sigma_inv (by simpa using dX)
      obtain ⟨A_Y, C_Y, domY, codY, rfl⟩ := Decode.sigma_inv (by simpa using dY)
      cases p with
      | pos =>
        intro u₁ u₂ hu
        have r₁ := ih₁ hρ domX domY _ _ hu.1
        exact ⟨by simpa [hb] using r₁,
          by simpa [hb] using
            ih₂ hρ (by simpa using codX _ _ hu.1) (by simpa using codY _ _ r₁) _ _ hu.2⟩
      | neg =>
        intro u₁ u₂ hu
        have r₁ := ih₁ hρ domX domY _ _ hu.1
        exact ⟨by simpa [hb] using r₁,
          by simpa [hb] using
            ih₂ hρ (by simpa using codX _ _ r₁) (by simpa using codY _ _ hu.1) _ _ hu.2⟩

public theorem WfBody.actDen_cancel {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    {p : Polarity} {Γ : Ctx c.val m} {B : Tm c.val (m + 1)}
    (hB : WfBody (Δ.prefix (le_of_lt c.isLt)) (Δ c).index (Δ c).level p Γ B)
    {ρ₁ ρ₂ : ValEnv m} (hρ : Δ ⊨[Δ.recompute c (Δ.stage c W)] ρ₁ ≡ ρ₂ ∶ Γ)
    (X : BodyFam Δ c W) {R : PER D∞}
    (dX : ⊨[X.world] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend X.fn₁ ρ₁) ∼ ⟦ Δ ∣ B ⟧ᵈ (Env.prepend X.fn₂ ρ₂)
      ∈[X.level] R)
    {f g : D∞ →ₛ D∞ →ₛ D∞}
    (hfg : ∀ d₁ d₂ x₁ x₂, d₁ ~ d₂ ∈ₚ Δ.idx c (Δ.stage c W) → x₁ ~ x₂ ∈ₚ X.fam d₁ →
      g d₁ (f d₁ x₁) ~ x₂ ∈ₚ X.fam d₁) :
    ∀ u₁ u₂, u₁ ~ u₂ ∈ₚ R →
      Tm.actDen Δ p B ρ₁ (p.select g f) (Tm.actDen Δ p B ρ₁ (p.select f g) u₁) ~ u₂ ∈ₚ R := by
  induction hB generalizing R with
  | const =>
    intro u₁ u₂ hu
    simpa using hu
  | recur ha =>
    have rd := ih.term_index_stage hΔ hW hc hρ ha
    obtain rfl := Decode.left_eq dX (by simpa using X.decodes _ _ rd)
    intro u₁ u₂ hu
    simpa using hfg _ _ u₁ u₂ rd hu
  | @piDep _ p _ A B' hA _ ihB =>
    cases hs : (Π̶ (A.rename Ren.castSucc) B').strengthenLast? with
    | some _ =>
      intro u₁ u₂ hu
      rw [Tm.actDen_of_strengthenLast? hs, Tm.actDen_of_strengthenLast? hs]
      exact hu
    | none =>
      have hv : B'.strengthenLast?.isNone = true := by
        simpa [hs] using (Tm.strengthenLast?_pi_isNone (A.rename Ren.castSucc) B').symm
      obtain ⟨A_S, dAS⟩ := ih.type_recompute hW.levels hρ hA
      obtain ⟨A_X, C_X, domX, codX, rfl⟩ := Decode.pi_inv (by simpa using dX)
      obtain rfl := Decode.left_eq domX (by simpa using X.extend_recompute hW hc dAS)
      intro u₁ u₂ hu a₁ a₂ ra
      simpa [hv] using ihB (hρ.cons dAS ra)
        (by simpa [Env.prepend_cons] using codX a₁ a₂ ra) _ _ (hu a₁ a₂ ra)
  | @sigmaDep _ p _ A B' hA _ ihB =>
    cases hs : (Σ̶ (A.rename Ren.castSucc) B').strengthenLast? with
    | some _ =>
      intro u₁ u₂ hu
      rw [Tm.actDen_of_strengthenLast? hs, Tm.actDen_of_strengthenLast? hs]
      exact hu
    | none =>
      have hv : B'.strengthenLast?.isNone = true := by
        simpa [hs] using (Tm.strengthenLast?_sigma_isNone (A.rename Ren.castSucc) B').symm
      obtain ⟨A_S, dAS⟩ := ih.type_recompute hW.levels hρ hA
      obtain ⟨A_X, C_X, domX, codX, rfl⟩ := Decode.sigma_inv (by simpa using dX)
      obtain rfl := Decode.left_eq domX (by simpa using X.extend_recompute hW hc dAS)
      intro u₁ u₂ hu
      exact ⟨by simpa [hv] using hu.1,
        by simpa [hv] using ihB (hρ.cons dAS hu.1)
            (by simpa [Env.prepend_cons] using codX _ _ hu.1) _ _ hu.2⟩
  | @piArr _ p _ B₁ B₂ _ _ ih₁ ih₂ =>
    cases hs : (Π̶ B₁ (⇡ B₂)).strengthenLast? with
    | some _ =>
      intro u₁ u₂ hu
      rw [Tm.actDen_of_strengthenLast? hs, Tm.actDen_of_strengthenLast? hs]
      exact hu
    | none =>
      have hb : (B₁.strengthenLast?.isNone || B₂.strengthenLast?.isNone) = true := by
        simpa [hs] using (Tm.strengthenLast?_pi_isNone B₁ (⇡ B₂)).symm
      obtain ⟨A_X, C_X, domX, codX, rfl⟩ := Decode.pi_inv (by simpa using dX)
      intro u₁ u₂ hu a₁ a₂ ra
      have ha := ih₁ hρ domX a₁ a₂ ra
      rw [Polarity.select_flip, Polarity.select_flip] at ha
      have hC : C_X a₁ = C_X _ := C_X.respRelation _ _ (A_X.trans ra (A_X.symm ha))
      rw [hC]
      simpa [hb] using ih₂ hρ (by simpa using codX _ _ ha) _ _ (hu _ _ ha)
  | @sigmaProd _ p _ B₁ B₂ _ _ ih₁ ih₂ =>
    cases hs : (Σ̶ B₁ (⇡ B₂)).strengthenLast? with
    | some _ =>
      intro u₁ u₂ hu
      rw [Tm.actDen_of_strengthenLast? hs, Tm.actDen_of_strengthenLast? hs]
      exact hu
    | none =>
      have hb : (B₁.strengthenLast?.isNone || B₂.strengthenLast?.isNone) = true := by
        simpa [hs] using (Tm.strengthenLast?_sigma_isNone B₁ (⇡ B₂)).symm
      obtain ⟨A_X, C_X, domX, codX, rfl⟩ := Decode.sigma_inv (by simpa using dX)
      intro u₁ u₂ hu
      have r₁ := ih₁ hρ domX _ _ hu.1
      refine ⟨by simpa [hb] using r₁, ?_⟩
      simp only [Tm.actDen_sigma, Tm.strengthenLast?_weaken, Option.isNone_map, hb, ↓reduceIte,
        ScottContinuousF.mk_lam_apply, Dinf.fst_pair, Dinf.snd_pair, Tm.actDen_weaken]
      have hC : C_X _ = C_X (Dinf.fst u₁) := C_X.respRelation _ _ (A_X.trans r₁ (A_X.symm hu.1))
      rw [hC]
      exact ih₂ hρ (by simpa using codX _ _ hu.1) _ _ hu.2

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

public theorem Sig.ElimData.index {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ) :
    ⊨[W] Δ.indexVal (Fin.castLE hk c) ∼ Δ.indexVal (Fin.castLE hk c)
      ∈[Δ[Fin.castLE hk c].level] Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) :=
  h.sound.index h.wf h.adm c.isLt

public theorem Sig.ElimData.motive_dec {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ)
    (a b : Bool) (r : i ~ i' ∈ₚ Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (x : v ~ v' ∈ₚ (Δ.fix (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) i) :
    ∃ R, ⊨[W] ⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ i ∷ v) ∼ ⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ i' ∷ v') ∈[ℓ] R := by
  have dμ := Decode.mu (h.adm.fixed _ c.isLt) le_rfl r
  have hρ := ((h.models a b).cons (τ := (Δ.prefix hk)[c].indexTy)
    (by simpa [Sig.eval_indexTy] using h.index) r).cons (τ := μ c # 0) (by simpa using dμ) x
  exact (h.motive.types hρ).1

public theorem Sig.ElimData.total {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ)
    (a b : Bool) (r : d ~ d' ∈ₚ Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) :
    ∃ R, (⊨[W] Dinf.app (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ a)) d ∼
      Dinf.app (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ b)) d' ∈[max Δ[Fin.castLE hk c].level ℓ] R) ∧
      ∀ x y p q, x ~ y ∈ₚ (Δ.fix (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) d →
        (Dinf.pair x p ~ Dinf.pair y q ∈ₚ R ↔
          p ~ q ∈ₚ Decode.per W (⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ d ∷ x)) (⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ d' ∷ y))) := by
  have dμ : ⊨[W] ⟦ Δ ∣ μ c # 0 ⟧ᵈ (ρ a ∷ d) ∼ ⟦ Δ ∣ μ c # 0 ⟧ᵈ (ρ b ∷ d')
      ∈[Δ[Fin.castLE hk c].level] (Δ.fix (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) d := by
    simpa using Decode.mu (h.adm.fixed _ c.isLt) le_rfl r
  obtain ⟨F, dS, hF⟩ := Decode.sigma_eval (dμ.cumul (le_max_left _ ℓ))
    fun x y rx => have ⟨R, e⟩ := h.motive_dec a b r rx; ⟨R, e.cumul (le_max_right _ ℓ)⟩
  refine ⟨_, by simpa [Decl.total] using dS, fun x y p q rx => ?_⟩
  obtain ⟨R, d⟩ := h.motive_dec a b r rx
  have e := hF x y _ _ rx d
  constructor
  · rintro ⟨-, hb⟩
    rw [Decode.per_eq d, ← e]
    simpa using hb
  · intro hb
    rw [Decode.per_eq d, ← e] at hb
    constructor
    · simpa using rx
    · simpa using hb

theorem Sig.ElimData.decodes {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ) :
    Decodes W (Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
      (Dinf.app (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ false)))
      (Dinf.app (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ false))) := by
  intro _ _ r
  obtain ⟨R, d, -⟩ := h.total false false r
  exact ⟨_, R, d⟩

noncomputable def Sig.ElimData.tot {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ) :
    ((Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) →ₚ PER D∞) :=
  h.decodes.fam

theorem Sig.ElimData.tot_dec {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ)
    (a b : Bool) (r : d ~ d' ∈ₚ Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) :
    ⊨[W] Dinf.app (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ a)) d ∼
      Dinf.app (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ b)) d' ∈[max Δ[Fin.castLE hk c].level ℓ]
        h.tot d := by
  have rd := PER.refl_left _ r
  obtain ⟨R, e, -⟩ := h.total a b r
  obtain ⟨R₀, e₀, -⟩ := h.total false a rd
  obtain ⟨R₁, e₁, -⟩ := h.total false false rd
  rw [Sig.ElimData.tot, Decodes.fib_eq h.decodes rd e₁, Decode.left_eq e₁ e₀, Decode.mid_eq e₀ e]
  exact e

noncomputable def Sig.ElimData.totFam {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ)
    (a b : Bool) : BodyFam Δ (Fin.castLE hk c) W where
  world    := W
  level    := max Δ[Fin.castLE hk c].level ℓ
  fn₁      := ⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ a)
  fn₂      := ⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ b)
  fam      := h.tot
  le       := Δ.stage_le (Fin.castLE hk c) W
  agree    := Δ.stage_agree h.adm.levels (Fin.castLE hk c)
  level_ge := le_max_left _ ℓ
  decodes _ _ rd := h.tot_dec a b rd

theorem Sig.ElimData.arg_dec {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ)
    (a b : Bool) (j : Fin (Δ (Fin.castLE hk c)).arity)
    (r : i₀ ~ i₁ ∈ₚ Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) :
    ∃ R, ⊨[W] Δ.bodyVal (Fin.castLE hk c) j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ a)) i₀
      ∼ Δ.bodyVal (Fin.castLE hk c) j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ b)) i₁
      ∈[max Δ[Fin.castLE hk c].level ℓ] R :=
  h.sound.body h.wf h.adm c.isLt (h.totFam a b) j r

theorem Sig.ElimData.tot_fib {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ)
    (a b : Bool) (r : d ~ d' ∈ₚ Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (hx : x ~ y ∈ₚ (Δ.fix (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) d) :
    Dinf.pair x p ~ Dinf.pair y q ∈ₚ h.tot d ↔
      p ~ q ∈ₚ Decode.per W (⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ d ∷ x)) (⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ d' ∷ y)) := by
  obtain ⟨R, e, hR⟩ := h.total a b r
  rw [Decode.left_eq (h.tot_dec a b r) e]
  exact hR x y p q hx

noncomputable def Sig.ElimData.pred {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ) :
    ((Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) →ₚ PER D∞) :=
  recFam (Δ.fix (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) W false
    (fun a i v => ⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ i ∷ v)) (fun a i v => Δ.recVal hk c (e a) (ρ a) i v)
    fun a b _ _ _ _ r x => have ⟨R, d⟩ := h.motive_dec a b r x; ⟨ℓ, R, d⟩

theorem Sig.ElimData.closed {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ) :
    Δ.Closed (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) h.pred := by
  have hΔ := h.wf
  have ih := h.sound
  have hW := h.adm
  have hc : (Fin.castLE hk c).val < k := c.isLt
  set c₀ := Fin.castLE hk c
  set S := Δ.stage c₀ W
  set I := Δ.idx c₀ S
  set G := h.pred
  intro i x y hr
  refine mem_recFam.mpr ⟨Sig.fix_closed hΔ ih hW hc i x y ?_, fun a b i₀ i₁ hi₀ hi₁ => ?_⟩
  · exact Sig.read_mono (X := G) hΔ ih hW hc recFam_le i x y hr
  obtain ⟨i', j, u, u', r, rfl, rfl, m⟩ := hr
  have i₀₁ : i₀ ~ i₁ ∈ₚ I := I.trans (I.symm hi₀) hi₁
  let hG := BodyFam.set Δ c₀ W G
  obtain ⟨RG, dG⟩ := ih.body hΔ hW hc hG j i₀₁
  have hsh := (ih.decodes hΔ hW hc hG j).shift r hi₁ i₀₁
  dsimp only [hG, BodyFam.set] at dG hsh
  have mG := m
  rw [hsh, Decode.per_eq dG] at mG
  obtain ⟨RT, dT⟩ := h.arg_dec a b j i₀₁
  have hact := (Sig.body_wf hΔ c₀ j).actDen_rel hΔ ih hW hc (ih.models_index hΔ hW hc i₀₁)
    hG (h.totFam a b) (by simpa [Sig.bodyVal, hG, BodyFam.set] using dG)
    (by simpa [Sig.bodyVal, Sig.ElimData.totFam] using dT)
    (f₁ := Dinf.up (Δ.recVal hk c (e a) (ρ a))) (f₂ := Dinf.up (Δ.recVal hk c (e b) (ρ b)))
    (fun d₁ d₂ v₁ v₂ rd hv => (h.tot_fib a b rd hv.1).2 (hv.2 a b d₁ d₂ (I.refl_left rd) rd))
    u u' mG
  have hρ := ((h.models a b).cons (τ := (Δ.prefix hk)[c].indexTy)
    (by simpa [Sig.eval_indexTy] using h.index) i₀₁).cons
    (by rwa [Sig.eval_argTotal Δ hk c j P (ρ a), Sig.eval_argTotal Δ hk c j P (ρ b)]) hact
  obtain ⟨_, _, dm, xm⟩ := h.methods a b j _ _ hρ
  rw [Sig.eval_methodTy Δ hk c j P (ρ a), Sig.eval_methodTy Δ hk c j P (ρ b)] at dm
  obtain ⟨RB, dB, mB⟩ :=
    Sig.read_fix (X := G) hΔ ih hW hc recFam_le j r hi₁ i₀₁ m
  let hF := BodyFam.fix hW hc
  have h₁ := (Sig.body_wf hΔ c₀ j).actDen_cancel hΔ ih hW hc (ih.models_index hΔ hW hc i₀₁)
    hF (by simpa [Sig.bodyVal, hF, BodyFam.fix] using dB)
    (f := Dinf.up (Δ.recVal hk c (e a) (ρ a))) (g := Dinf.down)
    (fun _ _ _ _ _ hv => by simpa using hv) u u' mB
  have t₁ := Sig.fix_intro hΔ ih hW hc j i₀₁ dB h₁
  have h₂ := (Sig.body_wf hΔ c₀ j).actDen_cancel hΔ ih hW hc (ih.models_index hΔ hW hc (I.symm i₀₁))
    hF (by simpa [Sig.bodyVal, hF, BodyFam.fix] using dB.symm)
    (f := Dinf.up (Δ.recVal hk c (e b) (ρ b))) (g := Dinf.down)
    (fun _ _ _ _ _ hv => by simpa using hv) u' u (RB.symm mB)
  have t₂ := Sig.fix_intro hΔ ih hW hc j i₀₁ dB h₂
  have t₃ := Sig.fix_intro hΔ ih hW hc j i₀₁ dB mB
  obtain ⟨_, dP₀⟩ := h.motive_dec a b i₀₁
    (PER.trans _ t₁ (PER.trans _ (PER.symm _ t₃) (PER.symm _ t₂)))
  obtain ⟨_, dP₁⟩ := h.motive_dec a b i₀₁ t₁
  obtain ⟨_, dP₃⟩ := h.motive_dec a b i₀₁ t₃
  beta_reduce
  rw [Sig.recVal_fix Δ hk c (e a) (ρ a) j, Sig.recVal_fix Δ hk c (e b) (ρ b) j,
    ← Decode.per_right dP₁ dP₃, ← Decode.per_left dP₀ dP₁, Decode.per_eq dP₀,
    Decode.left_eq dP₀ dm]
  exact xm

public theorem Sig.ElimData.induction {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ)
    (r : i ~ i' ∈ₚ Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (x : v ~ v' ∈ₚ (Δ.fix (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) i) (a b : Bool) :
    Δ.recVal hk c (e a) (ρ a) i v ~ Δ.recVal hk c (e b) (ρ b) i' v' ∈ₚ
      Decode.per W (⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ i ∷ v)) (⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ i' ∷ v')) :=
  (x h.pred h.closed).2 a b i i' (PER.refl_left _ r) r

@[expose]
public noncomputable def Sig.etaFam (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (hW : Δ.Admissible k W)
    (ρ : Bool → ValEnv n) : ((Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) →ₚ PER D∞) :=
  recFam (Δ.fix (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) W none
    (fun _ i _ => Dinf.mu c i)
    (fun a i v => a.elim v fun b => Δ.recVal hk c (Δ.prefix hk)[c].etaMethods (ρ b) i v)
    fun _ _ _ _ _ _ r _ => ⟨_, _, Decode.mu (hW.fixed (Fin.castLE hk c) c.isLt) le_rfl r⟩

public theorem Sig.eta_closed {Δ : Sig s} {hk : k ≤ s} {c : Fin k} (hΔ : ⊢ Δ)
    (ih : Δ.Sound (Fin.castLE hk c) (le_of_lt (Fin.castLE hk c).isLt)) (hW : Δ.Admissible k W)
    (ρ : Bool → ValEnv n) :
    Δ.Closed (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) (Δ.etaFam hk c hW ρ) := by
  have hc : (Fin.castLE hk c).val < k := c.isLt
  set c₀ := Fin.castLE hk c
  intro i x y hr
  refine mem_recFam.mpr ⟨Sig.fix_closed hΔ ih hW hc i x y ?_, fun a b i₀ i₁ hi₀ hi₁ => ?_⟩
  · exact Sig.read_mono (X := Δ.etaFam hk c hW ρ) hΔ ih hW hc recFam_le i x y hr
  obtain ⟨i', j, u, u', r, rfl, rfl, m⟩ := hr
  have i₀₁ := PER.trans _ (PER.symm _ hi₀) hi₁
  obtain ⟨RB, dB, mB⟩ :=
    Sig.read_fix (X := Δ.etaFam hk c hW ρ) hΔ ih hW hc recFam_le j r hi₁ i₀₁ m
  let hF := BodyFam.fix hW hc
  have t₃ := Sig.fix_intro hΔ ih hW hc j i₀₁ dB mB
  have dmu : ⊨[W] Dinf.mu c i₀ ∼ Dinf.mu c i₁ ∈[Δ[c₀].level]
      (Δ.fix c₀ (Δ.stage c₀ W)) i₀ :=
    Decode.mu (hW.fixed c₀ c.isLt) le_rfl i₀₁
  rw [Decode.per_eq dmu]
  refine PER.trans _ ?_ (PER.trans _ (PER.symm _ t₃) ?_)
  · cases a with
    | none => exact t₃
    | some b =>
      rw [Option.elim_some, Sig.recVal_fix Δ hk c _ (ρ b) j, Sig.eval_etaMethods Δ hk c j]
      exact Sig.fix_intro hΔ ih hW hc j i₀₁ dB <|
        (Sig.body_wf hΔ c₀ j).actDen_cancel hΔ ih hW hc (ih.models_index hΔ hW hc i₀₁)
          hF (by simpa [Sig.bodyVal, hF, BodyFam.fix] using dB)
          (g := Dinf.down) (fun _ _ _ _ _ hv => by simpa using hv) u u' mB
  · cases b with
    | none => exact t₃
    | some b =>
      rw [Option.elim_some, Sig.recVal_fix Δ hk c _ (ρ b) j, Sig.eval_etaMethods Δ hk c j]
      refine PER.symm _ (Sig.fix_intro hΔ ih hW hc j i₀₁ dB ?_)
      exact (Sig.body_wf hΔ c₀ j).actDen_cancel hΔ ih hW hc
        (ih.models_index hΔ hW hc (PER.symm _ i₀₁))
        hF (by simpa [Sig.bodyVal, hF, BodyFam.fix] using dB.symm)
        (g := Dinf.down) (fun _ _ _ _ _ hv => by simpa using hv) u' u (RB.symm mB)

public theorem Sig.ElimData.ofPair {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e₁ e₂ : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (hΔ : ⊢ Δ)
    (ih : Δ.Sound (Fin.castLE hk c) (le_of_lt (Fin.castLE hk c).isLt)) (hW : Δ.Admissible k W)
    (hρ : Δ ⊨[W] ρ₁ ≡ ρ₂ ∶ Γ)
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

end Realizability
