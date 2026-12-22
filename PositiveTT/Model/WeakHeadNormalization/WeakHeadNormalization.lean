module

public import PositiveTT.OperationalSemantics.HeadReduction
public import PositiveTT.Typing.Typing
import PositiveTT.Model.WeakHeadNormalization.Soundness
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

open WeakHeadNormalization

public theorem DefEq.whnf (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ t ∶ τ) :
    ∃ v, (Δ ⊢ t ⟶ₕ* v) ∧ v.IsWhnf ∧ Δ ∣ Γ ⊢ t ≡ v ∶ τ :=
  have ⟨_, _, d, r⟩ := h.valid_id hΔ hΓ
  have ⟨v, hv, i⟩ := d.saturated.whnf r
  ⟨v, hv.1, i, hv.2⟩

theorem DefEq.decode (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ τ₁ ≡ τ₂ ∶ 𝓤 ℓ) :
    ∃ R, Δ ⊨[Sig.world Δ Γ Set.univ] τ₁ ∼ τ₂ ∈[ℓ] R := by
  obtain ⟨_, _, d, r⟩ := h.valid_id hΔ hΓ
  obtain rfl := d.univ_eq
  exact Universe.iff.mp r

public theorem DefEq.pi_injective (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ Π̶ τ₁ υ₁ ≡ Π̶ τ₂ υ₂ ∶ 𝓤 ℓ) :
    (Δ ∣ Γ ⊢ τ₁ ≡ τ₂ ∶ 𝓤 ℓ) ∧ Δ ∣ Γ ∷ τ₁ ⊢ υ₁ ≡ υ₂ ∶ 𝓤 ℓ := by
  obtain ⟨_, d⟩ := h.decode hΔ hΓ
  obtain ⟨_, _, dom, -, -⟩ := d.pi_inv
  refine ⟨dom.escape, ?_⟩
  obtain ⟨_, d⟩ := (h.weaken (υ := τ₁)).decode hΔ (.cons hΓ dom.escape.wf_left)
  obtain ⟨_, _, dom, cod, -⟩ := d.pi_inv
  have h₀ := dom.saturated.neutral (.var .here) (.var 0) (.var 0)
  simpa [Tm.rename_succ_lift_subst1] using (cod _ _ h₀).escape

public theorem DefEq.sigma_injective (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ)
    (h : Δ ∣ Γ ⊢ Σ̶ τ₁ υ₁ ≡ Σ̶ τ₂ υ₂ ∶ 𝓤 ℓ) :
    (Δ ∣ Γ ⊢ τ₁ ≡ τ₂ ∶ 𝓤 ℓ) ∧ Δ ∣ Γ ∷ τ₁ ⊢ υ₁ ≡ υ₂ ∶ 𝓤 ℓ := by
  obtain ⟨_, d⟩ := h.decode hΔ hΓ
  obtain ⟨_, _, dom, -, -⟩ := d.sigma_inv
  refine ⟨dom.escape, ?_⟩
  obtain ⟨_, d⟩ := (h.weaken (υ := τ₁)).decode hΔ (.cons hΓ dom.escape.wf_left)
  obtain ⟨_, _, dom, cod, -⟩ := d.sigma_inv
  have h₀ := dom.saturated.neutral (.var .here) (.var 0) (.var 0)
  simpa [Tm.rename_succ_lift_subst1] using (cod _ _ h₀).escape

public theorem DefEq.id_injective (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ)
    (h : Δ ∣ Γ ⊢ Id τ₁ a₁ b₁ ≡ Id τ₂ a₂ b₂ ∶ 𝓤 ℓ) :
    (Δ ∣ Γ ⊢ τ₁ ≡ τ₂ ∶ 𝓤 ℓ) ∧ (Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ τ₁) ∧ Δ ∣ Γ ⊢ b₁ ≡ b₂ ∶ τ₁ := by
  obtain ⟨_, d⟩ := h.decode hΔ hΓ
  obtain ⟨_, dτ, ra, rb, -⟩ := d.id_inv
  exact ⟨dτ.escape, dτ.saturated.escape ra, dτ.saturated.escape rb⟩

public theorem DefEq.mu_injective (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ)
    (h : Δ ∣ Γ ⊢ μ c i₁ ≡ μ c i₂ ∶ 𝓤 ℓ) : Δ ∣ Γ ⊢ i₁ ≡ i₂ ∶ Δ[c].indexTy := by
  have sound := Sig.sound hΔ hΓ c Set.univ trivial fun _ _ => trivial
  obtain ⟨_, d⟩ := h.decode hΔ hΓ
  obtain ⟨_, _, entry, r, -⟩ := d.mu_inv
  cases (Sig.world_apply Δ Γ sound.mem).symm.trans entry
  exact sound.index_world.saturated.escape r

public theorem DefEq.mu_code_injective (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ)
    (h : Δ ∣ Γ ⊢ μ c₁ i₁ ≡ μ c₂ i₂ ∶ 𝓤 ℓ) : c₁ = c₂ := by
  obtain ⟨_, d⟩ := h.decode hΔ hΓ
  obtain ⟨_, _, _, h, -⟩ := DecodeAt.mu_left d .refl
  cases h.right.1.intro_unique .refl (.mu _ _) (.mu _ _)
  rfl

public theorem DefEq.eq_univ (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ τ ≡ 𝓤 i ∶ 𝓤 ℓ)
    (hτ : τ.IsIntro) : τ = 𝓤 i :=
  have ⟨_, d⟩ := h.symm.decode hΔ hΓ
  have ⟨_, h, _⟩ := DecodeAt.univ_left d .refl
  HeadSteps.intro_unique .refl h.right.1 hτ (.univ _)
