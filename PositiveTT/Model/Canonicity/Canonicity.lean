module

public import PositiveTT.OperationalSemantics.HeadReduction
public import PositiveTT.Typing.Typing
import PositiveTT.Model.Canonicity.Soundness
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

open Canonicity

public theorem DefEq.canonicity_whnf {j : Tm s 0} (hΔ : ⊢ Δ) (h : Δ ∣ ∅ ⊢ t ∶ μ c j) :
    ∃ k : Fin Δ[c].arity, ∃ u, (Δ ⊢ t ⟶ₕ* Tm.ctor c k u) ∧ Δ ∣ ∅ ⊢ t ≡ Tm.ctor c k u ∶ μ c j := by
  have sound := Sig.sound hΔ c Set.univ trivial fun _ _ => trivial
  obtain ⟨_, _, d, r⟩ := DefEq.valid hΔ .nil h Subst.id Subst.id .nil
  simp at d r
  obtain ⟨_, _, entry, -, rfl⟩ := d.mu_inv
  cases (Sig.world_apply Δ sound.mem).symm.trans entry
  obtain ⟨_, _, hx, -, -, -, -, m⟩ := r
  obtain ⟨k, u, _, rfl, -⟩ := sound.fix_cases m
  exact ⟨k, u, hx⟩

public theorem DefEq.canonicity_judgmental {j : Tm s 0} (hΔ : ⊢ Δ) (h : Δ ∣ ∅ ⊢ t ∶ μ c j) :
    ∃ k u, (Δ ⊢ t ⟶ₕ* Tm.ctor c k u) ∧ Δ ∣ ∅ ⊢ t ≡ Tm.ctor c k u ∶ μ c j :=
  have ⟨k, v, h⟩ := h.canonicity_whnf hΔ
  ⟨k, v, h⟩

theorem DefEq.decode (hΔ : ⊢ Δ) (h : Δ ∣ ∅ ⊢ τ₁ ≡ τ₂ ∶ 𝓤 ℓ) :
    ∃ R, Δ ⊨[Sig.world Δ Set.univ] τ₁ ∼ τ₂ ∈[ℓ] R := by
  simpa using (DefEq.valid hΔ .nil h).types (σ₁ := Subst.id) (σ₂ := Subst.id) .nil

public theorem DefEq.pi_injective_closed (hΔ : ⊢ Δ) (h : Δ ∣ ∅ ⊢ Π̶ τ₁ υ₁ ≡ Π̶ τ₂ υ₂ ∶ 𝓤 ℓ) :
    (Δ ∣ ∅ ⊢ τ₁ ≡ τ₂ ∶ 𝓤 ℓ) ∧
      ∀ a₁ a₂, (Δ ∣ ∅ ⊢ a₁ ≡ a₂ ∶ τ₁) → Δ ∣ ∅ ⊢ υ₁ [/ a₁ ] ≡ υ₂ [/ a₂ ] ∶ 𝓤 ℓ := by
  obtain ⟨_, d⟩ := h.decode hΔ
  obtain ⟨_, _, dom, cod, -⟩ := d.pi_inv
  refine ⟨dom.escape, fun a₁ a₂ ha => ?_⟩
  obtain ⟨_, _, e, r⟩ := DefEq.valid hΔ .nil ha Subst.id Subst.id .nil
  obtain rfl := dom.left_eq (by simpa using e)
  exact (cod _ _ (by simpa using r)).escape

public theorem DefEq.sigma_injective_closed (hΔ : ⊢ Δ) (h : Δ ∣ ∅ ⊢ Σ̶ τ₁ υ₁ ≡ Σ̶ τ₂ υ₂ ∶ 𝓤 ℓ) :
    (Δ ∣ ∅ ⊢ τ₁ ≡ τ₂ ∶ 𝓤 ℓ) ∧
      ∀ a₁ a₂, (Δ ∣ ∅ ⊢ a₁ ≡ a₂ ∶ τ₁) → Δ ∣ ∅ ⊢ υ₁ [/ a₁ ] ≡ υ₂ [/ a₂ ] ∶ 𝓤 ℓ := by
  obtain ⟨_, d⟩ := h.decode hΔ
  obtain ⟨_, _, dom, cod, -⟩ := d.sigma_inv
  refine ⟨dom.escape, fun a₁ a₂ ha => ?_⟩
  obtain ⟨_, _, e, r⟩ := DefEq.valid hΔ .nil ha Subst.id Subst.id .nil
  obtain rfl := dom.left_eq (by simpa using e)
  exact (cod _ _ (by simpa using r)).escape

public theorem DefEq.id_injective_closed (hΔ : ⊢ Δ) (h : Δ ∣ ∅ ⊢ Id τ₁ a₁ b₁ ≡ Id τ₂ a₂ b₂ ∶ 𝓤 ℓ) :
    (Δ ∣ ∅ ⊢ τ₁ ≡ τ₂ ∶ 𝓤 ℓ) ∧ (Δ ∣ ∅ ⊢ a₁ ≡ a₂ ∶ τ₁) ∧ Δ ∣ ∅ ⊢ b₁ ≡ b₂ ∶ τ₁ := by
  obtain ⟨_, d⟩ := h.decode hΔ
  obtain ⟨_, dτ, ra, rb, -⟩ := d.id_inv
  exact ⟨dτ.escape, dτ.saturated.escape ra, dτ.saturated.escape rb⟩

public theorem DefEq.mu_injective_closed (hΔ : ⊢ Δ) (h : Δ ∣ ∅ ⊢ μ c i₁ ≡ μ c i₂ ∶ 𝓤 ℓ) :
    Δ ∣ ∅ ⊢ i₁ ≡ i₂ ∶ Δ[c].indexTy := by
  have sound := Sig.sound hΔ c Set.univ trivial fun _ _ => trivial
  obtain ⟨_, d⟩ := h.decode hΔ
  obtain ⟨_, _, entry, r, -⟩ := d.mu_inv
  cases (Sig.world_apply Δ sound.mem).symm.trans entry
  exact sound.index_world.saturated.escape r

public theorem DefEq.id_reflection_closed (hΔ : ⊢ Δ) (h : Δ ∣ ∅ ⊢ p ∶ Id τ a b) :
    (Δ ⊢ p ⟶ₕ* refl) ∧ Δ ∣ ∅ ⊢ a ≡ b ∶ τ := by
  obtain ⟨_, _, d, r⟩ := DefEq.valid hΔ .nil h Subst.id Subst.id .nil
  simp at d r
  obtain ⟨_, dτ, -, -, rfl⟩ := d.id_inv
  obtain ⟨_, _, hx, -, -, -, -, rfl, -, m⟩ := r
  exact ⟨hx.1, dτ.saturated.escape m⟩

public theorem DefEq.empty_closed {j : Tm s 0} (hΔ : ⊢ Δ) (h₀ : Δ[c].arity = 0) :
    ¬ Δ ∣ ∅ ⊢ t ∶ μ c j := fun h =>
  have ⟨k, _⟩ := h.canonicity_whnf hΔ
  absurd k.isLt (by omega)
