module

public import PositiveTT.Model.WeakHeadNormalization.World
public import PositiveTT.Typing.Substitution
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.Congruence
import PositiveTT.Typing.Regularity
import PositiveTT.Typing.TypingProperties

namespace WeakHeadNormalization

open WeakHeadNormalization

@[expose]
public def Models (Δ : Sig s) {Ψ : Ctx s m} (W : World Ψ) (σ₁ σ₂ : Subst n m s) (Γ : Ctx s n) :
    Prop :=
  ∀ x τ, Γ ∋ x ∶ τ → ∃ ℓ R, (Δ ⊨[W] τ.subst σ₁ ∼ τ.subst σ₂ ∈[ℓ] R) ∧ σ₁ x ~ σ₂ x ∈ₚ R

scoped notation:40 Δ:41 " ⊨[" W "] " σ₁:51 " ≡ " σ₂:51 " ∶ " Γ:41 => Models Δ W σ₁ σ₂ Γ

@[expose]
public def ValidIn (Δ : Sig s) {Ψ : Ctx s m} (W : World Ψ) (Γ : Ctx s n) (t t' τ : Tm s n) : Prop :=
  ∀ σ₁ σ₂, (Δ ⊨[W] σ₁ ≡ σ₂ ∶ Γ) →
    ∃ ℓ R, (Δ ⊨[W] τ.subst σ₁ ∼ τ.subst σ₂ ∈[ℓ] R) ∧ t.subst σ₁ ~ t'.subst σ₂ ∈ₚ R

scoped notation:40 Δ:41 " ∣ " Γ:41 " ⊨[" W "] " t:42 " ≡ " t':42 " ∶ " τ:42 => ValidIn Δ W Γ t t' τ

public theorem Models.nil : Δ ⊨[W] σ₁ ≡ σ₂ ∶ ∅ := fun _ _ h => nomatch h

public theorem Models.cons (hσ : Δ ⊨[W] σ₁ ≡ σ₂ ∶ Γ)
    (d : Δ ⊨[W] τ.subst σ₁ ∼ τ.subst σ₂ ∈[ℓ] R) (r : a₁ ~ a₂ ∈ₚ R) :
    Δ ⊨[W] σ₁.extend a₁ ≡ σ₂.extend a₂ ∶ Γ ∷ τ := fun _ _ hx => by
  rcases hx.inv rfl with ⟨rfl, rfl⟩ | ⟨_, _, rfl, rfl, hy⟩
  · exact ⟨ℓ, R, by simpa using d, by simpa using r⟩
  · simpa using hσ _ _ hy

public theorem Models.symm (hσ : Δ ⊨[W] σ₁ ≡ σ₂ ∶ Γ) : Δ ⊨[W] σ₂ ≡ σ₁ ∶ Γ := fun _ _ hx =>
  have ⟨ℓ, R, d, r⟩ := hσ _ _ hx
  ⟨ℓ, R, d.symm, R.symm r⟩

public theorem Models.refl_left (hσ : Δ ⊨[W] σ₁ ≡ σ₂ ∶ Γ) : Δ ⊨[W] σ₁ ≡ σ₁ ∶ Γ := fun _ _ hx =>
  have ⟨ℓ, R, d, r⟩ := hσ _ _ hx
  ⟨ℓ, R, d.trans d.symm, R.refl_left r⟩

public theorem Models.refl_right (hσ : Δ ⊨[W] σ₁ ≡ σ₂ ∶ Γ) : Δ ⊨[W] σ₂ ≡ σ₂ ∶ Γ :=
  hσ.symm.refl_left

public theorem Models.conv {W : World Ψ} (hσ : Δ ⊨[W] σ₁ ≡ σ₂ ∶ Γ) (hx : Γ ∋ x ∶ τ) :
    Δ ∣ Ψ ⊢ σ₁ x ≡ σ₂ x ∶ τ.subst σ₁ :=
  have ⟨_, _, d, r⟩ := hσ _ _ hx
  d.saturated.escape r

public theorem Models.left {W : World Ψ} (hσ : Δ ⊨[W] σ₁ ≡ σ₂ ∶ Γ) : Subst.WellTyped Δ σ₁ Γ Ψ :=
  .intro fun _ _ hx => (hσ.conv hx).wf_left

public theorem Models.right {W : World Ψ} (hσ : Δ ⊨[W] σ₁ ≡ σ₂ ∶ Γ) : Subst.WellTyped Δ σ₂ Γ Ψ :=
  hσ.symm.left

public theorem Models.congr {W : World Ψ} (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ t ≡ t' ∶ τ)
    (hσ : Δ ⊨[W] σ₁ ≡ σ₂ ∶ Γ) : Δ ∣ Ψ ⊢ t.subst σ₁ ≡ t'.subst σ₂ ∶ τ.subst σ₁ :=
  have ⟨_, hτ⟩ := h.type_wf hΔ hΓ
  (h.subst hσ.left).trans (DefEq.subst_congr hΓ hτ h.wf_right hσ.left hσ.right hσ.conv)

public theorem ValidIn.symm (h : Δ ∣ Γ ⊨[W] t₁ ≡ t₂ ∶ τ) : Δ ∣ Γ ⊨[W] t₂ ≡ t₁ ∶ τ := fun _ _ hσ =>
  have ⟨ℓ, R, d, r⟩ := h _ _ hσ.symm
  ⟨ℓ, R, d.symm, R.symm r⟩

public theorem ValidIn.trans (h₁ : Δ ∣ Γ ⊨[W] t₁ ≡ t₂ ∶ τ) (h₂ : Δ ∣ Γ ⊨[W] t₂ ≡ t₃ ∶ τ) :
    Δ ∣ Γ ⊨[W] t₁ ≡ t₃ ∶ τ := fun _ _ hσ => by
  obtain ⟨ℓ, R, d, r₁⟩ := h₁ _ _ hσ
  obtain ⟨_, _, d', r₂⟩ := h₂ _ _ hσ.refl_right
  obtain rfl := d.mid_eq d'
  exact ⟨ℓ, R, d, R.trans r₁ r₂⟩

public theorem ValidIn.refl_left (h : Δ ∣ Γ ⊨[W] t₁ ≡ t₂ ∶ τ) : Δ ∣ Γ ⊨[W] t₁ ≡ t₁ ∶ τ :=
  h.trans h.symm

public theorem ValidIn.refl_right (h : Δ ∣ Γ ⊨[W] t₁ ≡ t₂ ∶ τ) : Δ ∣ Γ ⊨[W] t₂ ≡ t₂ ∶ τ :=
  h.symm.trans h

public theorem ValidIn.types (h : Δ ∣ Γ ⊨[W] τ₁ ≡ τ₂ ∶ 𝓤 ℓ) (hσ : Δ ⊨[W] σ₁ ≡ σ₂ ∶ Γ) :
    ∃ R, Δ ⊨[W] τ₁.subst σ₁ ∼ τ₂.subst σ₂ ∈[ℓ] R := by
  obtain ⟨_, _, d, r⟩ := h _ _ hσ
  obtain rfl := Decode.univ_eq d
  exact Universe.iff.mp r

public theorem ValidIn.of_type {τ₁ τ₂ : Tm s n} (h : ∀ σ₁ σ₂, (Δ ⊨[W] σ₁ ≡ σ₂ ∶ Γ) →
    ∃ R, Δ ⊨[W] τ₁.subst σ₁ ∼ τ₂.subst σ₂ ∈[ℓ] R) : Δ ∣ Γ ⊨[W] τ₁ ≡ τ₂ ∶ 𝓤 ℓ :=
  fun _ _ hσ => ⟨_, _, Decode.univ Δ W ℓ, Universe.iff.mpr (h _ _ hσ)⟩

public theorem ValidIn.conv (h : Δ ∣ Γ ⊨[W] t₁ ≡ t₂ ∶ τ₁) (hτ : Δ ∣ Γ ⊨[W] τ₁ ≡ τ₂ ∶ 𝓤 ℓ) :
    Δ ∣ Γ ⊨[W] t₁ ≡ t₂ ∶ τ₂ := fun _ _ hσ => by
  obtain ⟨_, _, d, r⟩ := h _ _ hσ
  obtain ⟨_, d₁⟩ := hτ.types hσ
  obtain ⟨_, d₂⟩ := hτ.refl_right.types hσ
  obtain rfl := d.left_eq d₁
  obtain rfl := d₁.right_eq d₂
  exact ⟨_, _, d₂, r⟩

public theorem ValidIn.step {Ψ : Ctx s m} {W : World Ψ} (h : Δ ∣ Γ ⊢ t ≡ t' ∶ τ)
    (hs : ∀ σ : Subst _ m _, Δ ⊢ t.subst σ ⟶ₕ t'.subst σ) (v : Δ ∣ Γ ⊨[W] t' ≡ t' ∶ τ) :
    Δ ∣ Γ ⊨[W] t ≡ t' ∶ τ := fun _ _ hσ =>
  have ⟨ℓ, R, d, r⟩ := v _ _ hσ
  ⟨ℓ, R, d, d.saturated.expand (.step (h.subst hσ.left) (hs _)) r⟩

public theorem ValidIn.unstep {Ψ : Ctx s m} {W : World Ψ} (h : Δ ∣ Γ ⊢ t ≡ t' ∶ τ)
    (hs : ∀ σ : Subst _ m _, Δ ⊢ t.subst σ ⟶ₕ t'.subst σ) (v : Δ ∣ Γ ⊨[W] t ≡ t ∶ τ) :
    Δ ∣ Γ ⊨[W] t ≡ t' ∶ τ := fun _ _ hσ =>
  have ⟨ℓ, R, d, r⟩ := v.symm _ _ hσ
  ⟨ℓ, R, d, R.symm (d.symm.saturated.reduce (.step (h.subst hσ.right) (hs _)) (R.symm r))⟩

end WeakHeadNormalization
