module

public import PositiveTT.Model.Normalization.World
public import PositiveTT.Typing.Typing
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

namespace Normalization

open Normalization

@[expose]
public def Models (Δ : ActionEnv s) (W : World) (ρ₁ ρ₂ : ValEnv n) (Γ : Ctx s n) : Prop :=
  ∀ i τ, (Γ ∋ i ∶ τ) → ∃ k R, (⊨[W] ⟦ Δ ∣ τ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ τ ⟧ᵈ ρ₂ ∈[k] R) ∧
    ρ₁.get i ~ ρ₂.get i ∈ₚ R

scoped notation:40 Δ:41 " ⊨[" W "] " ρ₁:51 " ≡ " ρ₂:51 " ∶ " Γ:41 => Models Δ W ρ₁ ρ₂ Γ

@[expose]
public def ValidIn (Δ : ActionEnv s) (W : World) (Γ : Ctx s n) (t t' τ : Tm s n) : Prop :=
  ∀ ρ₁ ρ₂, (Δ ⊨[W] ρ₁ ≡ ρ₂ ∶ Γ) → ∃ k R,
    (⊨[W] ⟦ Δ ∣ τ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ τ ⟧ᵈ ρ₂ ∈[k] R) ∧ ⟦ Δ ∣ t ⟧ᵈ ρ₁ ~ ⟦ Δ ∣ t' ⟧ᵈ ρ₂ ∈ₚ R

scoped notation:40 Δ:41 " ∣ " Γ:41 " ⊨[" W "] " t:42 " ≡ " t':42 " ∶ " τ:42 =>
  ValidIn Δ W Γ t t' τ

@[expose]
public def Sig.Valid (Δ : Sig s) (k : Nat) (Γ : Ctx k n) (t t' τ : Tm k n) : Prop :=
  ∀ W, Δ.Admissible k W → Δ ∣ Γ ⊨[W] t ≡ t' ∶ τ

@[expose]
public def Sig.Sound (Δ : Sig s) (k : Nat) (hk : k ≤ s) : Prop :=
  ∀ n (Γ : Ctx k n) (t t' τ : Tm k n), (Δ.prefix hk ∣ Γ ⊢ t ≡ t' ∶ τ) → Δ.Valid k Γ t t' τ

public theorem Models.nil (Δ : ActionEnv s) (W : World) (ρ₁ ρ₂ : ValEnv 0) :
    Δ ⊨[W] ρ₁ ≡ ρ₂ ∶ (∅ : Ctx s 0) :=
  fun i => i.elim0

public theorem Models.cons (hρ : Δ ⊨[W] ρ₁ ≡ ρ₂ ∶ Γ)
    (d : ⊨[W] ⟦ Δ ∣ τ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ τ ⟧ᵈ ρ₂ ∈[k] R) (r : a₁ ~ a₂ ∈ₚ R) :
    Δ ⊨[W] ρ₁ ∷ a₁ ≡ ρ₂ ∷ a₂ ∶ Γ ∷ τ := by
  intro i υ hl
  rcases hl.inv rfl with ⟨rfl, rfl⟩ | ⟨j, _, rfl, rfl, hj⟩
  · exact ⟨k, R, by simpa using d, by simpa using r⟩
  · obtain ⟨k', R', d', r'⟩ := hρ j _ hj
    exact ⟨k', R', by simpa using d', by simpa using r'⟩

public theorem Models.symm (hρ : Δ ⊨[W] ρ₁ ≡ ρ₂ ∶ Γ) : Δ ⊨[W] ρ₂ ≡ ρ₁ ∶ Γ := by
  intro i τ hl
  obtain ⟨k, R, d, r⟩ := hρ i τ hl
  exact ⟨k, R, d.symm, R.symm r⟩

public theorem Models.refl_left (hρ : Δ ⊨[W] ρ₁ ≡ ρ₂ ∶ Γ) : Δ ⊨[W] ρ₁ ≡ ρ₁ ∶ Γ := by
  intro i τ hl
  obtain ⟨k, R, d, r⟩ := hρ i τ hl
  exact ⟨max k k, R, d.trans d.symm, R.refl_left r⟩

public theorem ValidIn.symm (h : Δ ∣ Γ ⊨[W] t ≡ t' ∶ τ) : Δ ∣ Γ ⊨[W] t' ≡ t ∶ τ := by
  intro ρ₁ ρ₂ hρ
  obtain ⟨k, R, d, r⟩ := h ρ₂ ρ₁ hρ.symm
  exact ⟨k, R, d.symm, R.symm r⟩

public theorem ValidIn.trans (h₁ : Δ ∣ Γ ⊨[W] t₁ ≡ t₂ ∶ τ) (h₂ : Δ ∣ Γ ⊨[W] t₂ ≡ t₃ ∶ τ) :
    Δ ∣ Γ ⊨[W] t₁ ≡ t₃ ∶ τ := by
  intro ρ₁ ρ₂ hρ
  obtain ⟨k, R, d, r₁⟩ := h₁ ρ₁ ρ₂ hρ
  obtain ⟨_, _, d', r₂⟩ := h₂ ρ₂ ρ₂ hρ.symm.refl_left
  obtain rfl := Decode.mid_eq d d'
  exact ⟨k, R, d, R.trans r₁ r₂⟩

public theorem ValidIn.diag (h : Δ ∣ Γ ⊨[W] t ≡ t' ∶ τ) (hρ : Δ ⊨[W] ρ₁ ≡ ρ₂ ∶ Γ) :
    ∃ k R, (⊨[W] ⟦ Δ ∣ τ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ τ ⟧ᵈ ρ₂ ∈[k] R) ∧
      (⟦ Δ ∣ t ⟧ᵈ ρ₁ ~ ⟦ Δ ∣ t' ⟧ᵈ ρ₂ ∈ₚ R) ∧ (⟦ Δ ∣ t ⟧ᵈ ρ₁ ~ ⟦ Δ ∣ t ⟧ᵈ ρ₂ ∈ₚ R) ∧
      (⟦ Δ ∣ t' ⟧ᵈ ρ₁ ~ ⟦ Δ ∣ t' ⟧ᵈ ρ₂ ∈ₚ R) := by
  obtain ⟨k, R, d, r⟩ := h ρ₁ ρ₂ hρ
  obtain ⟨_, _, d₁, r₁⟩ := h ρ₁ ρ₁ hρ.refl_left
  obtain ⟨_, _, d₂, r₂⟩ := h ρ₂ ρ₂ hρ.symm.refl_left
  obtain rfl := Decode.left_eq d d₁
  obtain rfl := Decode.mid_eq d d₂
  exact ⟨k, R, d, r, R.trans r (R.symm r₂), R.trans (R.symm r₁) r⟩

public theorem ValidIn.types (h : Δ ∣ Γ ⊨[W] τ ≡ τ' ∶ 𝓤 ℓ) (hρ : Δ ⊨[W] ρ₁ ≡ ρ₂ ∶ Γ) :
    (∃ R, ⊨[W] ⟦ Δ ∣ τ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ τ' ⟧ᵈ ρ₂ ∈[ℓ] R) ∧
    (∃ R, ⊨[W] ⟦ Δ ∣ τ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ τ ⟧ᵈ ρ₂ ∈[ℓ] R) ∧
    (∃ R, ⊨[W] ⟦ Δ ∣ τ' ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ τ' ⟧ᵈ ρ₂ ∈[ℓ] R) := by
  obtain ⟨_, R, d, r, r₁, r₂⟩ := h.diag hρ
  obtain rfl := Decode.univ_eq (by simpa using d)
  exact ⟨Universe.rel_iff.mp r, Universe.rel_iff.mp r₁, Universe.rel_iff.mp r₂⟩

public theorem ValidIn.ne_bot (h : Δ ∣ Γ ⊨[W] t ≡ t' ∶ τ) (hW : W.Good)
    (hρ : Δ ⊨[W] ρ₁ ≡ ρ₂ ∶ Γ) : ⟦ Δ ∣ t ⟧ᵈ ρ₁ ≠ ⊥ ∧ ⟦ Δ ∣ t' ⟧ᵈ ρ₂ ≠ ⊥ := by
  obtain ⟨_, _, d, r⟩ := h ρ₁ ρ₂ hρ
  exact d.ne_bot hW r

public theorem Models.ne (hW : W.Good) (hΓ : ∀ i τ, (Γ ∋ i ∶ τ) →
      ∃ k R, ⊨[W] ⟦ Δ ∣ τ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ τ ⟧ᵈ ρ₂ ∈[k] R)
    (h₁ : ∀ i, ρ₁.get i = Dinf.ne) (h₂ : ∀ i, ρ₂.get i = Dinf.ne) :
    Δ ⊨[W] ρ₁ ≡ ρ₂ ∶ Γ := by
  intro i τ hl
  obtain ⟨k, R, d⟩ := hΓ i τ hl
  exact ⟨k, R, d, by simpa [h₁ i, h₂ i] using d.ne_mem hW⟩

public theorem Decode.strict_pi_inv {Δ : ActionEnv s}
    (h : ⊨[W] ⟦ Δ ∣ Π̶ τ υ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ Π̶ τ' υ' ⟧ᵈ ρ₂ ∈[ℓ] R) :
    ∃ A, ∃ F : A →ₚ PER D∞, (⊨[W] ⟦ Δ ∣ τ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ τ' ⟧ᵈ ρ₂ ∈[ℓ] A) ∧
      (∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → ⊨[W] ⟦ Δ ∣ υ ⟧ᵈ (ρ₁ ∷ a₁) ∼ ⟦ Δ ∣ υ' ⟧ᵈ (ρ₂ ∷ a₂) ∈[ℓ] F a₁) ∧
      R = PiRel Dinf.appNe A F := by
  simp at h
  exact Decode.pi_inv (Decode.unseq_right (Decode.unseq_right
    (Decode.unseq_left (Decode.unseq_left h))))

public theorem Decode.strict_sigma_inv {Δ : ActionEnv s}
    (h : ⊨[W] ⟦ Δ ∣ Σ̶ τ υ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ Σ̶ τ' υ' ⟧ᵈ ρ₂ ∈[ℓ] R) :
    ∃ A, ∃ F : A →ₚ PER D∞, (⊨[W] ⟦ Δ ∣ τ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ τ' ⟧ᵈ ρ₂ ∈[ℓ] A) ∧
      (∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → ⊨[W] ⟦ Δ ∣ υ ⟧ᵈ (ρ₁ ∷ a₁) ∼ ⟦ Δ ∣ υ' ⟧ᵈ (ρ₂ ∷ a₂) ∈[ℓ] F a₁) ∧
      R = SigmaRel Dinf.fstNe Dinf.sndNe A F := by
  simp at h
  exact Decode.sigma_inv (Decode.unseq_right (Decode.unseq_right
    (Decode.unseq_left (Decode.unseq_left h))))

public theorem Decode.strict_pi {Δ : ActionEnv s}
    {F : A →ₚ PER D∞} (hW : W.Good) (dom : ⊨[W] ⟦ Δ ∣ τ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ τ' ⟧ᵈ ρ₂ ∈[ℓ] A)
    (cod : ∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → ⊨[W] ⟦ Δ ∣ υ ⟧ᵈ (ρ₁ ∷ a₁) ∼ ⟦ Δ ∣ υ' ⟧ᵈ (ρ₂ ∷ a₂) ∈[ℓ] F a₁) :
    ⊨[W] ⟦ Δ ∣ Π̶ τ υ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ Π̶ τ' υ' ⟧ᵈ ρ₂ ∈[ℓ] PiRel Dinf.appNe A F := by
  have dne := cod _ _ (dom.ne_mem hW)
  simp [dom.left_ne_bot.1, dom.left_ne_bot.2, dne.left_ne_bot.1, dne.left_ne_bot.2]
  exact DecodeAt.pi dom cod

public theorem Decode.strict_sigma {Δ : ActionEnv s}
    {F : A →ₚ PER D∞} (hW : W.Good) (dom : ⊨[W] ⟦ Δ ∣ τ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ τ' ⟧ᵈ ρ₂ ∈[ℓ] A)
    (cod : ∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → ⊨[W] ⟦ Δ ∣ υ ⟧ᵈ (ρ₁ ∷ a₁) ∼ ⟦ Δ ∣ υ' ⟧ᵈ (ρ₂ ∷ a₂) ∈[ℓ] F a₁) :
    ⊨[W] ⟦ Δ ∣ Σ̶ τ υ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ Σ̶ τ' υ' ⟧ᵈ ρ₂ ∈[ℓ] SigmaRel Dinf.fstNe Dinf.sndNe A F := by
  have dne := cod _ _ (dom.ne_mem hW)
  simp [dom.left_ne_bot.1, dom.left_ne_bot.2, dne.left_ne_bot.1, dne.left_ne_bot.2]
  exact DecodeAt.sigma dom cod

public theorem Decode.pi_eval (hW : W.Good) (dom : ⊨[W] ⟦ Δ ∣ τ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ τ' ⟧ᵈ ρ₂ ∈[k] A)
    (cod : ∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A →
      ∃ R, ⊨[W] ⟦ Δ ∣ υ ⟧ᵈ (ρ₁ ∷ a₁) ∼ ⟦ Δ ∣ υ' ⟧ᵈ (ρ₂ ∷ a₂) ∈[k] R) :
    ∃ F : A →ₚ PER D∞, (⊨[W] ⟦ Δ ∣ Π̶ τ υ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ Π̶ τ' υ' ⟧ᵈ ρ₂ ∈[k] PiRel Dinf.appNe A F) ∧
      ∀ a₁ a₂ k' R, a₁ ~ a₂ ∈ₚ A →
        (⊨[W] ⟦ Δ ∣ υ ⟧ᵈ (ρ₁ ∷ a₁) ∼ ⟦ Δ ∣ υ' ⟧ᵈ (ρ₂ ∷ a₂) ∈[k'] R) → F a₁ = R := by
  have fibers : Decodes W A (fun a => ⟦ Δ ∣ υ ⟧ᵈ (ρ₁ ∷ a)) (fun a => ⟦ Δ ∣ υ' ⟧ᵈ (ρ₂ ∷ a)) := by
    intro a₁ a₂ r
    obtain ⟨R, d⟩ := cod a₁ a₂ r
    exact ⟨k, R, d⟩
  refine ⟨fibers.fam, ?_, fun _ _ _ _ r d => fibers.fib_eq r d⟩
  refine Decode.strict_pi hW dom fun a₁ a₂ r => ?_
  obtain ⟨_, d⟩ := cod a₁ a₂ r
  rw [fibers.fib_eq r d]
  exact d

public theorem Decode.sigma_eval (hW : W.Good)
    (dom : ⊨[W] ⟦ Δ ∣ τ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ τ' ⟧ᵈ ρ₂ ∈[k] A)
    (cod : ∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A →
      ∃ R, ⊨[W] ⟦ Δ ∣ υ ⟧ᵈ (ρ₁ ∷ a₁) ∼ ⟦ Δ ∣ υ' ⟧ᵈ (ρ₂ ∷ a₂) ∈[k] R) :
    ∃ F : A →ₚ PER D∞,
      (⊨[W] ⟦ Δ ∣ Σ̶ τ υ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ Σ̶ τ' υ' ⟧ᵈ ρ₂ ∈[k] SigmaRel Dinf.fstNe Dinf.sndNe A F) ∧
      ∀ a₁ a₂ k' R, a₁ ~ a₂ ∈ₚ A →
        (⊨[W] ⟦ Δ ∣ υ ⟧ᵈ (ρ₁ ∷ a₁) ∼ ⟦ Δ ∣ υ' ⟧ᵈ (ρ₂ ∷ a₂) ∈[k'] R) → F a₁ = R := by
  have fibers : Decodes W A (fun a => ⟦ Δ ∣ υ ⟧ᵈ (ρ₁ ∷ a)) (fun a => ⟦ Δ ∣ υ' ⟧ᵈ (ρ₂ ∷ a)) := by
    intro a₁ a₂ r
    obtain ⟨R, d⟩ := cod a₁ a₂ r
    exact ⟨k, R, d⟩
  refine ⟨fibers.fam, ?_, fun _ _ _ _ r d => fibers.fib_eq r d⟩
  refine Decode.strict_sigma hW dom fun a₁ a₂ r => ?_
  obtain ⟨_, d⟩ := cod a₁ a₂ r
  rw [fibers.fib_eq r d]
  exact d

public theorem Decode.pi_exists (hW : W.Good) (dom : ⊨[W] ⟦ Δ ∣ τ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ τ' ⟧ᵈ ρ₂ ∈[k] A)
    (cod : ∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A →
      ∃ R, ⊨[W] ⟦ Δ ∣ υ ⟧ᵈ (ρ₁ ∷ a₁) ∼ ⟦ Δ ∣ υ' ⟧ᵈ (ρ₂ ∷ a₂) ∈[k] R) :
    ∃ R, ⊨[W] ⟦ Δ ∣ Π̶ τ υ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ Π̶ τ' υ' ⟧ᵈ ρ₂ ∈[k] R :=
  have ⟨_, d, _⟩ := Decode.pi_eval hW dom cod; ⟨_, d⟩

public theorem Decode.sigma_exists (hW : W.Good) (dom : ⊨[W] ⟦ Δ ∣ τ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ τ' ⟧ᵈ ρ₂ ∈[k] A)
    (cod : ∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A →
      ∃ R, ⊨[W] ⟦ Δ ∣ υ ⟧ᵈ (ρ₁ ∷ a₁) ∼ ⟦ Δ ∣ υ' ⟧ᵈ (ρ₂ ∷ a₂) ∈[k] R) :
    ∃ R, ⊨[W] ⟦ Δ ∣ Σ̶ τ υ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ Σ̶ τ' υ' ⟧ᵈ ρ₂ ∈[k] R :=
  have ⟨_, d, _⟩ := Decode.sigma_eval hW dom cod; ⟨_, d⟩

public theorem Decode.seq_both (hx : x ≠ ⊥ ∧ x' ≠ ⊥) (h : ⊨[W] y ∼ y' ∈[ℓ] τ) :
    ⊨[W] x ⨾ y ∼ x' ⨾ y' ∈[ℓ] τ :=
  DecodeAt.seq_both hx h

public theorem Decode.unseq (h : ⊨[W] x ⨾ y ∼ x' ⨾ y' ∈[ℓ] R) : ⊨[W] y ∼ y' ∈[ℓ] R :=
  (Decode.unseq_left h).unseq_right

end Normalization
