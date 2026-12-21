module

public import PositiveTT.Model.Realizability.World
public import PositiveTT.Typing.Typing
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

namespace Realizability

open Realizability

@[expose]
public def Models (Δ : DescEnv s) (W : World) (ρ₁ ρ₂ : ValEnv n) (Γ : Ctx s n) : Prop :=
  ∀ i τ, (Γ ∋ i ∶ τ) → ∃ k R, (⊨[W] ⟦ Δ ∣ τ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ τ ⟧ᵈ ρ₂ ∈[k] R) ∧
    ρ₁.get i ~ ρ₂.get i ∈ₚ R

scoped notation:40 Δ:41 " ⊨[" W "] " ρ₁:51 " ≡ " ρ₂:51 " ∶ " Γ:41 => Models Δ W ρ₁ ρ₂ Γ

@[expose]
public def ValidIn (Δ : DescEnv s) (W : World) (Γ : Ctx s n) (t t' τ : Tm s n) : Prop :=
  ∀ ρ₁ ρ₂, (Δ ⊨[W] ρ₁ ≡ ρ₂ ∶ Γ) → ∃ k R,
    (⊨[W] ⟦ Δ ∣ τ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ τ ⟧ᵈ ρ₂ ∈[k] R) ∧ ⟦ Δ ∣ t ⟧ᵈ ρ₁ ~ ⟦ Δ ∣ t' ⟧ᵈ ρ₂ ∈ₚ R

scoped notation:40 Δ:41 " ∣ " Γ:41 " ⊨[" W "] " t:42 " ≡ " t':42 " ∶ " τ:42 => ValidIn Δ W Γ t t' τ

@[expose]
public def Sig.Valid (Δ : Sig s) (k : Nat) (Γ : Ctx k n) (t t' τ : Tm k n) : Prop :=
  ∀ W, Δ.Admissible k W → Δ ∣ Γ ⊨[W] t ≡ t' ∶ τ

scoped notation:40 Δ "∣" Γ:41 " ⊨ " t:42 " ≡ " t':42 " ∶ " τ:42 => Sig.Valid Δ _ Γ t t' τ

@[expose]
public def Sig.Sound (Δ : Sig s) (k : Nat) (hk : k ≤ s) : Prop :=
  ∀ n (Γ : Ctx k n) (t t' τ : Tm k n), (Δ.prefix hk ∣ Γ ⊢ t ≡ t' ∶ τ) → Δ ∣ Γ ⊨ t ≡ t' ∶ τ

public theorem Models.nil (Δ : DescEnv s) (W : World) (ρ₁ ρ₂ : ValEnv 0) :
    Δ ⊨[W] ρ₁ ≡ ρ₂ ∶ (∅ : Ctx s 0) := by
  intro i
  exact i.elim0

public theorem Models.cons (hρ : Δ ⊨[W] ρ₁ ≡ ρ₂ ∶ Γ) (d : ⊨[W] ⟦ Δ ∣ τ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ τ ⟧ᵈ ρ₂ ∈[k] R)
    (r : a₁ ~ a₂ ∈ₚ R) : Δ ⊨[W] ρ₁ ∷ a₁ ≡ ρ₂ ∷ a₂ ∶ Γ ∷ τ := by
  intro i υ hl
  rcases hl.inv rfl with ⟨rfl, rfl⟩ | ⟨j, _, rfl, rfl, hj⟩
  · exact ⟨k, R, by simpa using d, by simpa using r⟩
  · obtain ⟨k', R', d', r'⟩ := hρ j _ hj
    exact ⟨k', R', by simpa using d', by simpa using r'⟩

public theorem Models.symm (hρ : Δ ⊨[W] ρ₁ ≡ ρ₂ ∶ Γ) : Δ ⊨[W] ρ₂ ≡ ρ₁ ∶ Γ := by
  intro i τ hl
  obtain ⟨k, R, d, r⟩ := hρ i τ hl
  exact ⟨k, R, Decode.symm d, R.symm r⟩

public theorem Models.refl_left (hρ : Δ ⊨[W] ρ₁ ≡ ρ₂ ∶ Γ) : Δ ⊨[W] ρ₁ ≡ ρ₁ ∶ Γ := by
  intro i τ hl
  obtain ⟨k, R, d, r⟩ := hρ i τ hl
  exact ⟨max k k, R, Decode.trans d (Decode.symm d), R.refl_left r⟩

public theorem ValidIn.symm (h : Δ ∣ Γ ⊨[W] t ≡ t' ∶ τ) : Δ ∣ Γ ⊨[W] t' ≡ t ∶ τ := by
  intro ρ₁ ρ₂ hρ
  obtain ⟨k, R, d, r⟩ := h ρ₂ ρ₁ hρ.symm
  exact ⟨k, R, Decode.symm d, R.symm r⟩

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
  exact ⟨univRel_iff.mp r, univRel_iff.mp r₁, univRel_iff.mp r₂⟩

public theorem Decode.pi_eval (dom : ⊨[W] ⟦ Δ ∣ τ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ τ' ⟧ᵈ ρ₂ ∈[k] A)
    (cod : ∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A →
      ∃ R, ⊨[W] ⟦ Δ ∣ υ ⟧ᵈ (ρ₁ ∷ a₁) ∼ ⟦ Δ ∣ υ' ⟧ᵈ (ρ₂ ∷ a₂) ∈[k] R) :
    ∃ F : A →ₚ PER D∞, (⊨[W] ⟦ Δ ∣ Π̶ τ υ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ Π̶ τ' υ' ⟧ᵈ ρ₂ ∈[k] PiRel Dinf.app A F) ∧
      ∀ a₁ a₂ k' R, a₁ ~ a₂ ∈ₚ A →
        (⊨[W] ⟦ Δ ∣ υ ⟧ᵈ (ρ₁ ∷ a₁) ∼ ⟦ Δ ∣ υ' ⟧ᵈ (ρ₂ ∷ a₂) ∈[k'] R) → F a₁ = R := by
  have fibers : Decodes W A (fun a => ⟦ Δ ∣ υ ⟧ᵈ (ρ₁ ∷ a)) (fun a => ⟦ Δ ∣ υ' ⟧ᵈ (ρ₂ ∷ a)) := by
    intro a₁ a₂ r
    obtain ⟨R, d⟩ := cod a₁ a₂ r
    exact ⟨k, R, d⟩
  refine ⟨fibers.fam, ?_, fun _ _ _ _ r d => fibers.fib_eq r d⟩
  simp
  apply DecodeAt.pi dom
  intro a₁ a₂ r
  obtain ⟨_, d⟩ := cod a₁ a₂ r
  rw [fibers.fib_eq r d]
  exact d

public theorem Decode.sigma_eval (dom : ⊨[W] ⟦ Δ ∣ τ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ τ' ⟧ᵈ ρ₂ ∈[k] A)
    (cod : ∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A →
      ∃ R, ⊨[W] ⟦ Δ ∣ υ ⟧ᵈ (ρ₁ ∷ a₁) ∼ ⟦ Δ ∣ υ' ⟧ᵈ (ρ₂ ∷ a₂) ∈[k] R) :
    ∃ F : A →ₚ PER D∞,
      (⊨[W] ⟦ Δ ∣ Σ̶ τ υ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ Σ̶ τ' υ' ⟧ᵈ ρ₂ ∈[k] SigmaRel Dinf.fst Dinf.snd A F) ∧
      ∀ a₁ a₂ k' R, a₁ ~ a₂ ∈ₚ A →
        (⊨[W] ⟦ Δ ∣ υ ⟧ᵈ (ρ₁ ∷ a₁) ∼ ⟦ Δ ∣ υ' ⟧ᵈ (ρ₂ ∷ a₂) ∈[k'] R) → F a₁ = R := by
  have fibers : Decodes W A (fun a => ⟦ Δ ∣ υ ⟧ᵈ (ρ₁ ∷ a)) (fun a => ⟦ Δ ∣ υ' ⟧ᵈ (ρ₂ ∷ a)) := by
    intro a₁ a₂ r
    obtain ⟨R, d⟩ := cod a₁ a₂ r
    exact ⟨k, R, d⟩
  refine ⟨fibers.fam, ?_, fun _ _ _ _ r d => fibers.fib_eq r d⟩
  simp
  apply DecodeAt.sigma dom
  intro a₁ a₂ r
  obtain ⟨_, d⟩ := cod a₁ a₂ r
  rw [fibers.fib_eq r d]
  exact d


end Realizability
