module

public import PositiveTT.OperationalSemantics.HeadReduction
public import PositiveTT.Typing.Typing
import PositiveTT.Model.WeakHeadNormalization.Soundness
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

open WeakHeadNormalization

public theorem DefEq.canonicity_whnf {j : Tm s 0} (hΔ : ⊢ Δ) (h : Δ ∣ ∅ ⊢ t ∶ μ c j) :
    ∃ k : Fin Δ[c].arity, ∃ u, (Δ ⊢ t ⟶ₕ* Tm.ctor c k u) ∧ Δ ∣ ∅ ⊢ t ≡ Tm.ctor c k u ∶ μ c j := by
  have sound := Sig.sound hΔ .nil c Set.univ trivial fun _ _ => trivial
  obtain ⟨_, _, d, r⟩ := h.valid_id hΔ .nil
  obtain ⟨_, _, entry, -, rfl⟩ := d.mu_inv
  cases (Sig.world_apply Δ ∅ sound.mem).symm.trans entry
  obtain ⟨_, _, hx, -, -, ⟨-, -, m⟩ | ⟨n, -⟩⟩ := r
  · obtain ⟨k, u, _, rfl, -⟩ := sound.fix_cases m
    exact ⟨k, u, hx⟩
  · exact n.not_closed.elim

public theorem DefEq.canonicity_judgmental {j : Tm s 0} (hΔ : ⊢ Δ) (h : Δ ∣ ∅ ⊢ t ∶ μ c j) :
    ∃ k u, (Δ ⊢ t ⟶ₕ* Tm.ctor c k u) ∧ Δ ∣ ∅ ⊢ t ≡ Tm.ctor c k u ∶ μ c j :=
  have ⟨k, v, h⟩ := h.canonicity_whnf hΔ
  ⟨k, v, h⟩

public theorem DefEq.id_reflection_closed (hΔ : ⊢ Δ) (h : Δ ∣ ∅ ⊢ p ∶ Id τ a b) :
    (Δ ⊢ p ⟶ₕ* refl) ∧ Δ ∣ ∅ ⊢ a ≡ b ∶ τ := by
  obtain ⟨_, _, d, r⟩ := h.valid_id hΔ .nil
  obtain ⟨_, dτ, -, -, rfl⟩ := d.id_inv
  obtain ⟨_, _, hx, -, -, ⟨-, -, rfl, -, m⟩ | ⟨n, -⟩⟩ := r
  · exact ⟨hx.1, dτ.saturated.escape m⟩
  · exact n.not_closed.elim

public theorem DefEq.empty_closed {j : Tm s 0} (hΔ : ⊢ Δ) (h₀ : Δ[c].arity = 0) :
    ¬ Δ ∣ ∅ ⊢ t ∶ μ c j := fun h =>
  have ⟨k, _⟩ := h.canonicity_whnf hΔ
  absurd k.isLt (by omega)
