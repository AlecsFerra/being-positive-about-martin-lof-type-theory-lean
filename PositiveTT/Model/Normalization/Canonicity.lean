module

public import PositiveTT.Model.Normalization.Normalization
public import PositiveTT.Model.Realizability.Canonicity
import PositiveTT.OperationalSemantics.ReductionProperties

namespace Realizability

open Realizability

theorem Steps.canonical {Δ : Sig s} (hΔ : ⊢ Δ) (h : Δ ∣ ∅ ⊢ t ∶ μ c j) (hs : Δ ⊢ t ⟶* n)
    (hn : ∀ v, ¬ Δ ⊢ n ⟶ v) : ∃ k i u, Δ ⊢ t ⟶* Tm.ctor c k i u := by
  obtain ⟨W, hW⟩ := Δ.admissible
  obtain ⟨_, R, hR, x⟩ := h.sound hΔ hW (Models.nil _ W ∅ ∅)
  obtain ⟨_, _, _, _, entry, -, -, -, rfl⟩ :=
    DecodeAt.mu_left (by simpa using hR : ⊨[W] Dinf.mu c _ ∼ _ ∈[_] R)
  cases (hW.fixed c c.isLt).symm.trans entry
  obtain ⟨⟨k, v, hv⟩, -⟩ := x ⟨fun _ => ⟨fun a b => (∃ k v, a = Dinf.inj c k v) ∧
      ∃ k v, b = Dinf.inj c k v, ⟨fun _ _ h => ⟨h.2, h.1⟩⟩, ⟨fun _ _ _ h h' => ⟨h.1, h'.2⟩⟩⟩,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    fun _ _ _ ⟨_, _, _, _, _, e₁, e₂, _⟩ => ⟨⟨_, _, e₁⟩, ⟨_, _, e₂⟩⟩
  have hle := Steps.eval_le hs ∅
  rw [hv] at hle
  rcases Tm.eval_normal Δ n hn ∅ with hb | ⟨hi, tag⟩
  · rw [hb] at hle
    exact absurd (le_bot_iff.mp hle) (by simp)
  · have hinj := Dinf.tagOf_mono (t := .inj c k) hle (by simp)
    rw [tag] at hinj
    cases hi with
    | ctor c₁ k₁ i₁ u₁ =>
      simp at hinj
      obtain ⟨hc, rfl⟩ := hinj
      obtain rfl : c₁ = c := Fin.ext hc
      exact ⟨k₁, i₁, u₁, hs⟩
    | _ => simp at hinj

end Realizability

namespace Normalization

public theorem DefEq.canonicity (hΔ : ⊢ Δ) (h : Δ ∣ ∅ ⊢ t ∶ μ c j) :
    ∃ k i u, Δ ⊢ t ⟶* Tm.ctor c k i u := by
  obtain ⟨n, hs, hn⟩ := (DefEq.sn hΔ .nil h).exists_normal
  exact Realizability.Steps.canonical hΔ h hs hn

end Normalization
