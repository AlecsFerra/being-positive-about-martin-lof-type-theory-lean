module

public import PositiveTT.Model.Normalization.Fundamental
public import PositiveTT.Model.Normalization.Soundness
import PositiveTT.Syntax.SyntaxProperties

namespace Normalization

open Normalization

public theorem DefEq.sn {Δ : Sig s} {Γ : Ctx s n} (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ t ∶ τ) :
    SN Δ t := by
  have hσ : CandSubst Δ (Subst.id : Subst n n s) (neEnv n) := fun i => by
    simpa using Cand.var i
  have ht := Tm.fundamental Δ s le_rfl t hσ
  rw [Tm.embed_rfl, Tm.subst_id] at ht
  exact ht.sn (DefEq.total hΔ hΓ h)


end Normalization
