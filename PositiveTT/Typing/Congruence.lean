module

public import PositiveTT.Typing.Substitution
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

theorem Tm.subst_lift_tail (t : Tm s (k + 1)) (τ : Subst (k + 1) m s) :
    t.subst τ.tail.lift [/ τ 0 ] = t.subst τ := by
  rw [Tm.subst_lift_subst1, Subst.extend_tail]

theorem DefEq.subst_congr_core (hΞ : Δ ⊢ Ξ) (hT : Δ ∣ Ξ ⊢ T ∶ 𝓤 q) (ht : Δ ∣ Ξ ⊢ t ∶ T)
    (h₀ : Subst.WellTyped Δ τ₀ Ξ Ψ) (h₁ : Subst.WellTyped Δ τ₁ Ξ Ψ)
    (h : ∀ {x K}, Ξ ∋ x ∶ K → Δ ∣ Ψ ⊢ τ₀ x ≡ τ₁ x ∶ K.subst τ₀)
    (hTc : Δ ∣ Ψ ⊢ T.subst τ₁ ≡ T.subst τ₀ ∶ 𝓤 q) :
    Δ ∣ Ψ ⊢ t.subst τ₀ ≡ t.subst τ₁ ∶ T.subst τ₀ := by
  induction hΞ generalizing Ψ q with
  | nil =>
    have e : τ₁ = τ₀ := funext fun x => x.elim0
    subst e
    exact DefEq.subst ht h₀
  | cons hΞ hK ih =>
    have h' : ∀ {x K}, _ ∋ x ∶ K → Δ ∣ Ψ ⊢ τ₀.tail x ≡ τ₁.tail x ∶ K.subst τ₀.tail :=
      fun hx => by simpa [Tm.weaken_subst_tail] using h hx.there
    have hP := ih (DefEq.u (ℓ := max _ q)) (DefEq.pi hK hT) h₀.tail h₁.tail h' (by simpa using DefEq.u)
    have hΛ := ih (DefEq.pi hK hT) (DefEq.lam hT hK ht) h₀.tail h₁.tail h' hP.symm
    have happ := DefEq.app hΛ (by simpa [Tm.weaken_subst_tail] using h LookupCtx.here)
    have hβ₀ := DefEq.lamβ (DefEq.subst ht h₀.tail.lift) h₀.head
    have hβ₁ := DefEq.lamβ (DefEq.subst ht h₁.tail.lift) h₁.head
    simp [Tm.subst_lift_tail] at happ hβ₀ hβ₁
    exact hβ₀.symm.trans (happ.trans (hβ₁.conv hTc))

public theorem DefEq.subst_congr (hΞ : Δ ⊢ Ξ) (hT : Δ ∣ Ξ ⊢ T ∶ 𝓤 q) (ht : Δ ∣ Ξ ⊢ t ∶ T)
    (h₀ : Subst.WellTyped Δ τ₀ Ξ Ψ) (h₁ : Subst.WellTyped Δ τ₁ Ξ Ψ)
    (h : ∀ {x K}, Ξ ∋ x ∶ K → Δ ∣ Ψ ⊢ τ₀ x ≡ τ₁ x ∶ K.subst τ₀) :
    Δ ∣ Ψ ⊢ t.subst τ₀ ≡ t.subst τ₁ ∶ T.subst τ₀ :=
  DefEq.subst_congr_core hΞ hT ht h₀ h₁ h
    (DefEq.subst_congr_core hΞ DefEq.u hT h₀ h₁ h (by simpa using DefEq.u)).symm
