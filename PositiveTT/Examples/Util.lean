module

public import PositiveTT.Typing.Substitution
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties
import PositiveTT.Tactic.TypeChecker

@[expose]
public def Tm.transport (p : Tm s n) : Tm s n := J (ƛ # 0) p

public theorem DefEq.transport_congr (hf : Δ ∣ Γ ⊢ f ∶ Π̶ τ (𝓤 ℓ)) (ha : Δ ∣ Γ ⊢ a ∶ τ)
    (hp : Δ ∣ Γ ⊢ p ≡ p' ∶ Id τ a b) :
    Δ ∣ Γ ⊢ Tm.transport p ≡ Tm.transport p' ∶ Π̶ (f b) (⇡ f ⇡ a) := by
  unfold Tm.transport
  refine TC.cast (DefEq.j (ℓ := ℓ) (C := Π̶ (⇡ ⇡ f # 1) (⇡ ⇡ ⇡ f ⇡ ⇡ ⇡ a)) ?_ ?_ hp) ?_
  tc

public theorem DefEq.transport_typed (hf : Δ ∣ Γ ⊢ f ∶ Π̶ τ (𝓤 ℓ)) (ha : Δ ∣ Γ ⊢ a ∶ τ)
    (hp : Δ ∣ Γ ⊢ p ∶ Id τ a b) :
    Δ ∣ Γ ⊢ Tm.transport p ∶ Π̶ (f b) (⇡ f ⇡ a) := by
  tc [DefEq.transport_congr]

public theorem DefEq.transport_refl (hτ : Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓτ) (hf : Δ ∣ Γ ⊢ f ∶ Π̶ τ (𝓤 ℓ))
    (ha : Δ ∣ Γ ⊢ a ∶ τ) :
    Δ ∣ Γ ⊢ Tm.transport refl ≡ ƛ # 0 ∶ Π̶ (f a) (⇡ f ⇡ a) := by
  unfold Tm.transport
  refine TC.cast (DefEq.jβ hτ ha (ℓ' := ℓ) (C := Π̶ (⇡ ⇡ f # 1) (⇡ ⇡ ⇡ f ⇡ ⇡ ⇡ a)) ?_ ?_) ?_
  tc

public theorem DefEq.transport_of_refl (hτ : Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓτ) (hf : Δ ∣ Γ ⊢ f ∶ Π̶ τ (𝓤 ℓ))
    (ha : Δ ∣ Γ ⊢ a ∶ τ) (hp : Δ ∣ Γ ⊢ p ≡ refl ∶ Id τ a a) :
    Δ ∣ Γ ⊢ Tm.transport p ≡ ƛ # 0 ∶ Π̶ (f a) (⇡ f ⇡ a) := by
  refine DefEq.trans (t₂ := Tm.transport refl) ?_ ?_
  tc [DefEq.transport_congr, DefEq.transport_refl]
