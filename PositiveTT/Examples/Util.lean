module

public import PositiveTT.Typing.Substitution
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties
import PositiveTT.Tactic.TypeChecker

@[expose, irreducible]
public def Tm.transport (f a p : Tm s n) : Tm s n :=
  J (Π̶ (⇡ ⇡ f # 1) (⇡ ⇡ ⇡ f ⇡ ⇡ ⇡ a)) (ƛ (f a) (# 0)) p

term_lemmas public transport : Tm.transport f a p in s

@[tc_lemma]
public theorem DefEq.transport_congr (hf : Δ ∣ Γ ⊢ f ∶ Π̶ τ (𝓤 ℓ)) (ha : Δ ∣ Γ ⊢ a ∶ τ)
    (hp : Δ ∣ Γ ⊢ p ≡ p' ∶ Id τ a b) :
    Δ ∣ Γ ⊢ Tm.transport f a p ≡ Tm.transport f a p' ∶ Π̶ (f b) (⇡ f ⇡ a) := by
  unfold Tm.transport
  tc

@[tc_lemma]
public theorem DefEq.transport_typed (hf : Δ ∣ Γ ⊢ f ∶ Π̶ τ (𝓤 ℓ)) (ha : Δ ∣ Γ ⊢ a ∶ τ)
    (hp : Δ ∣ Γ ⊢ p ∶ Id τ a b) :
    Δ ∣ Γ ⊢ Tm.transport f a p ∶ Π̶ (f b) (⇡ f ⇡ a) := by
  tc

@[tc_lemma]
public theorem DefEq.transport_refl (hτ : Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓτ) (hf : Δ ∣ Γ ⊢ f ∶ Π̶ τ (𝓤 ℓ))
    (ha : Δ ∣ Γ ⊢ a ∶ τ) :
    Δ ∣ Γ ⊢ Tm.transport f a (refl τ a) ≡ ƛ (f a) (# 0) ∶ Π̶ (f a) (⇡ f ⇡ a) := by
  unfold Tm.transport
  tc

@[tc_lemma]
public theorem DefEq.transport_of_refl (hτ : Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓτ) (hf : Δ ∣ Γ ⊢ f ∶ Π̶ τ (𝓤 ℓ))
    (ha : Δ ∣ Γ ⊢ a ∶ τ) (hp : Δ ∣ Γ ⊢ p ≡ refl τ a ∶ Id τ a a) :
    Δ ∣ Γ ⊢ Tm.transport f a p ≡ ƛ (f a) (# 0) ∶ Π̶ (f a) (⇡ f ⇡ a) := by
  refine DefEq.trans (t₂ := Tm.transport f a (refl τ a)) ?_ ?_
  tc
