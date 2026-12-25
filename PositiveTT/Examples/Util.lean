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

@[expose]
public def Tm.unitMotive (P : Tm s (n + 1)) : Tm s (n + 2) :=
  Tm.topElim (⇡ ⇡ (ƛ P)) # 1 # 0

public theorem DefEq.unitMotive_star (hτ : Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓτ) (hf : Δ ∣ Γ ⊢ f ∶ Π̶ τ (𝓤 ℓ)) :
    Δ ∣ Γ ⊢ Tm.topElim f ⋆ ≡ f ∶ Π̶ τ (𝓤 ℓ) := by
  tc [DefEq.topβ (C := Π̶ (⇡ τ) (𝓤 ℓ))]

theorem DefEq.unit_family (hI : Δ[c].index = ⊤̶) (hi : Δ ∣ Γ ⊢ i ∶ ⊤̶) :
    Δ ∣ Γ ⊢ μ c i ∶ 𝓤 Δ[c].level := by
  refine DefEq.mu ?_
  simpa [Decl.indexTy, hI, Tm.ofClosed] using hi

theorem DefEq.unitMotive_family (hI : Δ[c].index = ⊤̶) (hf : Δ ∣ Γ ⊢ f ∶ Π̶ (μ c ⋆) (𝓤 ℓ))
    (hi : Δ ∣ Γ ⊢ i ∶ ⊤̶) : Δ ∣ Γ ⊢ Tm.topElim f i ∶ Π̶ (μ c i) (𝓤 ℓ) := by
  tc [DefEq.unit_family hI, DefEq.topElim (C := Π̶ (μ c # 0) (𝓤 ℓ))]

public theorem DefEq.unitMotive_typed (ht : Δ ∣ Γ ⊢ t ∶ μ c i) (hf : Δ ∣ Γ ⊢ f ∶ Π̶ (μ c ⋆) (𝓤 ℓ))
    (hi : Δ ∣ Γ ⊢ i ∶ ⊤̶) (hI : Δ[c].index = ⊤̶) : Δ ∣ Γ ⊢ (Tm.topElim f i) t ∶ 𝓤 ℓ := by
  tc [DefEq.unitMotive_family hI hf hi]

theorem DefEq.unit_star (ht : Δ ∣ Γ ∷ ⊤̶ ⊢ ⇡ t ∶ μ c # 0) : Δ ∣ Γ ⊢ t ∶ μ c ⋆ := by
  simpa [Tm.subst1] using ht.subst1 .star

theorem DefEq.unitMotive_elim (hI : Δ[c].index = ⊤̶) (hf : Δ ∣ Γ ⊢ f ∶ Π̶ (μ c ⋆) (𝓤 ℓ))
    (ht : Δ ∣ Γ ∷ ⊤̶ ⊢ ⇡ t ∶ μ c # 0) (hi : Δ ∣ Γ ⊢ i ∶ ⊤̶) (he : Δ ∣ Γ ⊢ e ∶ f t) :
    Δ ∣ Γ ⊢ Tm.topElim e i ∶ (Tm.topElim f i) t := by
  refine TC.cast (DefEq.topElim (ℓ := ℓ) (C := Tm.topElim (⇡ f) # 0 (⇡ t)) ?_ ?_ hi) ?_
  tc [DefEq.unit_family hI, DefEq.unitMotive_family hI, DefEq.unitMotive_star, DefEq.unit_star ht]

public theorem DefEq.unitElim (hI : Δ[c].index = ⊤̶) (hP : Δ ∣ Γ ∷ μ c ⋆ ⊢ P ∶ 𝓤 ℓ)
    (ht : Δ ∣ Γ ∷ ⊤̶ ⊢ ⇡ t ∶ μ c # 0) (hi : Δ ∣ Γ ⊢ i ∶ ⊤̶) (he : Δ ∣ Γ ⊢ e ∶ P [/ t ]) :
    Δ ∣ Γ ⊢ Tm.topElim e i ∶ (Tm.topElim (ƛ P) i) t := by
  tc [DefEq.unitMotive_elim hI, DefEq.unit_family hI, DefEq.unit_star ht,
    hP.subst1 (DefEq.unit_star ht)]
