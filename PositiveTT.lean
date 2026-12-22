module

public import PositiveTT.Syntax.Syntax
public import PositiveTT.Syntax.SyntaxProperties
public import PositiveTT.Syntax.Signature
public import PositiveTT.Syntax.SignatureProperties
public import PositiveTT.Syntax.Polarity
public import PositiveTT.Typing.Typing
public import PositiveTT.Typing.TypingProperties
public import PositiveTT.Typing.Substitution
public import PositiveTT.Typing.Positivity
public import PositiveTT.Typing.Recursor
public import PositiveTT.Typing.Action
public import PositiveTT.Typing.Eliminator
public import PositiveTT.Typing.Generation
public import PositiveTT.OperationalSemantics.Reduction
public import PositiveTT.OperationalSemantics.ReductionProperties
public import PositiveTT.Examples.Hofmann
public import PositiveTT.Examples.Naturals
public import PositiveTT.Examples.Vectors
public import PositiveTT.Examples.CoquandPaulin
public import PositiveTT.Examples.EscardoOliva
public import PositiveTT.Examples.Cantor
public import PositiveTT.Examples.Hyperfunctions
public import PositiveTT.Related.Fu
public import PositiveTT.Model.Realizability.Consistency
public import PositiveTT.Model.Normalization.Normalization
public import PositiveTT.Model.Normalization.Canonicity
public import PositiveTT.Model.WeakHeadNormalization.WeakHeadNormalization
public import PositiveTT.Model.WeakHeadNormalization.Preservation
public import PositiveTT.Model.WeakHeadNormalization.Canonicity


-- # Headline theorems

-- ## Polarized constructor bodies
-- Bodies are universe polymorphic, `map` and `comap` are typed, `comap` cancels `map`
-- judgmentally, and both sides of Elim-β and Elim-η are well typed.
public theorem ctor_arg_formation (hΔ : ⊢ Δ) (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy) :
    Δ ∣ Γ ⊢ Δ[c].body k [/ ƛ (μ c # 0) , j ] ∶ 𝓤 Δ[c].level :=
  Sig.argTy_typed hΔ c k hj
#print axioms ctor_arg_formation

public theorem body_enriched_formation (hΔ : ⊢ Δ) (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 m)
    (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy) :
    Δ ∣ Γ ⊢ Δ[c].body k [/ Δ[c].total P , j ] ∶ 𝓤 (max Δ[c].level m) :=
  Sig.totalBody_typed hΔ c k hP hj
#print axioms body_enriched_formation

public theorem method_formation (hΔ : ⊢ Δ) (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 m) :
    Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ Δ[c].methodTy k P ∶ 𝓤 m :=
  Sig.methodTy_typed hΔ c k hP
#print axioms method_formation

public theorem comap_typed (hΔ : ⊢ Δ) (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 m)
    (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy) (hy : Δ ∣ Γ ⊢ y ∶ Δ[c].body k [/ Δ[c].total P , j ]) :
    Δ ∣ Γ ⊢ Δ[c].comap k j y ∶ Δ[c].body k [/ ƛ (μ c # 0) , j ] :=
  Sig.comap_typed hΔ c k hP hj hy
#print axioms comap_typed

public theorem map_typed (hΔ : ⊢ Δ) (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 m)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ e k ∶ Δ[c].methodTy k P)
    (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy) (hu : Δ ∣ Γ ⊢ u ∶ Δ[c].body k [/ ƛ (μ c # 0) , j ]) :
    Δ ∣ Γ ⊢ Δ[c].map k e j u ∶ Δ[c].body k [/ Δ[c].total P , j ] :=
  Sig.map_typed hΔ c k e hP he hj hu
#print axioms map_typed

public theorem comap_map (hΔ : ⊢ Δ) (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 m)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ e k ∶ Δ[c].methodTy k P)
    (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy) (hu : Δ ∣ Γ ⊢ u ∶ Δ[c].body k [/ ƛ (μ c # 0) , j ]) :
    Δ ∣ Γ ⊢ Δ[c].comap k j (Δ[c].map k e j u) ≡ u ∶ Δ[c].body k [/ ƛ (μ c # 0) , j ] :=
  Sig.comap_map hΔ c k e hP he hj hu
#print axioms comap_map

public theorem ctorβ_typed (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ)
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 m)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ e k ∶ Δ[c].methodTy k P)
    (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy) (hu : Δ ∣ Γ ⊢ u ∶ Δ[c].body k [/ ƛ (μ c # 0) , j ]) :
    Δ ∣ Γ ⊢ e k [/ j , Δ[c].map k e j u ] ∶ P [/ j , Tm.ctor c k u ] :=
  Sig.ctorβ_typed hΔ c k e hP he hΓ hj hu
#print axioms ctorβ_typed

public theorem elimη_typed (hΔ : ⊢ Δ) (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy) (ht : Δ ∣ Γ ⊢ t ∶ μ c j) :
    Δ ∣ Γ ⊢ Tm.elim c Δ[c].arity Δ[c].etaMethods j t ∶ μ c j :=
  Sig.elimη_lhs_typed hΔ c hj ht
#print axioms elimη_typed

-- ## Consistency
-- We state it as the underivability of the equality between the types
-- 𝓤 0 and Π̶ (𝓤 0) (𝓤 0); hence not all types are inhabited.
public theorem consistency (hΔ : ⊢ Δ) :
    ¬ ∃ t, Δ ∣ ∅ ⊢ t ∶ Id (𝓤 1) (𝓤 0) (Π̶ (𝓤 0) (𝓤 0)) :=
  Realizability.consistency hΔ
#print axioms consistency

-- The same holds for any inductive type of arity 0: it has no closed
-- inhabitants.
public theorem consistency_empty (hΔ : ⊢ Δ) (h₀ : Δ[c].arity = 0) :
    ¬ ∃ t j, Δ ∣ ∅ ⊢ t ∶ μ c j :=
  Realizability.consistency_empty hΔ c h₀
#print axioms consistency_empty

-- ## Strong normalization
-- We tweak the realizability model to prove strong normalization by
-- adding a special element of the domain for neutral terms. Technically
-- the consistency results could be obtained from this model as well,
-- but we keep the two separate for pedagogical reasons.
public theorem strong_normalization (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ)
    (h : Δ ∣ Γ ⊢ t ∶ τ) : SN Δ t :=
  Normalization.DefEq.sn hΔ hΓ h
#print axioms strong_normalization

-- ## Weak head normalization and injectivity
-- A typed term in any context head-reduces to an introduction form or a neutral
-- term, and is judgmentally equal to it. Head reduction also has the step
-- `topElim d t ⟶ₕ d` for neutral `t`, which holds by the η rule of the unit type.
public theorem weak_head_normalization (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ t ∶ τ) :
    ∃ v, (Δ ⊢ t ⟶ₕ* v) ∧ v.IsWhnf ∧ Δ ∣ Γ ⊢ t ≡ v ∶ τ :=
  h.whnf hΔ hΓ
#print axioms weak_head_normalization

public theorem pi_injective (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ Π̶ τ₁ υ₁ ≡ Π̶ τ₂ υ₂ ∶ 𝓤 ℓ) :
    (Δ ∣ Γ ⊢ τ₁ ≡ τ₂ ∶ 𝓤 ℓ) ∧ Δ ∣ Γ ∷ τ₁ ⊢ υ₁ ≡ υ₂ ∶ 𝓤 ℓ :=
  h.pi_injective hΔ hΓ
#print axioms pi_injective

public theorem sigma_injective (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ)
    (h : Δ ∣ Γ ⊢ Σ̶ τ₁ υ₁ ≡ Σ̶ τ₂ υ₂ ∶ 𝓤 ℓ) :
    (Δ ∣ Γ ⊢ τ₁ ≡ τ₂ ∶ 𝓤 ℓ) ∧ Δ ∣ Γ ∷ τ₁ ⊢ υ₁ ≡ υ₂ ∶ 𝓤 ℓ :=
  h.sigma_injective hΔ hΓ
#print axioms sigma_injective

public theorem id_injective (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ)
    (h : Δ ∣ Γ ⊢ Id τ₁ a₁ b₁ ≡ Id τ₂ a₂ b₂ ∶ 𝓤 ℓ) :
    (Δ ∣ Γ ⊢ τ₁ ≡ τ₂ ∶ 𝓤 ℓ) ∧ (Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ τ₁) ∧ Δ ∣ Γ ⊢ b₁ ≡ b₂ ∶ τ₁ :=
  h.id_injective hΔ hΓ
#print axioms id_injective

public theorem mu_injective (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ μ c i₁ ≡ μ c i₂ ∶ 𝓤 ℓ) :
    Δ ∣ Γ ⊢ i₁ ≡ i₂ ∶ Δ[c].indexTy :=
  h.mu_injective hΔ hΓ
#print axioms mu_injective

-- ## Preservation and normalization
-- The reduction of a typed term, in any context, is a judgmental equality. The
-- proof uses the injectivity of the type formers.
public theorem reduction_judgmental (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ t ∶ τ)
    (hs : Δ ⊢ t ⟶* t') : Δ ∣ Γ ⊢ t ≡ t' ∶ τ :=
  h.steps hΔ hΓ hs
#print axioms reduction_judgmental

public theorem preservation (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ t ∶ τ) (hs : Δ ⊢ t ⟶* t') :
    Δ ∣ Γ ⊢ t' ∶ τ :=
  h.preservation hΔ hΓ hs
#print axioms preservation

-- With strong normalization, a typed term in any context reduces to a normal
-- form that is judgmentally equal to it.
public theorem normalization_judgmental (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ t ∶ τ) :
    ∃ n, (Δ ⊢ t ⟶* n) ∧ (Δ ⊢ n ↛) ∧ Δ ∣ Γ ⊢ t ≡ n ∶ τ :=
  h.normal_form hΔ hΓ
#print axioms normalization_judgmental

-- ## Canonicity
-- A closed term of an inductive type reduces to a constructor of the
-- same type. The proof uses strong normalization and the strict model
-- with neutrals
public theorem canonicity (hΔ : ⊢ Δ) (h : Δ ∣ ∅ ⊢ t ∶ μ c j) :
    ∃ k u, Δ ⊢ t ⟶* Tm.ctor c k u :=
  Normalization.DefEq.canonicity hΔ h
#print axioms canonicity

-- The constructor is also judgmentally equal to the term. The proof uses
-- a model of partial equivalence relations on terms in a fixed context.
public theorem canonicity_judgmental (hΔ : ⊢ Δ) (h : Δ ∣ ∅ ⊢ t ∶ μ c j) :
    ∃ k u, (Δ ⊢ t ⟶ₕ* Tm.ctor c k u) ∧ Δ ∣ ∅ ⊢ t ≡ Tm.ctor c k u ∶ μ c j :=
  DefEq.canonicity_judgmental hΔ h
#print axioms canonicity_judgmental

-- ## Refutability of weak excluded middle, global choice and excluded middle
-- [Coquand and Paulin-Mohring, 1990] show that non-strictly positive
-- inductive types are inconsistent with an impredicative universe. We
-- show that a similar construction, without impredicativity, refutes weak
-- excluded middle and global choice, and excluded middle assuming function
-- extensionality, which is consistent with the system.

-- Weak excluded middle, Π A. ¬A + ¬¬A, is refutable.
public theorem weakLem_refutable : Cantor.Δ ∣ ∅ ⊢ Cantor.noWeakLem ∶ Π̶ Cantor.WeakLem Cantor.Emp :=
  Cantor.not_weakLem
#print axioms weakLem_refutable

public theorem weakLem_not_derivable : ¬ ∃ t, Cantor.Δ ∣ ∅ ⊢ t ∶ Cantor.WeakLem :=
  Cantor.weakLem_not_derivable
#print axioms weakLem_not_derivable

-- So is Π A. A + ¬A, which implies global choice assuming a type former
-- for truncation, Π A. ‖A‖ → A.
public theorem globalChoice_refutable :
    Cantor.Δ ∣ ∅ ⊢ Cantor.Choice.noGlobalChoice ∶ Π̶ Cantor.Choice.GlobalChoice Cantor.Emp :=
  Cantor.Choice.not_globalChoice
#print axioms globalChoice_refutable

public theorem globalChoice_not_derivable : ¬ ∃ t, Cantor.Δ ∣ ∅ ⊢ t ∶ Cantor.Choice.GlobalChoice :=
  Cantor.Choice.globalChoice_not_derivable
#print axioms globalChoice_not_derivable

-- With function extensionality, excluded middle,
-- Π A. isProp A → A + ¬A, is refutable too.
public theorem lem_refutable :
    Cantor.Δ ∣ ∅ ⊢ Cantor.ExcludedMiddle.noLem ∶ Π̶ Cantor.ExcludedMiddle.FunExt (Π̶ Cantor.ExcludedMiddle.Lem Cantor.Emp) :=
  Cantor.ExcludedMiddle.not_lem
#print axioms lem_refutable

-- Function extensionality, Π f g. (Π x. f x = g x) → f = g, is consistent
-- with the system.
public theorem funext_consistent : ¬ ∃ t, Cantor.Δ ∣ ∅ ∷ Cantor.ExcludedMiddle.FunExt ⊢ t ∶ Cantor.Emp :=
  Cantor.ExcludedMiddle.funext_consistent
#print axioms funext_consistent

-- So excluded middle alone is not derivable either.
public theorem lem_not_derivable : ¬ ∃ t, Cantor.Δ ∣ ∅ ⊢ t ∶ Cantor.ExcludedMiddle.Lem :=
  Cantor.ExcludedMiddle.lem_not_derivable
#print axioms lem_not_derivable
