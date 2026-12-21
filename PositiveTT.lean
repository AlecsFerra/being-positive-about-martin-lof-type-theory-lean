module

public import PositiveTT.Syntax.Syntax
public import PositiveTT.Syntax.SyntaxProperties
public import PositiveTT.Syntax.Signature
public import PositiveTT.Syntax.SignatureProperties
public import PositiveTT.Typing.Typing
public import PositiveTT.Typing.TypingProperties
public import PositiveTT.Typing.Substitution
public import PositiveTT.Typing.BodyProperties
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


-- # Headline theorems

-- ## Syntactic metatheory of polarized constructor bodies
-- A constructor body formed by `WfBody` is universe-polymorphic, supports
-- typed functorial actions (`down`/`comap` and `up`/`map`), and satisfies
-- strict judgemental cancellation `down (up u) ≡ u`, making constructor
-- argument types, eliminator method types, the right-hand side of `Elim-β`,
-- and the left-hand side of `Elim-η` well-typed at every motive universe level.
public theorem ctor_arg_formation {Δ : Sig s} (hΔ : ⊢ Δ) (c : Fin s) (k : Fin Δ[c].arity)
    {Γ : Ctx s n} {j : Tm s n} (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy) :
    Δ ∣ Γ ⊢ Δ[c].body k [/ ƛ (μ c # 0) , j ] ∶ 𝓤 Δ[c].level :=
  Sig.argTy_typed hΔ c k hj
#print axioms ctor_arg_formation

public theorem body_enriched_formation {Δ : Sig s} (hΔ : ⊢ Δ) (c : Fin s) (k : Fin Δ[c].arity)
    {Γ : Ctx s n} {P : Tm s (n + 2)} {j : Tm s n} {m : Nat}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 m)
    (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy) :
    Δ ∣ Γ ⊢ Δ[c].body k [/ Δ[c].total P , j ] ∶ 𝓤 (max Δ[c].level m) :=
  Sig.totalBody_typed hΔ c k hP hj
#print axioms body_enriched_formation

public theorem comap_typed {Δ : Sig s} (hΔ : ⊢ Δ) (c : Fin s) (k : Fin Δ[c].arity)
    {Γ : Ctx s n} {P : Tm s (n + 2)} {j y : Tm s n} {m : Nat}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 m)
    (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy)
    (hy : Δ ∣ Γ ⊢ y ∶ Δ[c].body k [/ Δ[c].total P , j ]) :
    Δ ∣ Γ ⊢ Δ[c].down k j y ∶ Δ[c].body k [/ ƛ (μ c # 0) , j ] :=
  Sig.down_typed hΔ c k hP hj hy
#print axioms comap_typed

public theorem elim_method_formation {Δ : Sig s} (hΔ : ⊢ Δ) (c : Fin s) (k : Fin Δ[c].arity)
    {Γ : Ctx s n} {P : Tm s (n + 2)} {m : Nat}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 m) :
    Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ])
      ⊢ Δ[c].methodTy k P ∶ 𝓤 m :=
  Sig.methodTy_typed hΔ c k hP
#print axioms elim_method_formation

public theorem map_typed {Δ : Sig s} (hΔ : ⊢ Δ) (c : Fin s) (k : Fin Δ[c].arity)
    {Γ : Ctx s n} {P : Tm s (n + 2)} {e : Fin Δ[c].arity → Tm s (n + 2)}
    {j u : Tm s n} {m : Nat}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 m)
    (he : ∀ k', Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k' [/ ⇡ (Δ[c].total P) , # 0 ])
      ⊢ e k' ∶ Δ[c].methodTy k' P)
    (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy)
    (hu : Δ ∣ Γ ⊢ u ∶ Δ[c].body k [/ ƛ (μ c # 0) , j ]) :
    Δ ∣ Γ ⊢ Δ[c].up k e j u ∶ Δ[c].body k [/ Δ[c].total P , j ] :=
  Sig.up_typed hΔ c k hP he hj hu
#print axioms map_typed

public theorem comap_map_cancel {Δ : Sig s} (hΔ : ⊢ Δ) (c : Fin s) (k : Fin Δ[c].arity)
    {Γ : Ctx s n} {P : Tm s (n + 2)} {e : Fin Δ[c].arity → Tm s (n + 2)}
    {j u : Tm s n} {m : Nat}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 m)
    (he : ∀ k', Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k' [/ ⇡ (Δ[c].total P) , # 0 ])
      ⊢ e k' ∶ Δ[c].methodTy k' P)
    (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy)
    (hu : Δ ∣ Γ ⊢ u ∶ Δ[c].body k [/ ƛ (μ c # 0) , j ]) :
    Δ ∣ Γ ⊢ Δ[c].down k j (Δ[c].up k e j u) ≡ u ∶ Δ[c].body k [/ ƛ (μ c # 0) , j ] :=
  Sig.down_up_cancel hΔ c k hP he hj hu
#print axioms comap_map_cancel

public theorem ctorβ_rhs_typed {Δ : Sig s} (hΔ : ⊢ Δ) (c : Fin s) (k : Fin Δ[c].arity)
    {Γ : Ctx s n} {P : Tm s (n + 2)} {e : Fin Δ[c].arity → Tm s (n + 2)}
    {j u : Tm s n} {m : Nat}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 m)
    (he : ∀ k', Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k' [/ ⇡ (Δ[c].total P) , # 0 ])
      ⊢ e k' ∶ Δ[c].methodTy k' P)
    (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy)
    (hu : Δ ∣ Γ ⊢ u ∶ Δ[c].body k [/ ƛ (μ c # 0) , j ]) :
    Δ ∣ Γ ⊢ e k [/ j , Δ[c].up k e j u ] ∶ P [/ j , Tm.ctor c k u ] :=
  Sig.ctorβ_rhs_typed hΔ c k hP he hj hu
#print axioms ctorβ_rhs_typed

public theorem elimη_lhs_typed {Δ : Sig s} (hΔ : ⊢ Δ) (c : Fin s)
    {Γ : Ctx s n} {j t : Tm s n}
    (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy) (ht : Δ ∣ Γ ⊢ t ∶ μ c j) :
    Δ ∣ Γ ⊢ Tm.elim c Δ[c].arity (fun k => Tm.ctor c k (Δ[c].down k # 1 # 0)) j t ∶ μ c j :=
  Sig.elimη_lhs_typed hΔ c hj ht
#print axioms elimη_lhs_typed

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
