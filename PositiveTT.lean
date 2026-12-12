module

public import PositiveTT.Syntax.Syntax
public import PositiveTT.Syntax.SyntaxProperties
public import PositiveTT.Syntax.Signature
public import PositiveTT.Syntax.SignatureProperties
public import PositiveTT.Syntax.Polarity
public import PositiveTT.Syntax.PolarityProperties
public import PositiveTT.Typing.Typing
public import PositiveTT.Typing.TypingProperties
public import PositiveTT.Typing.Substitution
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

-- ## Refutability of the law of excluded middle
-- [Coquand and Paulin-Mohring, 1990] show that non-strictly positive
-- inductive types are inconsistent with an impredicative universe. We
-- show that a similar construction refutes the law of excluded middle
-- in the same setting, without the need for impredicativity.
public theorem lem_refutable : Cantor.Δ ∣ ∅ ⊢ Cantor.main ∶ Π̶ Cantor.Lem Cantor.Emp :=
  Cantor.not_lem
#print axioms lem_refutable

-- By consistency, the law of excluded middle is in particular not
-- derivable in the system.
public theorem lem_not_derivable : ¬ ∃ t, Cantor.Δ ∣ ∅ ⊢ t ∶ Cantor.Lem :=
  Cantor.lem_not_derivable
#print axioms lem_not_derivable
