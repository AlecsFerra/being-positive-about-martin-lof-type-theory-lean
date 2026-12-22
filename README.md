# Being Positive About Martin-Löf Type Theory - Lean Mechanization

This repository contains the Lean 4 mechanization of the paper
*Being Positive About Martin-Löf Type Theory*

The paper studies Martin-Löf's intensional type theory with a predicative,
cumulative hierarchy of universes, large elimination, and inductive families
that need only be positive, not strictly positive. This repository defines the
syntax, the typing rules and the reduction relation. It builds a realizability
model of partial equivalence relations over a reflexive domain D∞, and proves
consistency, strong normalization, weak head normalization, preservation and
canonicity.

## Main Results

The headline theorems are stated in [`PositiveTT.lean`](PositiveTT.lean):
- `consistency`: there is no closed proof of `Id (𝓤 1) (𝓤 0) (Π̶ (𝓤 0) (𝓤 0))`.
- `consistency_empty`: an inductive type with no constructors has no closed
  inhabitant.
- `strong_normalization`: every well-typed term is strongly normalizing.
- `weak_head_normalization`: every typed term, in any context, head-reduces to a
  weak head normal form that is judgmentally equal to it.
- `pi_injective`, `sigma_injective`, `id_injective`, `mu_injective`: the type
  formers are injective up to judgmental equality, in any context.
- `reduction_judgmental` and `preservation`: in any context, a typed term is
  judgmentally equal to its reducts, so reduction preserves types.
- `normalization_judgmental`: every typed term, in any context, reduces to a
  normal form that is judgmentally equal to it.
- `canonicity`: every closed term of an inductive type reduces to a constructor.
- `canonicity_judgmental`: the constructor is also judgmentally equal to the term.

A non-strictly positive type refutes several classical principles:
- `weakLem_refutable`: weak excluded middle, `Π A. ¬A + ¬¬A`, is refutable.
- `globalChoice_refutable`: global choice, `Π A. A + ¬A`, is refutable. Given
  a truncation type former, it is equivalent to `Π A. ‖A‖ → A`.
- `lem_refutable`: with function extensionality, excluded middle for
  propositions, `Π A. isProp A → A + ¬A`, is refutable.
- `funext_consistent`: function extensionality is consistent with the system.
- `weakLem_not_derivable`, `globalChoice_not_derivable` and
  `lem_not_derivable`: so none of these principles is derivable.

## Building

You need [elan](https://github.com/leanprover/elan). The toolchain version is
fixed in `lean-toolchain` (Lean 4.34.1), and the only dependency is Mathlib.

```sh
lake exe cache get
lake build
```

## Structure

| Folder | Content |
|---|---|
| `PositiveTT/Syntax` | Terms, signatures of inductive types, polarity (positivity) |
| `PositiveTT/Typing` | Typing rules, substitution, generation, typing properties |
| `PositiveTT/OperationalSemantics` | The reduction relation, head reduction and strong normalization (`SN`) |
| `PositiveTT/Domains` | The domain D∞ as an inverse limit, Scott continuity, approximations |
| `PositiveTT/Structure` | Partial equivalence relations (PERs) |
| `PositiveTT/Model` | Environments, worlds and PER type formers shared by the models |
| `PositiveTT/Model/Realizability` | The realizability PER model and consistency |
| `PositiveTT/Model/Normalization` | The strict model with neutral elements, and strong normalization |
| `PositiveTT/Model/WeakHeadNormalization` | The PER model on terms in a fixed context, weak head normalization, injectivity, preservation, judgmental normal forms and canonicity |
| `PositiveTT/Examples` | Examples from the paper, see below |
| `PositiveTT/Tactic` | The `tc` tactic that discharges typing derivations |

The examples are:

- `Naturals` and `Vectors`: ordinary strictly positive types.
- `Hofmann`: the type `Rou` from Berger, Matthes and Setzer, *Martin
  Hofmann's case for non-strictly positive data types* (TYPES 2018).
- `EscardoOliva`: the type `K X = (X → R) → R` from Escardó and Oliva,
  *Selection functions, bar recursion and backward induction* (MSCS 2010).
- `CoquandPaulin`: the type `μ X. (X → U) → U` from Coquand and Paulin,
  *Inductively defined types* (COLOG-88), and the failure of their
  diagonal argument: the function type it needs is not in `𝓤 0`.
- `Cantor`: the refutation of weak excluded middle, global choice and, with
  function extensionality, excluded middle.
- `Hyperfunctions`: a partial port of `Hyper.Base` from Kidney and Wu,
  *Hyperfunctions: Communicating Continuations* (POPL 2026).
