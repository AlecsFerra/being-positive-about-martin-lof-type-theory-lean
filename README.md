# Being Positive About Martin-Löf Type Theory - Lean Mechanization

This repository contains the Lean 4 mechanization of the paper
*Being Positive About Martin-Löf Type Theory*

The paper studies Martin-Löf's intensional type theory with a predicative,
cumulative hierarchy of universes, large elimination, and inductive families
that need only be positive, not strictly positive. This repository defines the
syntax, the typing rules and the reduction relation. It builds a realizability
model of partial equivalence relations over a reflexive domain D∞, and proves
consistency and strong normalization.

## Main Results

The headline theorems are stated in [`PositiveTT.lean`](PositiveTT.lean):
- `consistency`: there is no closed proof of `Id (𝓤 1) (𝓤 0) (Π̶ (𝓤 0) (𝓤 0))`.
- `consistency_empty`: an inductive type with no constructors has no closed
  inhabitant.
- `strong_normalization`: every well-typed term is strongly normalizing.
- `lem_refutable`: a non-strictly positive type refutes the law of excluded
  middle, without an impredicative universe.
- `lem_not_derivable`: so the law of excluded middle is not derivable.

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
| `PositiveTT/Typing` | Typing rules, substitution, typing properties |
| `PositiveTT/OperationalSemantics` | The reduction relation and strong normalization (`SN`) |
| `PositiveTT/Domains` | The domain D∞ as an inverse limit, Scott continuity, approximations |
| `PositiveTT/Structure` | Partial equivalence relations (PERs) |
| `PositiveTT/Model/Realizability` | The realizability PER model and consistency |
| `PositiveTT/Model/Normalization` | The strict model with neutral elements, and strong normalization |
| `PositiveTT/Examples` | Examples from the paper, see below |
| `PositiveTT/Tactic` | The `tc` tactic that discharges typing derivations |

The examples are:

- `Naturals` and `Vectors`: ordinary strictly positive types.
- `Hofmann`: the type `Rou` from Berger, Matthes and Setzer, *Martin
  Hofmann's case for non-strictly positive data types* (TYPES 2018).
- `EscardoOliva`: the type `K X = (X → R) → R` from Escardó and Oliva,
  *Selection functions, bar recursion and backward induction* (MSCS 2010).
- `CoquandPaulin`: the type `μ X. (X → U) → U` from Coquand and Paulin,
  *Inductively defined types* (COLOG-88) and its failure
- `Cantor`: the refutation of the law of excluded middle.
- `Hyperfunctions`: a partial port of `Hyper.Base` from Kidney and Wu,
  *Hyperfunctions: Communicating Continuations* (POPL 2026).
