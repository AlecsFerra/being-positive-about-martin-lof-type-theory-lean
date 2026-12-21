# Being Positive About Martin-Löf Type Theory - Lean Mechanization

This repository contains the Lean 4 mechanization of the paper
*Being Positive About Martin-Löf Type Theory*.

The paper studies Martin-Löf's intensional type theory with a predicative,
cumulative hierarchy of universes, large elimination, and inductive families
that need only be positive, not strictly positive. Constructor bodies are
governed by a 6-rule polarized body-formation judgement (`WfBody`), which
yields universe-polymorphic instantiation and a unified polarized functorial
action (`Tm.act`, specializing to `map`/`up` and `comap`/`down`) with strict
judgemental cancellation. The mechanization proves the syntactic metatheory
of inductive declarations and eliminators, builds a realizability model of
partial equivalence relations over a reflexive domain D∞, and proves
consistency and strong normalization.

## Main Results

The headline theorems are stated and axiom-checked in [`PositiveTT.lean`](PositiveTT.lean):

**Syntactic metatheory of polarized constructor bodies:**
- `ctor_arg_formation`: every constructor body instantiates cleanly at the
  inductive family `λ i. μ c i` at universe level `ℓ`.
- `body_enriched_formation`: every constructor body instantiates cleanly at
  the motive's total family `Σ x : μ c i. P i x` at universe level `max ℓ m`.
- `comap_typed` and `map_typed`: `Decl.down` (`comap`) and `Decl.up` (`map`)
  are well-typed between the inductive family and the total family.
- `elim_method_formation`: every eliminator method return type
  `P [i, ctor c k (down k i y)]` is well-typed at universe level `m`.
- `comap_map_cancel`: strict judgemental cancellation `down (up u) ≡ u`.
- `ctorβ_rhs_typed`: well-typedness (subject reduction) of the right-hand side
  of `Elim-β` at every motive universe level.
- `elimη_lhs_typed`: well-typedness of the left-hand side of `Elim-η`.

**Consistency and strong normalization:**
- `consistency`: there is no closed proof of `Id (𝓤 1) (𝓤 0) (Π̶ (𝓤 0) (𝓤 0))`.
- `consistency_empty`: an inductive type with no constructors has no closed
  inhabitant.
- `strong_normalization`: every well-typed term is strongly normalizing.

**Refutation of classical principles:**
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
| `PositiveTT/Syntax` | De Bruijn terms, signatures, two-valued polarity, and unified polarized functorial action |
| `PositiveTT/Typing` | Typing rules, `WfBody`, substitution, and syntactic metatheory of constructor bodies |
| `PositiveTT/OperationalSemantics` | The reduction relation and strong normalization (`SN`) |
| `PositiveTT/Domains` | The domain D∞ as an inverse limit, Scott continuity, approximations |
| `PositiveTT/Structure` | Partial equivalence relations (PERs) |
| `PositiveTT/Model` | Environments, universe-stratified worlds and staging, and shared PER/decoding abstractions |
| `PositiveTT/Model/Realizability` | The realizability PER model and consistency |
| `PositiveTT/Model/Normalization` | The strict model with neutral elements, and strong normalization |
| `PositiveTT/Examples` | Examples from the paper, see below |
| `PositiveTT/Related` | Formal counterexample to Fu (1996) |
| `PositiveTT/Tactic` | The `tc` tactic for typing and `WfBody` derivations, and substitution-lemma macros |

### Module Inventory

- **`PositiveTT/Syntax`**:
  - `Syntax.lean`, `SyntaxProperties.lean`: de Bruijn terms (`Tm`), renamings (`Ren`), substitutions (`Subst`), applicative partial strengthening (`Tm.unrename?`, `Tm.strengthenLast?`, `Tm.strengthenZero?`), and substitution lemmas.
  - `Signature.lean`, `SignatureProperties.lean`: two-valued `Polarity` (`⁺`/`⁻`), first-order inductive family maps (`FamMap`), phantom-free unified polarized action `Tm.act` (specializing to `Tm.map`/`Decl.up` and unary `Tm.comap`/`Decl.down`), inductive signatures (`Sig`, `Entry`, `Entry.actionTm`, `Decl`, `Decl.etaMethods`), and their substitution and embedding lemmas.
- **`PositiveTT/Typing`**:
  - `Typing.lean`: context lookup (`LookupCtx`), typing and definitional equality (`DefEq`), 6-rule polarized body-formation judgement (`WfBody`), and signature/context well-formedness (`WfSig`, `WfCtx`).
  - `Substitution.lean`: well-typed renamings (`Ren.WellTyped`) and substitutions (`Subst.WellTyped`), weakening, and substitution admissibility for `DefEq`.
  - `TypingProperties.lean`: signature embedding (`DefEq.embed`, `WfBody.embed`), well-formed entry extraction (`WfSig.entry_wf`, `Sig.body_wf`), recursor typing and computation (`DefEq.recursor_typed`, `DefEq.recursor_app`, `DefEq.recursor_ctor`), and body strengthening (`WfBody.strengthenLast_typed`), decoupled from `BodyProperties.lean`.
  - `BodyProperties.lean`: substitution/renaming closure of `WfBody`, universe-polymorphic body formation (`WfBody.formation`), polarized action typing/congruence/functoriality/cancellation (`WfBody.act_typed`, `WfBody.act_id`, `WfBody.act_comp`, `WfBody.act_cancel`), and syntactic metatheorems for `Ctor`, `Elim`, `Elim-β`, and `Elim-η`.
- **`PositiveTT/OperationalSemantics`**:
  - `Reduction.lean`, `ReductionProperties.lean`: one-step operational reduction and strong normalization (`SN`).
- **`PositiveTT/Domains`**:
  - `ScottContinuous.lean`, `Projection.lean`, `Approximation.lean`, `Dinf.lean`: Scott-continuous maps, inverse-limit construction of `D∞`, approximations, and domain operations.
- **`PositiveTT/Structure`**:
  - `PER.lean`: partial equivalence relations and complete lattice structure.
- **`PositiveTT/Model`**:
  - `Env.lean`: value environments (`ValEnv`).
  - `TypePERs.lean`: shared PER type formers (`PiRel`, `SigmaRel`, `IdRel`, `TopRel`, `NeRel`, `PER.addNe`, `PER.mixNe`) and shared decoding/recursor-family abstractions (`Decoding`, `Decoding.Decodes`, `Decoding.recFam`).
  - `World.lean`: universe-stratified worlds (`World`, `World.Entry`), level-bounded agreement (`World.Agree`), declaration precedence/staging (`Sig.Prec`, `Sig.stage`, `Sig.Levels`), and shared staged fixed-point specification (`Sig.StageSpec`).
- **`PositiveTT/Model/Realizability`**:
  - `Eval.lean`: denotational evaluation (`Tm.eval`) on `D∞`, phantom-free polarized semantic action (`Tm.actDen`) over `X`-free value environments, family actions (`Dinf.up`, `Dinf.down`), signature descriptions (`Sig.descEnv`), and recursor fixed points (`Dinf.recursor`).
  - `Decode.lean`, `World.lean`, `Valid.lean`: universe decoding, world admissibility, and semantic validity.
  - `Body.lean`: symmetric body-family interface (`BodyFam`), polarized body decoding (`WfBody.decode`), monotonicity (`WfBody.mono`) over `PER(D∞)` by induction on `WfBody`, and Knaster–Tarski fixed points for inductive families.
  - `Elim.lean`: direct semantic functoriality (`WfBody.actDen_rel`) and cancellation (`WfBody.actDen_cancel`) over `BodyFam`, validating `Elim`, `Elim-β`, and `Elim-η` (`Sig.ElimData.induction`, `Sig.eta_closed`).
  - `Consistency.lean`: soundness of typing and consistency (`consistency`, `consistency_empty`).
- **`PositiveTT/Model/Normalization`**:
  - `Eval.lean`: strict denotational evaluation with neutral elements (`ne`), phantom-free strict polarized semantic action (`Tm.actDen`), strict family actions (`Sig.actions`), and strict recursor fixed points (`Dinf.elimFix`).
  - `Candidates.lean`, `Decode.lean`, `World.lean`, `Valid.lean`: reducibility candidates (`Cand`), universe decoding, world admissibility, and semantic validity.
  - `Body.lean`: symmetric body-family interface (`BodyFam`), polarized body decoding (`WfBody.decode`), and monotonicity (`WfBody.mono`) in the strict model.
  - `Elim.lean`: direct semantic functoriality (`WfBody.actDen_rel`) and cancellation (`WfBody.actDen_cancel`) in the strict model, validating inductive elimination (`Sig.ElimData.induction`, `Sig.eta_closed`).
  - `Fundamental.lean`, `Soundness.lean`, `Normalization.lean`: fundamental lemma for reducibility candidates, soundness, and strong normalization (`DefEq.sn`).
- **`PositiveTT/Tactic`**:
  - `TypeChecker.lean`, `TypeCheckerLemmas.lean`, `SubstLemmas.lean`: the `tc` tactic for discharging typing, conversion, and `WfBody` goals, together with substitution-lemma macros.
- **`PositiveTT/Related`**:
  - `Fu.lean`: formal counterexample showing that Fu's (1996) rule-set induction fails for non-strictly positive inductive types.

### Examples

All examples in `PositiveTT/Examples` are:

- `Util`: transport and helper lemmas shared across examples.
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
