module

public import PositiveTT.Typing.Substitution
public import PositiveTT.Typing.TypingProperties
public import PositiveTT.Syntax.SyntaxProperties
public import PositiveTT.Syntax.SignatureProperties
public import Mathlib.Tactic.FinCases
public import PositiveTT.Tactic.TypeCheckerLemmas
public import PositiveTT.Tactic.SubstLemmas
public meta import PositiveTT.Tactic.TcAttr


open Lean Elab Tactic Meta

register_option tc.log : String := {
  defValue := ""
  descr := "file to which `tc` appends every judgement it visits and the step it takes"
}

register_option tc.unused : Bool := {
  defValue := false
  descr := "warn about the lemmas of a `tc` list that do not occur in its proof"
}

namespace TC

section Syntax

meta def constructors : List Name :=
  [``Tm.var, ``Tm.u, ``Tm.top, ``Tm.star, ``Tm.pi, ``Tm.lam, ``Tm.app, ``Tm.sigma, ``Tm.pair,
   ``Tm.fst, ``Tm.snd, ``Tm.id, ``Tm.refl, ``Tm.j, ``Tm.mu, ``Tm.ctor, ``Tm.elim, ``Tm.topElim]

meta def substitutions : List Name := [``Tm.weaken, ``Tm.rename, ``Tm.subst, ``Tm.subst1, ``Tm.subst2]

meta def signatureOps : List Name :=
  [``Tm.embed, ``Tm.ofClosed, ``Tm.weakenUnder2, ``Tm.map, ``Tm.comap,
   ``Decl.body, ``Decl.indexTy, ``Decl.methodTy, ``Decl.down, ``Decl.up]

meta def opaqueOps : List Name :=
  [``Tm.weaken, ``Tm.rename, ``Tm.subst, ``Decl.recursor, ``Decl.family, ``Decl.total, ``Decl.motive]

meta def headOf (e : Expr) : Name := e.getAppFn.constName?.getD .anonymous

meta def isConstructor (e : Expr) : Bool := constructors.contains (headOf e)

meta def finLit? (i : Expr) : MetaM (Option Nat) := do
  match (← whnf i).getAppFnArgs with
  | (``Fin.mk, #[_, v, _]) => (evalNat (← reduce v)).run
  | _ => return none

meta def termAbbrev (n : Name) : MetaM Bool := do
  if n.getPrefix ∈ [`Tm, `Decl, `Sig, `Subst, `Ren, `Env] then return false
  let some (.defnInfo d) := (← getEnv).find? n | return false
  forallTelescopeReducing d.type fun xs b => do
    unless b.isAppOf ``Tm do return false
    xs.allM fun x => do
      let ty ← whnfR (← inferType x)
      return ty.isAppOf ``Tm || ty.isConstOf ``Nat

meta def termHead (n : Name) : MetaM Bool := do
  if n.isAnonymous || constructors.contains n || substitutions.contains n then return true
  termAbbrev n

end Syntax

section Rewriting

meta def same (e : Expr) : Simp.Result := { expr := e }

meta def congr (fn : Expr) (args : Array Simp.Result) : MetaM Simp.Result :=
  args.foldlM (init := same fn) Simp.mkCongr

meta def chain : List Simp.Result → MetaM Simp.Result
  | [] => throwError "tc: empty chain"
  | r :: rs => rs.foldlM Simp.Result.mkEqTrans r

meta def retarget (g : MVarId) (r : Simp.Result) : MetaM MVarId :=
  match r.proof? with
  | none => g.replaceTargetDefEq r.expr
  | some p => g.replaceTargetEq r.expr p

meta def simpWith (thms : SimpTheoremsArray) (e : Expr) : MetaM (Option Simp.Result) := do
  let ctx ← Simp.mkContext (simpTheorems := thms) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← withNewMCtxDepth <| Simp.main e ctx (methods := ← Simp.mkDefaultMethods)
  return if r.expr == e then none else some r

meta def instance? (e : Expr) (thm : SimpTheorem) : MetaM (Option Simp.Result) :=
  withNewMCtxDepth do
    let pf ← thm.getValue
    let (xs, _, ty) ← forallMetaTelescopeReducing (← inferType pf)
    let some (_, lhs, rhs) := ty.eq? | return none
    unless ← withReducible (isDefEq lhs e) do return none
    unless ← xs.allM (·.mvarId!.isAssigned) do return none
    return some { expr := ← instantiateMVars rhs, proof? := ← instantiateMVars (mkAppN pf xs) }

meta def rootRewrite? (e : Expr) (thms : Option SimpTheorems := none) : MetaM (Option Simp.Result) := do
  let thms ← match thms with
    | some thms => pure thms
    | none => getSimpTheorems
  for thm in ← thms.post.getMatch e do
    if thms.erased.contains thm.origin then continue
    if let some r ← instance? e thm then return some r
  return none

meta def substLemmas : MetaM SimpTheorems := do
  let some ext ← getSimpExtension? `tc_subst | throwError "tc: missing tc_subst attribute"
  ext.getTheorems

meta def simpRewrite? (e : Expr) : MetaM (Option Simp.Result) := do
  rootRewrite? e (← substLemmas)

meta def substEquations? (e : Expr) : MetaM (Option Simp.Result) := do
  let direct ← observing? do
    let e₀ ← if e.isAppOf ``Tm.weaken then unfoldDefinition? e else pure (some e)
    let some e₀ := e₀ | failure
    let some e' ← unfoldDefinition? e₀ | failure
    let e' ← whnfCore e'
    unless isConstructor e' do failure
    return e'
  if let some e' := direct then return some (same e')
  let mut thms : SimpTheorems := {}
  for n in [``Tm.rename, ``Tm.subst, ``Tm.weaken] do thms ← thms.addDeclToUnfold n
  simpWith #[thms] e

end Rewriting

section Normalisation

meta initialize nfCache : IO.Ref (Std.HashMap Expr Simp.Result) ← IO.mkRef {}

mutual

meta partial def nf (e : Expr) : MetaM Simp.Result := do
  let e ← instantiateMVars e
  if e.hasMVar then return ← nfStep e
  if let some r := (← nfCache.get)[e]? then return r
  let r ← nfStep e
  nfCache.modify (·.insert e r)
  return r

meta partial def nfStep (e : Expr) : MetaM Simp.Result := do
  match e.getAppFnArgs with
  | (``Tm.weaken, #[_, _, t]) => push (← Simp.mkCongr (same e.appFn!) (← nf t))
  | (``Tm.rename, #[_, _, _, _, t]) => push (← Simp.mkCongr (same e.appFn!) (← nf t))
  | (``Tm.subst, #[_, _, _, _, t]) => push (← Simp.mkCongr (same e.appFn!) (← nf t))
  | (``Tm.subst1, _) => unfoldThen e
  | (``Tm.subst2, _) => unfoldThen e
  | (``Tm.var, #[_, _, i]) =>
    let some k ← finLit? i | return same e
    return same (mkApp e.appFn! (← mkNumeral (← inferType i) k))
  | (n, args) =>
    if constructors.contains n then congr e.getAppFn (← args.mapM nfArg)
    else if n.getPrefix == `Subst then evalSubst e
    else if signatureOps.contains n then evalOp e
    else if e.getAppFn.isConst then congr e.getAppFn (← args.mapM nfArg)
    else return same e

meta partial def unfoldThen (e : Expr) : MetaM Simp.Result := do
  let some e' ← unfoldDefinition? e | return same e
  nf e'

meta partial def nfArg (a : Expr) : MetaM Simp.Result := do
  match (← whnfR (← inferType a)).getAppFnArgs with
  | (``Tm, _) => nf a
  | (``Fin, #[m]) =>
    let some k ← finLit? a | return same a
    let some b ← (evalNat (← whnf m)).run | return same a
    return same (← mkNumeral (mkApp (mkConst ``Fin) (mkNatLit b)) k)
  | _ =>
    let .forallE _ dom body _ := ← whnfR (← inferType a) | return same a
    unless a.getAppFn.isConst && (← whnfR dom).isAppOf ``Fin && body.isAppOf ``Tm do return same a
    congr a.getAppFn (← a.getAppArgs.mapM nfArg)

meta partial def substValue (e : Expr) : MetaM Expr := do
  let e ← whnfCore e
  let some n := e.getAppFn.constName? | return e
  if ← termHead n then return e
  let some e' ← unfoldDefinition? e | return e
  substValue e'

meta partial def evalSubst (e : Expr) : MetaM Simp.Result := do
  let e' ← substValue e
  unless ← termHead (headOf e') do return same e
  nf e'

meta partial def evalOp (e : Expr) : MetaM Simp.Result := do
  let e' ← (whnf e)
  if e' == e then return same e
  nf e'

meta partial def push (r : Simp.Result) : MetaM Simp.Result := do
  let e := r.expr
  let t := e.appArg!
  if isConstructor t then
    if let some r' ← (substEquations? e) then return ← chain [r, r', ← nf r'.expr]
  if let some r' ← (simpRewrite? e) then return ← chain [r, r', ← nf r'.expr]
  if substitutions.contains (headOf t) then return r
  if let some t' ← (unfoldUnder? e.appFn! t) then return ← chain [r, ← nf (mkApp e.appFn! t')]
  return r

meta partial def unfoldUnder? (op t : Expr) : MetaM (Option Expr) := do
  unless t.getAppFn.isConst do return none
  let some t' ← unfoldDefinition? t | do
    let t' ← whnf t
    return if isConstructor t' then some t' else none
  let t' ← whnfCore t'
  if isConstructor t' then return some t'
  if (← rootRewrite? (mkApp op t') (← substLemmas)).isSome then return some t'
  unfoldUnder? op t'

end

meta initialize nfHeadCache : IO.Ref (Std.HashMap (Expr × Bool) Simp.Result) ← IO.mkRef {}

meta initialize nfCtxCache : IO.Ref (Std.HashMap Expr Simp.Result) ← IO.mkRef {}

meta def folded : MetaM (List String) := do
  return (Options.get (← getOptions) `tc.folded "").splitOn ","

mutual

meta partial def nfHeadStep (e : Expr) (keep : Bool) : MetaM Simp.Result := do
  let r ← nf e
  let n := headOf r.expr
  if n.isAnonymous || constructors.contains n || opaqueOps.contains n then return r
  if keep && (← folded).contains n.toString then return r
  let some e' ← unfoldDefinition? r.expr | return r
  let e' ← whnfCore e'
  if let some m := e'.getAppFn.constName? then
    if ← isMatcher m then return r
  chain [r, same e', ← nfHead e' keep]

meta partial def nfHead (e : Expr) (keep : Bool := true) : MetaM Simp.Result := do
  let e ← instantiateMVars e
  if e.hasMVar then return ← nfHeadStep e keep
  if let some r := (← nfHeadCache.get)[(e, keep)]? then return r
  let r ← nfHeadStep e keep
  nfHeadCache.modify (·.insert (e, keep) r)
  return r

end

meta partial def nfCtx (Γ : Expr) : MetaM Simp.Result := do
  let Γ ← instantiateMVars Γ
  if !Γ.hasMVar then
    if let some r := (← nfCtxCache.get)[Γ]? then return r
  let r ← match Γ.getAppFnArgs with
    | (``Env.cons, #[α, n, ρ, v]) => congr Γ.getAppFn #[same α, same n, ← nfCtx ρ, ← nf v]
    | _ => pure (same Γ)
  if !Γ.hasMVar then nfCtxCache.modify (·.insert Γ r)
  return r

meta def judgement (g : MVarId) : MetaM Expr := do
  whnfR (← instantiateMVars (← g.getType))

meta def nfType (ty : Expr) : MetaM Simp.Result := do
  let (``DefEq, #[s, n, Δ, Γ, t₁, t₂, T]) := ty.getAppFnArgs | return same ty
  congr ty.getAppFn #[same s, same n, same Δ, ← nfCtx Γ, ← nfHead t₁, ← nfHead t₂, ← nfHead T]

meta def nfJudgement (g : MVarId) : MetaM MVarId := do
  let ty ← judgement g
  let r ← nfType ty
  if r.expr == ty then return g
  retarget g r

meta def closeEquation (g : MVarId) : MetaM (List MVarId) := do
  let ty ← instantiateMVars (← g.getType)
  let some (_, a, b) := ty.eq? | return [g]
  let ra ← nfHead a
  let rb ← nfHead b
  unless ← withReducible (isDefEq ra.expr rb.expr) do
    return [← retarget g (← congr ty.appFn!.appFn! #[ra, rb])]
  let back : Simp.Result := { expr := rb.expr, proof? := ← rb.proof?.mapM fun p => mkEqSymm p }
  g.assign (← (← ra.mkEqTrans back).getProof)
  return []

meta def expandAbbrevs (ns : Array Name) (e : Expr) : MetaM Expr :=
  deltaExpand e (ns.contains ·)

meta def subjectMatches (s t : Expr) : MetaM Bool := do
  if headOf s == headOf t && !(headOf s).isAnonymous then
    if ← withReducible (isDefEq s t) then return true
  let s := (← nfHead s false).expr
  let t := (← nfHead t false).expr
  unless headOf s == headOf t do return false
  if ← withReducible (isDefEq s t) then return true
  let ns ← (s.getUsedConstants ++ t.getUsedConstants).filterM termAbbrev
  withReducible (isDefEq (← expandAbbrevs ns s) (← expandAbbrevs ns t))

meta def identical (a b : Expr) : MetaM Bool := do
  if b.getAppFn.isMVar then return false
  if a == b then return true
  if ← withReducible (isDefEq a b) then return true
  subjectMatches a b

end Normalisation

section Lemmas

meta inductive LemmaKind where
  | typing
  | congruence
  | computation
  | rewrite
  deriving BEq, Inhabited

meta structure Lemma where
  stx : Term
  proof : AbstractMVarsResult
  kind : LemmaKind := .rewrite
  heads : Name × Name := (.anonymous, .anonymous)
  heads' : Name × Name := (.anonymous, .anonymous)
  hypothesis : Bool := false

meta structure Memo where
  proof : Expr
  type : Expr
  fvars : Array FVarId

meta structure Config where
  lemmas : Array Lemma
  memo : IO.Ref (Std.HashMap Expr Memo)

meta inductive Fit where
  | exact
  | conv

meta def conclusion (l : Lemma) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let (_, _, e) ← openAbstractMVarsResult l.proof
  let (_, _, concl) ← forallMetaTelescopeReducing (← inferType e)
  let (``DefEq, #[_, _, _, Γ, s, s', τ]) := (← whnfR concl).getAppFnArgs | return none
  return some (Γ, s, s', τ)

meta def inContext (l : Lemma) (lΓ : Expr) (Γ : Option Expr) : MetaM Bool := do
  let some Γ := Γ | return !l.hypothesis
  if lΓ.getAppFn.isMVar then return true
  withDefault (isDefEq (← nfCtx lΓ).expr Γ)

meta def headsOf (t : Expr) : MetaM (Name × Name) :=
  return (headOf t, headOf (← nfHead t false).expr)

meta def compatible (h th : Name × Name) : Bool :=
  h.1.isAnonymous || h.1 == th.1 || (!h.2.isAnonymous && h.2 == th.2)

meta def kindOf (s s' : Expr) : MetaM LemmaKind := do
  if let some n := s.getAppFn.constName? then
    if !constructors.contains n && s.getAppFn == s'.getAppFn then return .congruence
  if ← withReducible (isDefEq s s') then return .typing
  return .computation

meta def lemmaOf (stx : Term) (e : Expr) (hypothesis : Bool) : MetaM Lemma := withoutModifyingState do
  let l : Lemma := { stx, proof := ← abstractMVars (← instantiateMVars e), hypothesis }
  let some (_, s, s', _) ← conclusion l | return l
  return { l with kind := ← kindOf s s', heads := ← headsOf s, heads' := ← headsOf s' }

meta def elabLemma (stx : Term) : TacticM Lemma := withoutModifyingState do
  lemmaOf stx (← elabTerm stx none) false

meta def hypotheses : MetaM (Array Lemma) := do
  let mut ls := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless (← whnfR (← instantiateMVars d.type)).isAppOf ``DefEq do continue
    ls := ls.push (← lemmaOf (mkIdent d.userName) d.toExpr true)
  return ls

meta def fit? (l : Lemma) (Γ : Option Expr) (t t' T : Expr) : MetaM (Option Fit) :=
  withoutModifyingState <| withNewMCtxDepth do
    let some (lΓ, s, s', τ) ← conclusion l | return none
    unless ← inContext l lΓ Γ do return none
    if l.kind == .typing then
      unless ← withReducible (isDefEq s s') do return none
    unless ← subjectMatches s t do return none
    unless ← subjectMatches s' t' do return none
    if T.hasExprMVar then return some .exact
    if ← withReducible (isDefEq (← nfHead τ).expr T) then return some .exact
    return some .conv

meta def lemmaFor? (cfg : Config) (Γ : Option Expr) (t t' T : Expr) : MetaM (Option (Lemma × Fit)) := do
  let th ← headsOf t
  let th' ← if t == t' then pure th else headsOf t'
  cfg.lemmas.findSomeM? fun l => do
    match l.kind with
    | .typing => unless compatible l.heads th do return none
    | .congruence => unless compatible l.heads th && compatible l.heads' th' do return none
    | _ => return none
    return (← fit? l Γ t t' T).map (l, ·)

meta def computing? (cfg : Config) (Γ : Option Expr) (t : Expr) : MetaM (Option Lemma) := do
  let th ← headsOf t
  cfg.lemmas.findM? fun l => do
    unless l.kind == .computation && compatible l.heads th do return false
    withoutModifyingState <| withNewMCtxDepth do
      let some (lΓ, s, _, _) ← conclusion l | return false
      unless ← inContext l lΓ Γ do return false
      subjectMatches s t

end Lemmas

section Views

meta def foldedBy (l : Lemma) : MetaM (Option Name) := withoutModifyingState do
  let some (_, s, _, _) ← conclusion l | return none
  let some n := s.getAppFn.constName? | return none
  let some (.defnInfo _) := (← getEnv).find? n | return none
  return some n

meta partial def lookup (Γ : Expr) (k : Nat) : MetaM (Option Expr) := do
  let (``Env.cons, #[_, _, Γ', τ]) := (← instantiateMVars Γ).getAppFnArgs | return none
  let some τ ← if k == 0 then pure (some τ) else lookup Γ' (k - 1) | return none
  return some (← nfHead (← mkAppM ``Tm.weaken #[τ])).expr

end Views

section Rules

meta inductive Step where
  | rule (tac : TSyntax `tactic)
  | apply (rules : List Name)
  | lemma (l : Lemma) (through : Option Name)
  | unfold (t t' : Expr)
  | stuck
  | next

meta def firstStep : List (TacticM Step) → TacticM Step
  | [] => return .stuck
  | s :: ss => do
    match ← s with
    | .next => firstStep ss
    | step => return step

meta def rule (tac : TacticM (TSyntax `tactic)) : TacticM Step := return .rule (← tac)

meta def applyRule (n : Name) : TacticM Step := return .apply [n]

meta def former? (n : Name) : Option Name :=
  match n with
  | ``Tm.u => some ``TC.univ
  | ``Tm.top => some ``TC.top
  | ``Tm.star => some ``TC.star
  | ``Tm.pi => some ``TC.pi
  | ``Tm.sigma => some ``TC.sigma
  | ``Tm.id => some ``TC.id
  | ``Tm.mu => some ``TC.mu
  | ``Tm.lam => some ``TC.lam
  | ``Tm.app => some ``TC.app
  | ``Tm.pair => some ``TC.pair
  | ``Tm.fst => some ``TC.fst
  | ``Tm.snd => some ``TC.snd
  | ``Tm.refl => some ``TC.idIntro
  | ``Tm.j => some ``TC.idElim
  | ``Tm.topElim => some ``TC.topElim
  | ``Tm.ctor => some ``TC.ctor
  | ``Tm.elim => some ``TC.elim
  | ``Decl.recursor => some ``TC.recursor
  | ``Decl.family => some ``TC.family
  | ``Decl.total => some ``TC.total
  | ``Decl.motive => some ``TC.motive
  | ``Tm.weaken => some ``TC.weaken
  | ``Tm.rename => some ``TC.rename
  | _ => none

meta def definitionβ? (f : Expr) : MetaM (Option Name) := do
  let f := (← nfHead f).expr
  match headOf f with
  | ``Decl.family => return some ``TC.familyβ
  | ``Decl.total => return some ``TC.totalβ
  | ``Tm.app =>
    match headOf (← nfHead f.appFn!.appArg!).expr with
    | ``Decl.recursor => return some ``TC.recursorβ
    | ``Decl.motive => return some ``TC.motiveβ
    | _ => return none
  | _ => return none

meta partial def unfoldSpine? (t : Expr) : MetaM (Option Expr) := do
  match t.getAppFnArgs with
  | (``Tm.app, #[s, n, f, a]) =>
    let some f' ← unfoldSpine? f | return none
    return some (mkAppN t.getAppFn #[s, n, f', a])
  | _ =>
    let some n := t.getAppFn.constName? | return none
    unless (← folded).contains n.toString do return none
    let some t' ← unfoldDefinition? t | return none
    let t' ← whnfCore t'
    let some m := t'.getAppFn.constName? | return some t'
    unless ← isMatcher m do return some t'
    let .reduced t'' ← reduceMatcher? t' | return none
    return some (← whnfCore t'')

meta initialize reductionCache : IO.Ref (Std.HashMap (Expr × Option Expr) (Option Step)) ←
  IO.mkRef {}

mutual

meta partial def reduction? (cfg : Config) (Γ : Option Expr) (t : Expr) : MetaM (Option Step) := do
  let t ← instantiateMVars t
  if t.hasMVar || (Γ.map (·.hasMVar)).getD false then return ← reductionStep? cfg Γ t
  if let some r := (← reductionCache.get)[(t, Γ)]? then return r
  let r ← reductionStep? cfg Γ t
  reductionCache.modify (·.insert (t, Γ) r)
  return r

meta partial def reductionStep? (cfg : Config) (Γ : Option Expr) (t : Expr) : MetaM (Option Step) := do
  let t := (← nfHead t).expr
  if let some l ← computing? cfg Γ t then return some (.lemma l (some ``TC.compute))
  if let some t' ← unfoldSpine? t then
    if (← reduction? cfg Γ t').isSome then return some (.unfold t t')
  let headIs (e : Expr) (n : Name) : MetaM Bool := return headOf (← nfHead e false).expr == n
  let pick (canonical : Bool) (β step : Name) (subject : Expr) : MetaM (Option Step) := do
    if canonical then return some (.apply [β])
    if (← reduction? cfg Γ subject).isSome then
      return some (.apply [step])
    return none
  match t.getAppFnArgs with
  | (``Tm.app, #[_, _, f, _]) =>
    if let some r ← definitionβ? f then return some (.apply [r])
    pick (← headIs f ``Tm.lam) ``TC.lamβ ``TC.app_step f
  | (``Tm.fst, #[_, _, p]) => pick (← headIs p ``Tm.pair) ``TC.fstβ ``TC.fst_step p
  | (``Tm.snd, #[_, _, p]) => pick (← headIs p ``Tm.pair) ``TC.sndβ ``TC.snd_step p
  | (``Tm.j, #[_, _, _, _, p]) => pick (← headIs p ``Tm.refl) ``TC.idElimβ ``TC.idElim_step p
  | (``Tm.topElim, #[_, _, _, _, x]) => pick (← headIs x ``Tm.star) ``TC.topβ ``TC.topElim_step x
  | (``Tm.elim, #[_, _, _, _, _, _, _, x]) =>
    pick (← headIs x ``Tm.ctor) ``TC.elimβ ``TC.elim_step x
  | _ => return none

end

meta def reduces (cfg : Config) (Γ : Option Expr) (t : Expr) : MetaM Bool :=
  return (← reduction? cfg Γ t).isSome

meta def variableStep (Γ i : Expr) : TacticM Step := do
  let some k ← finLit? i | return .stuck
  let some _ ← lookup Γ k | return .stuck
  applyRule ``TC.var

meta def ruleStep (Γ t : Expr) : TacticM Step := do
  let n := headOf t
  if n == ``Tm.var then return ← variableStep Γ t.appArg!
  let some r := former? n | return .next
  return .apply [r]

meta def sided? (cfg : Config) (Γ : Expr) (t : Expr) : MetaM (Option Step) := do
  for l in cfg.lemmas do
    let found ← withoutModifyingState <| withNewMCtxDepth do
      let some (lΓ, s, s', _) ← conclusion l | return none
      unless ← inContext l lΓ Γ do return none
      if ← subjectMatches s t then return some ``TC.left
      if ← subjectMatches s' t then return some ``TC.right
      return none
    if let some r := found then return some (.lemma l (some r))
  return none

meta def indexStep (t : Expr) : TacticM Step := do
  for fv in (collectFVars {} t).fvarIds do
    let (``Fin, _) := (← whnfR (← fv.getType)).getAppFnArgs | continue
    return ← rule `(tactic| fin_cases $(mkIdent (← fv.getUserName)):ident)
  return .stuck

meta def lemmaStep (cfg : Config) (Γ t₁ t₂ T : Expr) : TacticM Step := do
  let some (l, fit) ← (lemmaFor? cfg Γ t₁ t₂ T) | return .next
  match fit with
  | .exact => return .lemma l none
  | .conv => return .lemma l (some ``TC.retype)

meta def typingStep (cfg : Config) (Γ t T : Expr) : TacticM Step := do
  firstStep [lemmaStep cfg Γ t t T, ruleStep Γ t, do
    if let some s ← sided? cfg Γ t then return s
    if let some t' ← unfoldSpine? t then return .unfold t t'
    indexStep t]

meta def equalityStep (cfg : Config) (Γ t₁ t₂ T : Expr) : TacticM Step := do
  if ← reduces cfg Γ T then return ← applyRule ``TC.reduceType
  if headOf T == ``Tm.top then return ← applyRule ``TC.top_eta
  if let some s ← reduction? cfg Γ t₁ then return s
  if ← reduces cfg Γ t₂ then return ← applyRule ``DefEq.symm
  let h₁ := headOf t₁
  let h₂ := headOf t₂
  if h₁ != h₂ || (former? h₁).isNone then
    if let some t' ← unfoldSpine? t₁ then return .unfold t₁ t'
    if let some t' ← unfoldSpine? t₂ then return .unfold t₂ t'
  if h₁ == h₂ && (former? h₁).isSome then return ← ruleStep Γ t₁
  if h₁ == ``Tm.lam then return ← applyRule ``TC.eta
  if h₂ == ``Tm.lam then return ← applyRule ``DefEq.symm
  if h₂ == ``Tm.pair then return ← applyRule ``TC.pair_eta
  if h₁ == ``Tm.pair then return ← applyRule ``DefEq.symm
  return .stuck

meta def judgementStep (cfg : Config) (ty : Expr) : TacticM Step := do
  let (``DefEq, #[_, _, _, Γ, t₁, t₂, T]) := ty.getAppFnArgs | return .stuck
  if ← identical t₁ t₂ then return ← typingStep cfg Γ t₁ T
  firstStep [lemmaStep cfg Γ t₁ t₂ T, equalityStep cfg Γ t₁ t₂ T]

meta def sideStep (ty : Expr) : TacticM Step := do
  match ty.getAppFnArgs with
  | (``LE.le, _) | (``LT.lt, _) =>
    if ty.hasExprMVar then return .stuck
    if ty.hasFVar then return ← rule `(tactic| omega)
    rule `(tactic| decide)
  | (``Ren.WellTyped, #[_, _, _, ρ, _, _]) =>
    match headOf ρ with
    | ``Ren.succ => applyRule ``TC.ren_succ
    | ``Ren.lift => applyRule ``Ren.WellTyped.lift_eq
    | ``Ren.comp => applyRule ``TC.ren_comp
    | _ => return .stuck
  | (``LookupCtx, #[_, _, _, x, _]) =>
    let some k ← finLit? x | return .stuck
    let path ← (List.range k).foldlM (fun p _ => `(LookupCtx.there $p)) (← `(LookupCtx.here))
    rule `(tactic| exact $path)
  | (``WfSig, #[s, _]) =>
    match ← (evalNat (← whnf s)).run with
    | some 0 => applyRule ``WfSig.empty
    | some _ => rule `(tactic| refine WfSig.decl ?_ ?_ ?_ (by decide))
    | none => return .stuck
  | _ =>
    let .forallE _ dom _ _ := ty | return .stuck
    let (``Fin, _) := (← whnfR dom).getAppFnArgs | return .stuck
    rule `(tactic| intro k)

end Rules

section Solver

meta def reuse (g : MVarId) (ty p pty : Expr) : MetaM (List MVarId) := do
  if ← withReducible (isDefEq ty pty) then
    g.assign p
    return []
  let (``DefEq, #[_, _, Δ, Γ, _, _, T₀]) := pty.getAppFnArgs | throwError "tc: memo entry is not a judgement"
  let e ← mkFreshExprMVar (← mkAppM ``TC.Conv #[Δ, Γ, T₀, ty.appArg!])
  g.assign (← mkAppM ``TC.retype #[p, e])
  return [e.mvarId!]

meta def closedTerm (n t : Expr) : Bool :=
  let t' := t.replace fun e => if e == n then some (mkConst ``Nat.zero) else none
  !t'.hasFVar && !t.hasMVar && (t.find? (·.isAppOf ``Tm.var)).isNone

meta def typing? (ty : Expr) : Option (Expr × Expr × Expr) :=
  match ty.getAppFnArgs with
  | (``DefEq, #[_, n, _, Γ, t, t', _]) => if t == t' then some (n, Γ, t) else none
  | _ => none

meta def memoKey (ty : Expr) : MetaM (Option (Expr × Bool)) := do
  let some (n, Γ, t) := typing? ty | return if ty.hasMVar then none else some (ty, false)
  if t.hasMVar then return none
  if closedTerm n t then
    return some (← withLocalDeclD `n (mkConst ``Nat) fun nv =>
      mkLambdaFVars #[nv] (t.replace fun e => if e == n then some nv else none), true)
  return some (mkApp Γ t, false)

meta def recall (cfg : Config) (g : MVarId) (ty : Expr) : MetaM (Option (List MVarId)) := do
  let some (key, closed) ← memoKey ty | return none
  let some m := (← cfg.memo.get)[key]? | return none
  if closed then
    let some (n, Γ, _) := typing? ty | return none
    return some (← reuse g ty (m.proof.beta #[n, Γ]) (← instantiateForall m.type #[n, Γ]))
  unless m.fvars.all (← getLCtx).contains do return none
  return some (← reuse g ty m.proof m.type)

meta def remember (cfg : Config) (ty : Expr) (g : MVarId) : MetaM Unit := do
  let some (key, closed) ← memoKey ty | return
  let p ← instantiateMVars (.mvar g)
  if p.hasMVar || ty.hasMVar then return
  if closed then
    let some (n, Γ, _) := typing? ty | return
    let abstract (e : Expr) (nv Γv : Expr) : Expr :=
      (e.replace fun x => if x == Γ then some Γv else none).replace fun x =>
        if x == n then some nv else none
    let s := (← inferType Γ).appFn!.appArg!
    let (f, fty) ← withLocalDeclD `n (mkConst ``Nat) fun nv => do
      withLocalDeclD `Γ (mkApp2 (mkConst ``Ctx) s nv) fun Γv => do
        return (← mkLambdaFVars #[nv, Γv] (abstract p nv Γv),
          ← mkForallFVars #[nv, Γv] (abstract ty nv Γv))
    if f.hasFVar || fty.hasFVar then return
    unless ← isTypeCorrect f do return
    cfg.memo.modify (·.insert key { proof := f, type := fty, fvars := #[] })
  else
    cfg.memo.modify (·.insert key { proof := p, type := ty, fvars := (collectFVars {} p).fvarIds })

meta def applyLemma (g : MVarId) (l : Lemma) (through : Option Name) : MetaM (List MVarId) := do
  let (ys, _, e) ← openAbstractMVarsResult l.proof
  let (xs, _, _) ← forallMetaTelescopeReducing (← inferType e)
  let raw := mkAppN e xs
  let (target, rest) ← match through with
    | none => pure (g, [])
    | some rule =>
      let h :: rest ← g.apply (← mkConstWithFreshMVarLevels rule) | throwError "tc: no premise"
      pure (h, rest)
  let r ← nfType (← whnfR (← instantiateMVars (← inferType raw)))
  if let (``DefEq, #[_, _, _, _, s, s', _]) := r.expr.getAppFnArgs then
    if let (``DefEq, #[_, _, _, _, t, t', _]) := (← judgement target).getAppFnArgs then
      discard <| isDefEq s t
      discard <| isDefEq s' t'
  let pf ← match r.proof? with
    | some p => mkEqMP p raw
    | none => pure raw
  unless ← isDefEq (← target.getType) (← inferType pf) do throwError "tc: lemma does not apply"
  target.assign pf
  let premises ← (xs ++ ys.filter (·.isMVar)).toList.map (·.mvarId!) |>.filterM fun m =>
    return !(← m.isAssigned)
  return premises ++ rest

mutual

meta partial def solve (cfg : Config) (g : MVarId) : TacticM (List MVarId) := g.withContext do
  if ← g.isAssigned then return []
  for m in ← getMVars (← g.getType) do
    if ← isProp (← m.getType) then discard <| solve cfg m
  let ty ← instantiateMVars (← judgement g)
  if ty.isAppOf ``DefEq then return ← solveTyping cfg g
  if ty.hasMVar then return ← solveOther cfg g ty
  let key ← forallTelescope ty fun xs body => do mkForallFVars xs (← nfType body).expr
  if let some m := (← cfg.memo.get)[key]? then
    if ← isDefEq ty m.type then
      g.assign m.proof
      return []
  let left ← solveOther cfg g ty
  if left.isEmpty then
    let p ← instantiateMVars (.mvar g)
    unless p.hasMVar do cfg.memo.modify (·.insert key { proof := p, type := ty, fvars := #[] })
  return left

meta partial def solveOther (cfg : Config) (g : MVarId) (ty : Expr) : TacticM (List MVarId) := do
  match ty.getAppFnArgs with
  | (``Eq, _) => closeEquation g
  | (``TC.Conv, #[_, _, _, _, A, B]) =>
    let s ← saveState
    let some gs ← observing? (g.apply (mkConst ``TC.Conv.of_eq)) | return [g]
    if let [e] := gs then
      if (← closeEquation e).isEmpty then return []
    s.restore
    if headOf (← nfHead A).expr == ``Tm.u && headOf (← nfHead B).expr == ``Tm.u then
      return ← run cfg g (.apply [``TC.Conv.of_le])
    run cfg g (.apply [``TC.Conv.of_defEq])
  | _ => run cfg g (← sideStep ty)

meta partial def solveTyping (cfg : Config) (g : MVarId) : TacticM (List MVarId) := do
  let g ← (nfJudgement g)
  g.withContext do
    if let (``DefEq, #[_, _, _, Γ, t₁, t₂, _]) := (← judgement g).getAppFnArgs then
      if t₂.getAppFn.isMVar && !(← (reduces cfg Γ t₁)) then
        discard <| isDefEq t₂ t₁
    let ty ← instantiateMVars (← judgement g)
    if let (``DefEq, #[_, _, _, Γ, _, _, _]) := ty.getAppFnArgs then
      if let (``Env.cons, #[_, _, Γ', τ]) := Γ.getAppFnArgs then
        if ← reduces cfg (some Γ') τ then return ← run cfg g (.apply [``TC.ctxReduce])
    if let some gs ← (recall cfg g ty) then return ← solveAll cfg gs
    let inferring := (typing? ty).isNone || ty.appArg!.getAppFn.isMVar
    unless inferring do
      let (``DefEq, #[_, _, Δ, Γ, t, _, T]) := ty.getAppFnArgs | unreachable!
      let st ← saveState
      let A ← mkFreshExprMVar (← inferType T)
      let h ← mkFreshExprMVar (← mkAppM ``DefEq #[Δ, Γ, t, t, A])
      if (← solve cfg h.mvarId!).isEmpty then
        let pf ← instantiateMVars h
        if !pf.hasExprMVar then
          return ← solveAll cfg (← reuse g ty pf (← instantiateMVars (← inferType h)))
      st.restore
    let left ← run cfg g (← (judgementStep cfg ty))
    if left.isEmpty && inferring then (remember cfg (← instantiateMVars ty) g)
    return left

meta partial def solveAll (cfg : Config) (gs : List MVarId) : TacticM (List MVarId) := do
  let mut pending := gs
  let mut left := []
  let mut seen : List Expr := []
  repeat
    let mut blocked := []
    for g in pending do
      for g' in ← solve cfg g do
        unless ← g'.isAssigned do
          if (← instantiateMVars (← g'.getType)).hasExprMVar then blocked := blocked ++ [g']
          else left := left ++ [g']
    let now ← blocked.mapM fun g => do instantiateMVars (← g.getType)
    if blocked.isEmpty || now == seen then
      left := left ++ blocked
      break
    seen := now
    pending := blocked
  let open_ ← left.filterM fun g => return !(← g.isAssigned)
  let (props, data) ← open_.partitionM fun g => do isProp (← g.getType)
  return props ++ data

meta partial def run (cfg : Config) (g : MVarId) (step : Step) : TacticM (List MVarId) := do
  let path : String := (← getOptions).get `tc.log ""
  unless path.isEmpty do
    let what := match step with
      | .rule tac => m!"{tac}"
      | .apply rules => m!"{rules}"
      | .lemma l through => m!"{l.stx} via {through}"
      | .unfold _ t' => m!"unfold to {t'}"
      | .stuck => m!"stuck"
      | .next => m!"next"
    let h ← IO.FS.Handle.mk path .append
    h.putStrLn s!"{← ppExpr (← instantiateMVars (← g.getType))}\n  ↦ {← what.toString}"
    h.flush
  runStep cfg g step

meta partial def runStep (cfg : Config) (g : MVarId) : Step → TacticM (List MVarId)
  | .rule tac => do
    let some gs ← observing? (evalTacticAt tac g) | return [g]
    solveAll cfg gs
  | .apply rules => do
    for r in rules do
      if let some gs ← (observing? (g.apply (← mkConstWithFreshMVarLevels r))) then
        return ← solveAll cfg gs
    return [g]
  | .unfold t t' => do
    let ty ← instantiateMVars (← g.getType)
    let g' ← (g.replaceTargetDefEq (ty.replace fun e => if e == t then some t' else none))
    solveAll cfg (List.singleton g')
  | .lemma l through => do
    let some gs ← (observing? (applyLemma g l through)) | return [g]
    solveAll cfg gs
  | _ => return [g]

end

end Solver

meta def reportUnused (g : MVarId) (ls : Array Lemma) : TacticM Unit := do
  unless (← getOptions).getBool `tc.unused do return
  let used := (← instantiateMVars (mkMVar g)).getUsedConstants
  for l in ls do
    let (_, _, e) ← openAbstractMVarsResult l.proof
    let some n := e.getAppFn.constName? | continue
    unless used.contains n do logWarningAt l.stx m!"tc: unused lemma {n}"

meta def check (ls : Array Term) : TacticM Unit := do
  let memo ← IO.mkRef {}
  let g ← getMainGoal
  let given ← g.withContext <| ls.mapM elabLemma
  let registered ← g.withContext do
    (← Lean.labelled `tc_lemma).mapM fun n => do
      lemmaOf (mkIdent n) (← mkConstWithFreshMVarLevels n) false
  let lemmas ← g.withContext do return (← hypotheses) ++ given ++ registered
  let names ← g.withContext <| lemmas.filterMapM fun l => foldedBy l
  nfHeadCache.set {}
  reductionCache.set {}
  let opts := Options.set (← getOptions) `tc.folded (",".intercalate (names.toList.map toString))
  withOptions (fun _ => opts) do
    setGoals (← solveAll { lemmas, memo } (← getGoals))
  reportUnused g given

end TC

syntax "tc" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| tc) => TC.check #[]
  | `(tactic| tc [$ls,*]) => TC.check ls.getElems
