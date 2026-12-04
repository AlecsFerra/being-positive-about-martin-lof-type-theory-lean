module

public import PositiveTT.Typing.Substitution
public import PositiveTT.Typing.TypingProperties
public import PositiveTT.Syntax.SyntaxProperties
public import PositiveTT.Syntax.SignatureProperties
public import Mathlib.Tactic.FinCases

namespace TC

@[expose] public def Conv (Δ : Sig s) (Γ : Ctx s n) (A B : Tm s n) : Prop :=
  A = B ∨ ∃ ℓ, Δ ∣ Γ ⊢ A ≡ B ∶ 𝓤 ℓ

public theorem Conv.cast (e : Conv Δ Γ τ T) (h : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ) : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ T :=
  match e with
  | .inl e => e ▸ h
  | .inr ⟨_, c⟩ => h.conv c

public theorem var (h : Γ ∋ x ∶ τ) (e : Conv Δ Γ τ T) : Δ ∣ Γ ⊢ # x ∶ T := e.cast (DefEq.var h)

public theorem conv_red (e : Δ ∣ Γ ⊢ T ≡ T' ∶ 𝓤 ℓ) (h : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ T') :
    Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ T :=
  DefEq.conv h e.symm

public theorem u (l : ℓ + 1 ≤ ℓ') : Δ ∣ Γ ⊢ 𝓤 ℓ ∶ 𝓤 ℓ' := DefEq.cumul DefEq.u l

public theorem top : Δ ∣ Γ ⊢ ⊤̶ ∶ 𝓤 ℓ := DefEq.cumul DefEq.top (Nat.zero_le _)

public theorem pi (h₁ : Δ ∣ Γ ⊢ τ₁ ≡ τ₂ ∶ 𝓤 ℓ₁) (h₂ : Δ ∣ Γ ∷ τ₁ ⊢ υ₁ ≡ υ₂ ∶ 𝓤 ℓ₂) (l₁ : ℓ₁ ≤ ℓ)
    (l₂ : ℓ₂ ≤ ℓ) : Δ ∣ Γ ⊢ Π̶ τ₁ υ₁ ≡ Π̶ τ₂ υ₂ ∶ 𝓤 ℓ :=
  DefEq.cumul (DefEq.pi h₁ h₂) (Nat.max_le.2 ⟨l₁, l₂⟩)

public theorem sigma (h₁ : Δ ∣ Γ ⊢ τ₁ ≡ τ₂ ∶ 𝓤 ℓ₁) (h₂ : Δ ∣ Γ ∷ τ₁ ⊢ υ₁ ≡ υ₂ ∶ 𝓤 ℓ₂)
    (l₁ : ℓ₁ ≤ ℓ) (l₂ : ℓ₂ ≤ ℓ) : Δ ∣ Γ ⊢ Σ̶ τ₁ υ₁ ≡ Σ̶ τ₂ υ₂ ∶ 𝓤 ℓ :=
  DefEq.cumul (DefEq.sigma h₁ h₂) (Nat.max_le.2 ⟨l₁, l₂⟩)

public theorem id (hτ : Δ ∣ Γ ⊢ τ₁ ≡ τ₂ ∶ 𝓤 ℓ₁) (ha : Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ τ₁)
    (hb : Δ ∣ Γ ⊢ b₁ ≡ b₂ ∶ τ₁) (l : ℓ₁ ≤ ℓ) : Δ ∣ Γ ⊢ Id τ₁ a₁ b₁ ≡ Id τ₂ a₂ b₂ ∶ 𝓤 ℓ :=
  DefEq.cumul (DefEq.id hτ ha hb) l

public theorem mu (h : Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ Δ[c].indexTy) (l : Δ[c].level ≤ ℓ) :
    Δ ∣ Γ ⊢ μ c a₁ ≡ μ c a₂ ∶ 𝓤 ℓ :=
  DefEq.cumul (DefEq.mu h) l

public theorem lam (hτ : Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ) (ht : Δ ∣ Γ ∷ τ ⊢ t₁ ≡ t₂ ∶ υ)
    (hυ : Δ ∣ Γ ∷ τ ⊢ υ ∶ 𝓤 ℓ') : Δ ∣ Γ ⊢ ƛ t₁ ≡ ƛ t₂ ∶ Π̶ τ υ :=
  DefEq.lam hυ hτ ht

public theorem app (hf : Δ ∣ Γ ⊢ f₁ ≡ f₂ ∶ Π̶ τ υ) (ha : Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ τ)
    (e : Conv Δ Γ (υ [/ a₁ ]) T) : Δ ∣ Γ ⊢ f₁ a₁ ≡ f₂ a₂ ∶ T :=
  e.cast (DefEq.app hf ha)

public theorem pair (hτ : Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ) (hυ : Δ ∣ Γ ∷ τ ⊢ υ ∶ 𝓤 ℓ') (ha : Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ τ)
    (hb : Δ ∣ Γ ⊢ b₁ ≡ b₂ ∶ υ [/ a₁ ]) : Δ ∣ Γ ⊢ ⸨ a₁ , b₁ ⸩ ≡ ⸨ a₂ , b₂ ⸩ ∶ Σ̶ τ υ :=
  DefEq.pair hτ hυ ha hb

public theorem pair_nd (ha : Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ τ) (hb : Δ ∣ Γ ⊢ b₁ ≡ b₂ ∶ B)
    (hτ : Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 ℓ') :
    Δ ∣ Γ ⊢ ⸨ a₁ , b₁ ⸩ ≡ ⸨ a₂ , b₂ ⸩ ∶ Σ̶ τ ⇡ B :=
  DefEq.pair hτ hB.weaken ha (by simpa [Tm.subst1] using hb)

public theorem fst (hp : Δ ∣ Γ ⊢ p₁ ≡ p₂ ∶ Σ̶ τ υ) (e : Conv Δ Γ τ T) :
    Δ ∣ Γ ⊢ pr₁ p₁ ≡ pr₁ p₂ ∶ T :=
  e.cast (DefEq.fst hp)

public theorem snd (hp : Δ ∣ Γ ⊢ p₁ ≡ p₂ ∶ Σ̶ τ υ) (e : Conv Δ Γ (υ [/ pr₁ p₁ ]) T) :
    Δ ∣ Γ ⊢ pr₂ p₁ ≡ pr₂ p₂ ∶ T :=
  e.cast (DefEq.snd hp)

public theorem weaken (h : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ) (e : Conv Δ (Γ ∷ υ) (⇡ τ) T) :
    Δ ∣ Γ ∷ υ ⊢ ⇡ t₁ ≡ ⇡ t₂ ∶ T :=
  e.cast (DefEq.weaken h)

public theorem rename (hr : Ren.WellTyped r Γ Γ') (h : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ)
    (e : Conv Δ Γ' (τ.rename r) T) : Δ ∣ Γ' ⊢ t₁.rename r ≡ t₂.rename r ∶ T :=
  e.cast (DefEq.rename h hr)

public theorem ctor (hk : k < Δ[c].arity) (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy)
    (ht : Δ ∣ Γ ⊢ t ≡ t' ∶ Δ[c].body ⟨k, hk⟩ [/ ƛ (μ c # 0) , j ]) :
    Δ ∣ Γ ⊢ Tm.ctor c k t ≡ Tm.ctor c k t' ∶ μ c j :=
  DefEq.ctor (k := ⟨k, hk⟩) hj ht

public theorem wf_decl {B : Fin a → Tm s 2} (hΔ : ⊢ Δ) (hI : Δ ∣ ∅ ⊢ I ∶ 𝓤 ℓ)
    (hB : ∀ k, Δ ∣ ∅ ∷ Π̶ I (𝓤 ℓ) ∷ ⇡ I ⊢ B k ∶ 𝓤 ℓ) (hpos : ∀ k, (B k).VarPositive 1) :
    ⊢ (Δ ∷ ⟨ℓ, I, a, B⟩) :=
  WfSig.decl hΔ le_rfl hI hB (fun _ => le_rfl) hpos

public theorem fstβ (ha : Δ ∣ Γ ⊢ a ∶ T) (hb : Δ ∣ Γ ⊢ b ∶ B) (h : Δ ∣ Γ ⊢ a ≡ t ∶ T) :
    Δ ∣ Γ ⊢ pr₁ ⸨ a , b ⸩ ≡ t ∶ T := by
  refine DefEq.trans ?_ h
  simpa using DefEq.fstβ (υ := ⇡ B) ha (by simpa using hb)

public theorem sndβ (ha : Δ ∣ Γ ⊢ a ∶ A) (hb : Δ ∣ Γ ⊢ b ∶ T) (h : Δ ∣ Γ ⊢ b ≡ t ∶ T) :
    Δ ∣ Γ ⊢ pr₂ ⸨ a , b ⸩ ≡ t ∶ T := by
  refine DefEq.trans ?_ h
  simpa using DefEq.sndβ (υ := ⇡ T) ha (by simpa using hb)

public theorem lamβ (hm : Δ ∣ Γ ⊢ m ∶ τ) (hb : Δ ∣ Γ ∷ τ ⊢ b ∶ B) (e : Conv Δ Γ (B [/ m ]) T)
    (h : Δ ∣ Γ ⊢ b [/ m ] ≡ t ∶ T) : Δ ∣ Γ ⊢ (ƛ b) m ≡ t ∶ T :=
  (e.cast (DefEq.lamβ hb hm)).trans h

public theorem lamβ_check (hm : Δ ∣ Γ ⊢ m ∶ τ) (hb : Δ ∣ Γ ∷ τ ⊢ b ∶ ⇡ T)
    (h : Δ ∣ Γ ⊢ b [/ m ] ≡ t ∶ T) : Δ ∣ Γ ⊢ (ƛ b) m ≡ t ∶ T := by
  refine DefEq.trans ?_ h
  simpa [Tm.subst1] using DefEq.lamβ hb hm

public theorem top_eta (h₁ : Δ ∣ Γ ⊢ t₁ ∶ ⊤̶) (h₂ : Δ ∣ Γ ⊢ t₂ ∶ ⊤̶) : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ ⊤̶ :=
  (DefEq.topη h₁).trans (DefEq.topη h₂).symm

public theorem refl_conv (hτ : Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ) (ha : Δ ∣ Γ ⊢ a ∶ τ) (e : Δ ∣ Γ ⊢ a ≡ b ∶ τ) :
    Δ ∣ Γ ⊢ refl ≡ refl ∶ Id τ a b :=
  DefEq.conv (DefEq.refl hτ ha) (DefEq.id hτ ha e)

public theorem head_step (hf : Δ ∣ Γ ⊢ f ≡ f' ∶ Π̶ τ υ) (ha : Δ ∣ Γ ⊢ a ∶ τ)
    (e : Conv Δ Γ (υ [/ a ]) T) (h : Δ ∣ Γ ⊢ f' a ≡ t ∶ T) : Δ ∣ Γ ⊢ f a ≡ t ∶ T :=
  (e.cast (DefEq.app hf ha)).trans h

public theorem familyβ (ha : Δ ∣ Γ ⊢ a ∶ Δ[c].indexTy) (l : Δ[c].level ≤ ℓ)
    (h : Δ ∣ Γ ⊢ μ c a ≡ t ∶ 𝓤 ℓ) : Δ ∣ Γ ⊢ (ƛ (μ c # 0)) a ≡ t ∶ 𝓤 ℓ :=
  (DefEq.cumul (DefEq.lamβ (DefEq.mu (by simpa using DefEq.var (.here (τ := Δ[c].indexTy)))) ha) l).trans h

public theorem fst_step (hp : Δ ∣ Γ ⊢ p ≡ p' ∶ Σ̶ τ υ) (e : Conv Δ Γ τ T)
    (h : Δ ∣ Γ ⊢ pr₁ p' ≡ t ∶ T) : Δ ∣ Γ ⊢ pr₁ p ≡ t ∶ T :=
  (e.cast (DefEq.fst hp)).trans h

public theorem snd_step (hp : Δ ∣ Γ ⊢ p ≡ p' ∶ Σ̶ τ υ) (e : Conv Δ Γ (υ [/ pr₁ p ]) T)
    (h : Δ ∣ Γ ⊢ pr₂ p' ≡ t ∶ T) : Δ ∣ Γ ⊢ pr₂ p ≡ t ∶ T :=
  (e.cast (DefEq.snd hp)).trans h

public theorem compute (h : Δ ∣ Γ ⊢ t₁ ≡ s ∶ τ) (e : Conv Δ Γ τ T) (h' : Δ ∣ Γ ⊢ s ≡ t₂ ∶ T) :
    Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ T :=
  (e.cast h).trans h'

public theorem cast (h : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ) (e : τ = T) : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ T := e ▸ h

public theorem result (h : Δ ∣ Γ ⊢ s ≡ t ∶ τ) (e : Conv Δ Γ τ T) : Δ ∣ Γ ⊢ t ≡ t ∶ T :=
  e.cast h.symm.wf_left

public theorem contract (h : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ T) : Δ ∣ Γ ⊢ t₁ ∶ T := h.wf_left

public theorem eta (hτ : Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ) (hυ : Δ ∣ Γ ∷ τ ⊢ υ ∶ 𝓤 ℓ') (hf : Δ ∣ Γ ⊢ f ∶ Π̶ τ υ)
    (h : Δ ∣ Γ ∷ τ ⊢ t ≡ ⇡ f # 0 ∶ υ) : Δ ∣ Γ ⊢ ƛ t ≡ f ∶ Π̶ τ υ :=
  (DefEq.lam hυ hτ h).trans (DefEq.lamη hf).symm

public theorem ren_succ : Ren.WellTyped Ren.succ Γ (Γ ∷ υ) := fun h => LookupCtx.there h

public theorem ren_comp (h₁ : Ren.WellTyped r₁ Γ Γ') (h₂ : Ren.WellTyped r₂ Γ' Γ'') :
    Ren.WellTyped (r₁.comp r₂) Γ Γ'' := fun h => by
  simpa [Tm.rename_rename] using h₂ (h₁ h)

public theorem rename_succ (t : Tm s n) : t.rename Ren.succ = ⇡ t := rfl

public theorem rename_comp_succ (t : Tm s n) (r : Ren n m) :
    t.rename (r.comp Ren.succ) = ⇡ (t.rename r) :=
  (Tm.rename_rename t r Ren.succ).symm

end TC

open Lean Elab Tactic Meta

namespace TC

section Syntax

meta def constructors : List Name :=
  [``Tm.var, ``Tm.u, ``Tm.top, ``Tm.star, ``Tm.pi, ``Tm.lam, ``Tm.app, ``Tm.sigma, ``Tm.pair,
   ``Tm.fst, ``Tm.snd, ``Tm.id, ``Tm.refl, ``Tm.j, ``Tm.mu, ``Tm.ctor, ``Tm.elim, ``Tm.topElim]

meta def substitutions : List Name := [``Tm.weaken, ``Tm.rename, ``Tm.subst, ``Tm.subst1, ``Tm.subst2]

meta def signatureOps : List Name :=
  [``Tm.embed, ``Tm.ofClosed, ``Tm.weakenUnder2, ``Tm.map, ``Tm.comap,
   ``Decl.body, ``Decl.indexTy, ``Decl.methodTy, ``Decl.down, ``Decl.total, ``Decl.up]

meta def opaqueOps : List Name := [``Tm.weaken, ``Tm.rename, ``Tm.subst, ``Decl.recursor]

meta def uninferable : List Name :=
  [``Tm.lam, ``Tm.ctor, ``Tm.refl, ``Tm.elim, ``Tm.j, ``Tm.topElim, ``Decl.recursor]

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

meta def renamings : MetaM SimpTheorems := do
  (← ({} : SimpTheorems).addConst ``TC.rename_succ).addConst ``TC.rename_comp_succ

meta def simpRewrite? (e : Expr) : MetaM (Option Simp.Result) := do
  if let some r ← rootRewrite? e (← renamings) then return some r
  if let some r ← rootRewrite? e then return some r
  unless e.appArg!.getAppFn.isConst do return none
  simpWith #[← getSimpTheorems] e

meta def substEquations? (e : Expr) : MetaM (Option Simp.Result) := do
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
  let e' ← whnf e
  if e' == e then return same e
  nf e'

meta partial def push (r : Simp.Result) : MetaM Simp.Result := do
  let e := r.expr
  let t := e.appArg!
  if isConstructor t then
    if let some r' ← substEquations? e then return ← chain [r, r', ← nf r'.expr]
  if let some r' ← simpRewrite? e then return ← chain [r, r', ← nf r'.expr]
  if let some t' ← unfoldUnder? e.appFn! t then return ← chain [r, ← nf (mkApp e.appFn! t')]
  return r

meta partial def unfoldUnder? (op t : Expr) : MetaM (Option Expr) := do
  unless t.getAppFn.isConst do return none
  let some t' ← unfoldDefinition? t | do
    let t' ← whnf t
    return if isConstructor t' then some t' else none
  let t' ← whnfCore t'
  if isConstructor t' then return some t'
  if (← rootRewrite? (mkApp op t')).isSome then return some t'
  unfoldUnder? op t'

end

meta def folded : MetaM (List String) := do
  return (Options.get (← getOptions) `tc.folded "").splitOn ","

meta partial def nfHead (e : Expr) (keep : Bool := true) : MetaM Simp.Result := do
  let r ← nf e
  let n := headOf r.expr
  if n.isAnonymous || constructors.contains n || opaqueOps.contains n then return r
  if keep && (← folded).contains n.toString then return r
  let some e' ← unfoldDefinition? r.expr | return r
  let e' ← whnfCore e'
  if let some m := e'.getAppFn.constName? then
    if ← isMatcher m then return r
  chain [r, same e', ← nfHead e' keep]

meta partial def nfCtx (Γ : Expr) : MetaM Simp.Result := do
  let Γ ← instantiateMVars Γ
  match Γ.getAppFnArgs with
  | (``Env.cons, #[α, n, ρ, v]) => congr Γ.getAppFn #[same α, same n, ← nfCtx ρ, ← nf v]
  | _ => return same Γ

meta def judgement (g : MVarId) : MetaM Expr := do
  whnfR (← instantiateMVars (← g.getType))

meta def nfJudgement (g : MVarId) : MetaM MVarId := do
  let ty ← judgement g
  let (``DefEq, #[s, n, Δ, Γ, t₁, t₂, T]) := ty.getAppFnArgs | return g
  let r ← congr ty.getAppFn
    #[same s, same n, same Δ, ← nfCtx Γ, ← nfHead t₁, ← nfHead t₂, ← nfHead T]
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

meta structure Config where
  lemmas : Array Lemma
  memo : IO.Ref (Std.HashMap Expr Expr)
  rewrites : Option SimpTheorems

meta inductive Fit where
  | exact
  | conv

meta def conclusion (l : Lemma) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let (_, _, e) ← openAbstractMVarsResult l.proof
  let (_, _, concl) ← forallMetaTelescopeReducing (← inferType e)
  let (``DefEq, #[_, _, _, Γ, s, s', τ]) := (← whnfR concl).getAppFnArgs | return none
  return some (Γ, s, s', τ)

meta def inContext (l : Lemma) (lΓ : Expr) (Γ : Option Expr) : MetaM Bool := do
  unless l.hypothesis do return true
  let some Γ := Γ | return false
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

meta def computation? (cfg : Config) (Γ : Option Expr) (t : Expr) (backwards : Bool) :
    MetaM (Option Lemma) := do
  let th ← headsOf t
  cfg.lemmas.findM? fun l => do
    unless l.kind == .computation && compatible (if backwards then l.heads' else l.heads) th do
      return false
    if backwards && !l.hypothesis then return false
    withoutModifyingState <| withNewMCtxDepth do
      let some (lΓ, s, s', _) ← conclusion l | return false
      unless ← inContext l lΓ Γ do return false
      subjectMatches (if backwards then s' else s) t

meta def computing? (cfg : Config) (Γ : Option Expr) (t : Expr) : MetaM (Option Lemma) :=
  computation? cfg Γ t false

meta def rewriteSet (lemmas : Array Lemma) : TacticM (Option SimpTheorems) := do
  let mut thms : SimpTheorems := {}
  let mut any := false
  for l in lemmas do
    let `($n:ident) := l.stx | continue
    let some c ← observing? (realizeGlobalConstNoOverloadWithInfo n) | continue
    match ← getConstInfo c with
    | .defnInfo _ =>
      thms ← thms.addDeclToUnfold c
      any := true
    | .thmInfo i =>
      if ← forallTelescopeReducing i.type fun _ b => return b.isEq then
        thms ← thms.addConst c
        any := true
    | _ => pure ()
  return if any then some thms else none

end Lemmas

section Views

meta structure Redex where
  rule : Name
  reduct : Expr
  synthesised : List Expr
  checking : Option (Name × List Expr)

meta def redex? (t : Expr) (through : Bool := true) : MetaM (Option Redex) := do
  match t.getAppFnArgs with
  | (``Tm.fst, #[_, _, p]) =>
    let (``Tm.pair, #[_, _, a, b]) := (← nfHead p !through).expr.getAppFnArgs | return none
    return some ⟨``TC.fstβ, a, [a, b], some (``TC.fstβ, [b])⟩
  | (``Tm.snd, #[_, _, p]) =>
    let (``Tm.pair, #[_, _, a, b]) := (← nfHead p !through).expr.getAppFnArgs | return none
    return some ⟨``TC.sndβ, b, [a, b], some (``TC.sndβ, [a])⟩
  | (``Tm.app, #[_, _, f, m]) =>
    let (``Tm.lam, #[_, _, b]) := (← nfHead f false).expr.getAppFnArgs | return none
    if let (``Tm.mu, #[_, _, c, v]) := (← nf b).expr.getAppFnArgs then
      if let (``Tm.var, #[_, _, i]) := v.getAppFnArgs then
        if (← finLit? i) == some 0 then
          return some ⟨``TC.familyβ, ← mkAppM ``Tm.mu #[c, m], [], some (``TC.familyβ, [])⟩
    return some ⟨``TC.lamβ, ← mkAppM ``Tm.subst1 #[b, m], [m, b], some (``TC.lamβ_check, [m])⟩
  | _ => return none

meta partial def contracted (t : Expr) : MetaM Expr := do
  if let some r ← redex? (← nfHead t).expr then
    if r.rule == ``TC.familyβ then return r.reduct
  match t.getAppFnArgs with
  | (``Tm.pi, #[_, _, τ, υ]) => rebuild ``Tm.pi t τ υ
  | (``Tm.sigma, #[_, _, τ, υ]) => rebuild ``Tm.sigma t τ υ
  | _ => return t
where
  rebuild (c : Name) (t τ υ : Expr) : MetaM Expr := do
    let τ' ← contracted τ
    let υ' ← contracted υ
    if τ' == τ && υ' == υ then return t
    mkAppM c #[τ', υ']

meta partial def projected (t : Expr) : MetaM Expr := do
  match t.getAppFnArgs with
  | (``Tm.fst, #[_, _, p]) =>
    if let (``Tm.pair, #[_, _, a, _]) := p.getAppFnArgs then return ← projected a
  | (``Tm.snd, #[_, _, p]) =>
    if let (``Tm.pair, #[_, _, _, b]) := p.getAppFnArgs then return ← projected b
  | _ => pure ()
  unless t.getAppFn.isConst do return t
  let args := t.getAppArgs
  let args' ← args.mapM fun a => do
    if (← whnfR (← inferType a)).isAppOf ``Tm then projected a else pure a
  if args' == args then return t
  return mkAppN t.getAppFn args'

meta def binderContracted? (T : Expr) : MetaM (Option Expr) := do
  let (c, τ, υ) ← match T.getAppFnArgs with
    | (``Tm.pi, #[_, _, τ, υ]) => pure (``Tm.pi, τ, υ)
    | (``Tm.sigma, #[_, _, τ, υ]) => pure (``Tm.sigma, τ, υ)
    | _ => return none
  let τ' ← contracted τ
  if τ' == τ then return none
  return some (← mkAppM c #[τ', υ])

meta inductive Expected where
  | unknown
  | universe (level : Option Expr)
  | pi
  | sigma
  | id
  | mu
  | top
  | other

meta def expected (T : Expr) : Expected :=
  match T.getAppFnArgs with
  | (``Tm.u, #[_, _, ℓ]) => .universe (if ℓ.hasExprMVar then none else some ℓ)
  | (``Tm.pi, _) => .pi
  | (``Tm.sigma, _) => .sigma
  | (``Tm.id, _) => .id
  | (``Tm.mu, _) => .mu
  | (``Tm.top, _) => .top
  | _ => if T.getAppFn.isMVar then .unknown else .other

meta def mode (t₂ T : Expr) : Expected :=
  if t₂.getAppFn.isMVar && T.hasExprMVar then .unknown else expected T

meta structure Elimination where
  rule : Name
  step : Name
  subject : Expr

meta def eliminated? (t : Expr) : Option Elimination :=
  match t.getAppFnArgs with
  | (``Tm.app, #[_, _, f, _]) => some ⟨``TC.app, ``TC.head_step, f⟩
  | (``Tm.fst, #[_, _, p]) => some ⟨``TC.fst, ``TC.fst_step, p⟩
  | (``Tm.snd, #[_, _, p]) => some ⟨``TC.snd, ``TC.snd_step, p⟩
  | _ => none

meta partial def obstruction? (cfg : Config) (t : Expr) : MetaM (Option Expr) := do
  let t := (← nfHead t).expr
  if let some _ ← lemmaFor? cfg none t t (← mkFreshExprMVar none) then return none
  if let some e := eliminated? t then return ← obstruction? cfg e.subject
  if let (``Tm.pair, #[_, _, a, b]) := t.getAppFnArgs then
    if let some o ← obstruction? cfg a then return some o
    return ← obstruction? cfg b
  return if uninferable.contains (headOf t) then some t else none

meta def unobstructed (cfg : Config) (ts : List Expr) : MetaM Bool := do
  return (← ts.findSomeM? fun t => obstruction? cfg t).isNone

meta def foldedBy (cfg : Config) (l : Lemma) : TacticM (Option Name) := withoutModifyingState do
  unless l.kind == .typing || l.kind == .congruence do return none
  let some (_, s, _, _) ← conclusion l | return none
  let some n := s.getAppFn.constName? | return none
  let some (.defnInfo _) := (← getEnv).find? n | return none
  if (← obstruction? cfg (← nfHead s false).expr).isNone then return none
  return some n

meta partial def steps (cfg : Config) (t : Expr) : MetaM Bool := do
  if let some _ ← computing? cfg none t then return true
  if let some _ ← redex? t then return true
  let some e := eliminated? (← nfHead t).expr | return false
  steps cfg e.subject

meta partial def lookup (Γ : Expr) (k : Nat) : MetaM (Option Expr) := do
  let (``Env.cons, #[_, _, Γ', τ]) := (← instantiateMVars Γ).getAppFnArgs | return none
  let some τ ← if k == 0 then pure (some τ) else lookup Γ' (k - 1) | return none
  return some (← nfHead (← mkAppM ``Tm.weaken #[τ])).expr

end Views

section Rules

meta inductive Step where
  | rule (tac : TSyntax `tactic)
  | lemma (l : Lemma) (through : Option Name)
  | synthesise
  | stuck
  | next

meta def firstStep : List (TacticM Step) → TacticM Step
  | [] => return .stuck
  | s :: ss => do
    match ← s with
    | .next => firstStep ss
    | step => return step

meta def term (e : Expr) : TacticM Term := Term.exprToSyntax e

meta def rule (tac : TacticM (TSyntax `tactic)) : TacticM Step := return .rule (← tac)

meta def applyRule (n : Name) : TacticM Step := rule `(tactic| apply $(mkIdent n))

meta def synthesising (cfg : Config) (t : Expr) (n : Option Name) : TacticM Step := do
  if let some _ ← obstruction? cfg t then return .stuck
  match n with
  | some n => applyRule n
  | none => return .synthesise

meta def βRule? (cfg : Config) (r : Redex) (exp : Expected) : MetaM (Option Name) := do
  if ← unobstructed cfg r.synthesised then return some r.rule
  match exp, r.checking with
  | .unknown, _ => return none
  | _, some (n, ts) => return if ← unobstructed cfg ts then some n else none
  | _, none => return none

meta partial def headComputes (cfg : Config) (Γ t : Expr) : MetaM Bool := do
  let some e := eliminated? t | return false
  if (← computing? cfg Γ e.subject).isSome then return true
  headComputes cfg Γ e.subject

meta def reductionStep (cfg : Config) (Γ : Expr) (same : Bool) (t₁ t₂ T : Expr) : TacticM Step := do
  if let some r ← redex? T then
    return ← rule `(tactic| apply TC.conv_red (T' := $(← term r.reduct)))
  let T' ← projected T
  if T' != T then return ← rule `(tactic| apply TC.conv_red (T' := $(← term T')))
  if let some T' ← binderContracted? T then
    return ← rule `(tactic| apply TC.conv_red (T' := $(← term T')))
  if ← steps cfg T then return ← rule `(tactic| apply TC.conv_red)
  unless same do
    if (← computing? cfg Γ t₁).isSome then return .next
  if let some r ← redex? t₁ (through := !same) then
    let some n ← βRule? cfg r (mode t₂ T) | return .next
    if same then return ← rule `(tactic| apply TC.contract (t₂ := $(← term r.reduct)))
    return ← rule `(tactic| apply $(mkIdent n))
  if same then
    if ← headComputes cfg Γ t₁ then return ← rule `(tactic| apply TC.contract)
    return .next
  if let .top := expected T then
    unless t₁.hasExprMVar || t₂.hasExprMVar do return ← rule `(tactic| apply TC.top_eta)
  if let some _ ← redex? t₂ then return ← rule `(tactic| apply DefEq.symm)
  match headOf t₁, headOf t₂ with
  | ``Tm.lam, ``Tm.lam => return .next
  | ``Tm.lam, _ => rule `(tactic| apply TC.eta)
  | _, ``Tm.lam => rule `(tactic| apply DefEq.symm)
  | _, _ => return .next

meta def headStep (cfg : Config) (t : Expr) : TacticM (Option (TSyntax `tactic)) := do
  let some e := eliminated? (← nfHead t).expr | return none
  unless ← steps cfg e.subject do return none
  return some (← `(tactic| apply $(mkIdent e.step)))

meta def computationStep (cfg : Config) (Γ t₁ t₂ : Expr) : TacticM Step := do
  if let some l ← computing? cfg Γ t₁ then return .lemma l (some ``TC.compute)
  if let some tac ← headStep cfg t₁ then return .rule tac
  if let some _ ← computing? cfg Γ t₂ then return ← rule `(tactic| apply DefEq.symm)
  if let some _ ← headStep cfg t₂ then return ← rule `(tactic| apply DefEq.symm)
  return .next

meta def lemmaStep (cfg : Config) (Γ : Expr) (same : Bool) (t₁ t₂ T : Expr) : TacticM Step := do
  unless same || t₂.getAppFn.isMVar do
    if let some (l, fit) ← lemmaFor? cfg Γ t₁ t₂ T then
      match fit with
      | .exact => return .lemma l none
      | .conv => return .synthesise
  unless same do return ← computationStep cfg Γ t₁ t₂
  let some (l, fit) ← lemmaFor? cfg Γ t₁ t₁ T | do
    if let some l ← computing? cfg Γ t₁ then return .lemma l (some ``TC.compute)
    let some l ← computation? cfg Γ t₁ true | return .next
    return .lemma l (some ``TC.result)
  match fit with
  | .exact => return .lemma l none
  | .conv =>
    if [``Tm.refl, ``Tm.pair, ``Tm.lam, ``Tm.ctor].contains (headOf (← nfHead t₁).expr) then
      return .next
    return .synthesise

meta def variableStep (Γ i : Expr) : TacticM Step := do
  let some k ← finLit? i | return .stuck
  let some _ ← lookup Γ k | return .stuck
  let path ← (List.range k).foldlM (fun p _ => `(LookupCtx.there $p)) (← `(LookupCtx.here))
  rule `(tactic| apply TC.var $path)

meta def former? (n : Name) : Option (Name × Name) :=
  match n with
  | ``Tm.u => some (``TC.u, ``DefEq.u)
  | ``Tm.top => some (``TC.top, ``DefEq.top)
  | ``Tm.pi => some (``TC.pi, ``DefEq.pi)
  | ``Tm.sigma => some (``TC.sigma, ``DefEq.sigma)
  | ``Tm.id => some (``TC.id, ``DefEq.id)
  | ``Tm.mu => some (``TC.mu, ``DefEq.mu)
  | _ => none

meta def neutral : List Name := [``Tm.var, ``Tm.app, ``Tm.fst, ``Tm.snd, ``Tm.weaken, ``Tm.rename]

meta def structuralStep (cfg : Config) (Γ t₁ t₂ T : Expr) : TacticM Step := do
  let n := headOf t₁
  let m := mode t₂ T
  let inUniverse := m matches .universe (some _)
  if n.isAnonymous then
    unless t₁.getAppFn.isFVar do return .stuck
    return ← if inUniverse then applyRule ``DefEq.cumul else pure .stuck
  if let some (graded, plain) := former? n then
    match m with
    | .universe (some _) => return ← applyRule graded
    | .other => return .synthesise
    | _ => return ← applyRule plain
  if inUniverse && neutral.contains n then return ← applyRule ``DefEq.cumul
  if let some e := eliminated? t₁ then
    return ← synthesising cfg t₁ (if m matches .unknown then some e.rule else none)
  match n, m with
  | ``Tm.var, _ => variableStep Γ t₁.appArg!
  | ``Tm.weaken, _ => applyRule ``TC.weaken
  | ``Tm.rename, _ => applyRule ``TC.rename
  | ``Tm.star, _ => applyRule ``DefEq.star
  | ``Tm.lam, .pi => applyRule ``TC.lam
  | ``Tm.pair, .sigma =>
    if T.appArg!.hasExprMVar then synthesising cfg t₁ ``TC.pair_nd else applyRule ``TC.pair
  | ``Tm.pair, .unknown => synthesising cfg t₁ ``TC.pair_nd
  | ``Tm.refl, .id => applyRule ``TC.refl_conv
  | ``Tm.ctor, .mu => applyRule ``TC.ctor
  | _, _ => return .stuck

meta def indexStep (t : Expr) : TacticM Step := do
  for fv in (collectFVars {} t).fvarIds do
    let (``Fin, _) := (← whnfR (← fv.getType)).getAppFnArgs | continue
    return ← rule `(tactic| fin_cases $(mkIdent (← fv.getUserName)):ident)
  return .stuck

meta def typingStep (cfg : Config) (ty : Expr) : TacticM Step := do
  let (``DefEq, #[_, _, _, Γ, t₁, t₂, T]) := ty.getAppFnArgs | return .stuck
  let same ← identical t₁ t₂
  match ← firstStep [reductionStep cfg Γ same t₁ t₂ T, lemmaStep cfg Γ same t₁ t₂ T,
      structuralStep cfg Γ t₁ t₂ T] with
  | .stuck => indexStep t₁
  | step => return step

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
  | (``WfSig, #[s, _]) =>
    match ← (evalNat (← whnf s)).run with
    | some 0 => applyRule ``WfSig.empty
    | some _ => rule `(tactic| refine TC.wf_decl ?_ ?_ ?_ (by decide))
    | none => return .stuck
  | _ =>
    let .forallE _ dom _ _ := ty | return .stuck
    let (``Fin, _) := (← whnfR dom).getAppFnArgs | return .stuck
    rule `(tactic| (intro k; fin_cases k))

end Rules

section Solver

meta def memoKey (ty : Expr) : Expr :=
  if ty.getAppArgs.back!.isAppOf ``Tm.u then mkAppN ty.getAppFn (ty.getAppArgs.pop.push (mkConst ``Unit))
  else ty

meta def recall? (cfg : Config) (ty : Expr) : MetaM (Option Expr) := do
  let some p := (← cfg.memo.get)[memoKey ty]? | return none
  let lctx ← getLCtx
  if p.hasAnyFVar (fun fv => !lctx.contains fv) then return none
  unless ← withReducible (isDefEq ty (← inferType p)) do return none
  return some p

meta def applyLemma (g : MVarId) (l : Lemma) (through : Option Name) : MetaM (List MVarId) := do
  let (ys, _, e) ← openAbstractMVarsResult l.proof
  let (xs, _, _) ← forallMetaTelescopeReducing (← inferType e)
  let pf := mkAppN e xs
  let rest ← match through with
    | none =>
      unless ← isDefEq (← g.getType) (← inferType pf) do throwError "tc: lemma does not apply"
      g.assign pf
      pure []
    | some rule =>
      let h :: rest ← g.apply (← mkConstWithFreshMVarLevels rule) | throwError "tc: no premise"
      unless ← isDefEq (← h.getType) (← inferType pf) do throwError "tc: lemma does not apply"
      h.assign pf
      pure rest
  let premises ← (xs ++ ys.filter (·.isMVar)).toList.map (·.mvarId!) |>.filterM fun m =>
    return !(← m.isAssigned)
  return premises ++ rest

mutual

meta partial def solve (cfg : Config) (g : MVarId) : TacticM (List MVarId) := g.withContext do
  if ← g.isAssigned then return []
  for m in ← getMVars (← g.getType) do
    if ← isProp (← m.getType) then discard <| solve cfg m
  let ty ← judgement g
  match ty.getAppFnArgs with
  | (``DefEq, _) => solveTyping cfg g
  | (``Eq, _) => closeEquation g
  | (``TC.Conv, _) =>
    let s ← saveState
    let [e] ← evalTacticAt (← `(tactic| refine Or.inl ?_)) g | return [g]
    if (← closeEquation e).isEmpty then return []
    s.restore
    run cfg g (.rule (← `(tactic| (apply Or.inr; apply Exists.intro))))
  | _ => run cfg g (← sideStep ty)

meta partial def solveTyping (cfg : Config) (g : MVarId) : TacticM (List MVarId) := do
  let g ← match cfg.rewrites with
    | some thms => match ← simpWith #[thms] (← g.getType) with
      | some r => retarget g r
      | none => pure g
    | none => pure g
  let g ← nfJudgement g
  g.withContext do
    if let (``DefEq, #[_, _, _, _, t₁, t₂, _]) := (← judgement g).getAppFnArgs then
      if t₂.getAppFn.isMVar && !(← steps cfg t₁) then discard <| isDefEq t₂ t₁
    let ty ← instantiateMVars (← judgement g)
    let closed := !(memoKey ty).hasMVar
    if closed then
      if let some p ← recall? cfg ty then
        g.assign p
        return []
    let left ← run cfg g (← typingStep cfg ty)
    if closed && left.isEmpty then
      let p ← instantiateMVars (.mvar g)
      unless p.hasMVar do cfg.memo.modify (·.insert (memoKey ty) p)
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

meta partial def run (cfg : Config) (g : MVarId) : Step → TacticM (List MVarId)
  | .rule tac => do
    let some gs ← observing? (evalTacticAt tac g) | return [g]
    solveAll cfg gs
  | .lemma l through => do
    let some gs ← observing? (applyLemma g l through) | return [g]
    solveAll cfg gs
  | .synthesise => synthesise cfg g
  | _ => return [g]

meta partial def synthesise (cfg : Config) (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let ty ← judgement g
  let (``DefEq, #[s, n, Δ, Γ, t₁, t₂, T]) := ty.getAppFnArgs | return [g]
  let τ ← mkFreshExprMVar (← inferType T)
  let h ← mkFreshExprMVar (mkAppN ty.getAppFn #[s, n, Δ, Γ, t₁, t₂, τ])
  let left ← solve cfg h.mvarId!
  let τ ← instantiateMVars τ
  if τ.hasExprMVar then return [g]
  let e ← mkFreshExprMVar (← mkEq τ T)
  if (← closeEquation e.mvarId!).isEmpty then
    g.assign (← mkAppM ``TC.cast #[h, e])
    return left
  let ℓ ← mkFreshExprMVar (mkConst ``Nat)
  let c ← mkFreshExprMVar (mkAppN ty.getAppFn #[s, n, Δ, Γ, τ, T, mkAppN (mkConst ``Tm.u) #[s, n, ℓ]])
  g.assign (← mkAppM ``DefEq.conv #[h, c])
  solveAll cfg (left ++ [c.mvarId!, ℓ.mvarId!])

end

end Solver

meta def check (ls : Array Term) : TacticM Unit := do
  let memo ← IO.mkRef {}
  let lemmas ← (← getMainGoal).withContext do return (← hypotheses) ++ (← ls.mapM elabLemma)
  let bare : Config := { lemmas := #[], memo, rewrites := none }
  let names ← (← getMainGoal).withContext <| lemmas.filterMapM (foldedBy bare)
  let opts := Options.set (← getOptions) `tc.folded (",".intercalate (names.toList.map toString))
  let rewrites ← rewriteSet lemmas
  withOptions (fun _ => opts) do
    setGoals (← solveAll { lemmas, memo, rewrites } (← getGoals))

end TC

syntax "tc" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| tc) => TC.check #[]
  | `(tactic| tc [$ls,*]) => TC.check ls.getElems
