module

public import PositiveTT.Typing.Substitution
public import PositiveTT.Tactic.TcAttr
public import Mathlib.Tactic.FinCases
public import PositiveTT.Syntax.SyntaxProperties
public import PositiveTT.Syntax.SignatureProperties

@[simp] public theorem Fin.succ_two_eq_three' (n : Nat) : Fin.succ (2 : Fin (n + 3)) = 3 := rfl

@[simp] public theorem Fin.succ_three_eq_four (n : Nat) : Fin.succ (3 : Fin (n + 4)) = 4 := rfl

@[simp] public theorem Fin.succ_four_eq_five (n : Nat) : Fin.succ (4 : Fin (n + 5)) = 5 := rfl

@[simp] public theorem Fin.succ_five_eq_six (n : Nat) : Fin.succ (5 : Fin (n + 6)) = 6 := rfl

declare_syntax_cat tlArg

syntax ident : tlArg

syntax "(" ident " under " num ")" : tlArg

meta def Tm.liftSubstStx : Nat → Lean.Term → Lean.MacroM Lean.Term
  | 0, e => pure e
  | k + 1, e => do Tm.liftSubstStx k (← `(Subst.lift $e))

meta def Tm.liftRenStx : Nat → Lean.Term → Lean.MacroM Lean.Term
  | 0, e => pure e
  | k + 1, e => do Tm.liftRenStx k (← `(Ren.lift $e))

syntax "term_lemmas " ("public ")? ident " : " ident tlArg* (" under " num)? " in " term : command

meta def Tm.termLemmas (pub : Bool) (p h : Lean.Ident) (xs : Array (Lean.Ident × Nat)) (d : Nat)
    (S : Lean.Term) : Lean.MacroM (Lean.TSyntax `command) := do
  let fresh (x : Lean.Name) : Lean.MacroM Lean.Ident :=
    return Lean.mkIdent (← Lean.MonadQuotation.addMacroScope x)
  let n ← fresh `n
  let m ← fresh `m
  let σ ← fresh `σ
  let r ← fresh `r
  let ps := Lean.mkIdent (.mkSimple (p.getId.getString! ++ "_subst"))
  let pr := Lean.mkIdent (.mkSimple (p.getId.getString! ++ "_rename"))
  let pw := Lean.mkIdent (.mkSimple (p.getId.getString! ++ "_weaken"))
  let liftS := Tm.liftSubstStx
  let liftR := Tm.liftRenStx
  let depth (k : Nat) : Lean.MacroM Lean.Term :=
    if k == 0 then `($n) else `($n + $(Lean.quote k))
  let ys := xs.map (·.1)
  let bs ← xs.mapM fun (x, k) => do `(Lean.Parser.Term.bracketedBinderF| ($x : Tm $S $(← depth k)))
  let subs ← xs.mapM fun (x, k) => do `(($x).subst $(← liftS k σ))
  let rens ← xs.mapM fun (x, k) => do `(($x).rename $(← liftR k r))
  let ws ← xs.mapM fun (x, k) => do
    if k == 0 then `(⇡ $x) else `(($x).rename $(← liftR k (← `(Ren.succ))))
  let D ← depth d
  let thms : Array (Lean.TSyntax `command) := #[
    ← `(@[simp, tc_subst] theorem $ps:ident {$n $m : Nat} ($σ : Subst $n $m $S) $bs:bracketedBinder* :
          (($h $ys*) : Tm $S $D).subst $(← liftS d σ) = $h $subs* := by
        first
        | rfl
        | (simp [$h:ident]; done)
        | (simp [$h:ident, Tm.weaken_subst]; done)
        | (simp [$h:ident, Tm.weaken_subst]; exact Subsingleton.elim _ _)),
    ← `(@[simp, tc_subst] theorem $pr:ident {$n $m : Nat} ($r : Ren $n $m) $bs:bracketedBinder* :
          (($h $ys*) : Tm $S $D).rename $(← liftR d r) = $h $rens* := by
        simp [Tm.rename_eq_subst, Subst.ren_lift, $ps:ident])]
  let thms ← if d == 0 then
      pure (thms.push (← `(@[simp, tc_subst] theorem $pw:ident {$n : Nat} $bs:bracketedBinder* :
          ⇡ (($h $ys*) : Tm $S $n) = $h $ws* :=
        $pr Ren.succ $ys*)))
    else pure thms
  let cmds ← if pub then pure (#[← `(public section)] ++ thms ++ #[← `(end)]) else pure thms
  return ⟨Lean.mkNullNode (cmds.map (·.raw))⟩

meta def Tm.tlArgs (as : Array (Lean.TSyntax `tlArg)) : Array (Lean.Ident × Nat) :=
  as.map fun a =>
    if a.raw.getNumArgs == 1 then (⟨a.raw[0]⟩, 0)
    else (⟨a.raw[1]⟩, (a.raw[3].isNatLit?).getD 0)

macro_rules
  | `(term_lemmas public $p:ident : $h:ident $as:tlArg* $[under $d:num]? in $S) =>
    Tm.termLemmas true p h (Tm.tlArgs as) ((d.map (·.getNat)).getD 0) S
  | `(term_lemmas $p:ident : $h:ident $as:tlArg* $[under $d:num]? in $S) =>
    Tm.termLemmas false p h (Tm.tlArgs as) ((d.map (·.getNat)).getD 0) S

syntax "motive_lemmas " ident " : " ident (ppSpace ident)* " in " term :
  command

meta def Tm.motiveLemmas (p h : Lean.Ident) (xs : Array Lean.Ident) (S : Lean.Term) :
    Lean.MacroM (Lean.TSyntax `command) := do
  let fresh (x : Lean.Name) : Lean.MacroM Lean.Ident :=
    return Lean.mkIdent (← Lean.MonadQuotation.addMacroScope x)
  let n ← fresh `n
  let m ← fresh `m
  let σ ← fresh `σ
  let ps := Lean.mkIdent (.mkSimple (p.getId.getString! ++ "_subst"))
  let bs ← xs.mapM fun x => `(Lean.Parser.Term.bracketedBinderF| ($x : Tm $S $n))
  let subs ← xs.mapM fun x => `(($x).subst $σ)
  let thm ← `(command|
    @[simp, tc_subst] theorem $ps:ident {$n $m : Nat} ($σ : Subst $n $m $S) $bs:bracketedBinder* :
        (($h $xs*) : Tm $S ($n + 2)).subst (Subst.lift (Subst.lift $σ)) = $h $subs* := by
      first | rfl | (simp [$h:ident, Tm.weaken_subst]; done) | (simp [$h:ident, Tm.weaken_subst]; rfl))
  return thm

macro_rules
  | `(motive_lemmas $p:ident : $h:ident $xs:ident* in $S) => Tm.motiveLemmas p h xs S

syntax "method_lemmas " ident (ppSpace ident)* " in " term : command

meta def Tm.methodLemmas (e : Lean.Ident) (xs : Array Lean.Ident) (S : Lean.Term) :
    Lean.MacroM (Lean.TSyntax `command) := do
  let fresh (x : Lean.Name) : Lean.MacroM Lean.Ident :=
    return Lean.mkIdent (← Lean.MonadQuotation.addMacroScope x)
  let n ← fresh `n
  let m ← fresh `m
  let σ ← fresh `σ
  let k ← fresh `k
  let es := Lean.mkIdent (.mkSimple (e.getId.getString! ++ "_subst"))
  let bs ← xs.mapM fun x => `(Lean.Parser.Term.bracketedBinderF| ($x : Tm $S $n))
  let subs ← xs.mapM fun x => `(($x).subst $σ)
  let thm ← `(command|
    @[simp, tc_subst] theorem $es:ident {$n $m : Nat} ($σ : Subst $n $m $S) $bs:bracketedBinder* :
        ∀ $k, ($e $xs* $k : Tm $S ($n + 2)).subst (Subst.lift (Subst.lift $σ)) = $e $subs* $k := by
      intro $k:ident
      fin_cases $k:term <;>
        first | rfl | (simp [$e:ident, Tm.weaken_subst]; done) | (simp [$e:ident, Tm.weaken_subst]; rfl))
  return thm

macro_rules
  | `(method_lemmas $e:ident $xs:ident* in $S) => Tm.methodLemmas e xs S

syntax "recursor_lemmas " ident " : " ident "[" num "] " term:max ident
  (ppSpace ident)* (" with " ident (ppSpace ident)*)? " in " term : command

meta def Tm.recursorLemmas (p : Lean.Ident) (D P : Lean.Term) (e : Lean.Ident)
    (xs : Array Lean.Ident) (motive : Option (Lean.Ident × Array Lean.Ident)) (S : Lean.Term) :
    Lean.MacroM (Lean.TSyntax `command) := do
  let fresh (x : Lean.Name) : Lean.MacroM Lean.Ident :=
    return Lean.mkIdent (← Lean.MonadQuotation.addMacroScope x)
  let n ← fresh `n
  let m ← fresh `m
  let σ ← fresh `σ
  let r ← fresh `r
  let es := Lean.mkIdent (.mkSimple (e.getId.getString! ++ "_subst"))
  let ps := Lean.mkIdent (.mkSimple (p.getId.getString! ++ "_rec_subst"))
  let pr := Lean.mkIdent (.mkSimple (p.getId.getString! ++ "_rec_rename"))
  let pw := Lean.mkIdent (.mkSimple (p.getId.getString! ++ "_rec_weaken"))
  let ys := (motive.map (·.2)).getD #[]
  let params := xs ++ ys.filter fun y => !xs.any (·.getId == y.getId)
  let bs ← params.mapM fun x => `(Lean.Parser.Term.bracketedBinderF| ($x : Tm $S $n))
  let subs ← xs.mapM fun x => `(($x).subst $σ)
  let rens ← xs.mapM fun x => `(($x).rename $r)
  let ws ← xs.mapM fun x => `(⇡ $x)
  let (P₀, Ps, Pr, Pw) ← match motive with
    | some (f, ys) => do
      let P₀ ← `($f $ys*)
      let Ps ← `($f $(← ys.mapM fun y => `(($y).subst $σ))*)
      let Pr ← `($f $(← ys.mapM fun y => `(($y).rename $r))*)
      let Pw ← `($f $(← ys.mapM fun y => `(⇡ $y))*)
      pure (P₀, Ps, Pr, Pw)
    | none => pure (P, P, P, P)
  let thms := [
    ← `(command| @[simp, tc_subst] theorem $ps:ident {$n $m : Nat} ($σ : Subst $n $m $S) $bs:bracketedBinder* :
        (($D).recursor $P₀ ($e $xs*) : Tm $S $n).subst $σ = ($D).recursor $Ps ($e $subs*) :=
      (Decl.recursor_subst _ _ _ $σ).trans (congrArg₂ ($D).recursor
        (by first | rfl | (simp [Tm.weaken_subst]; done) | simp [Tm.weaken_subst, $P:term])
        (funext ($es $σ $xs*)))),
    ← `(command| @[simp, tc_subst] theorem $pr:ident {$n $m : Nat} ($r : Ren $n $m) $bs:bracketedBinder* :
        (($D).recursor $P₀ ($e $xs*) : Tm $S $n).rename $r = ($D).recursor $Pr ($e $rens*) := by
      simp [Tm.rename_eq_subst, $ps:ident]),
    ← `(command| @[simp, tc_subst] theorem $pw:ident {$n : Nat} $bs:bracketedBinder* :
        ⇡ (($D).recursor $P₀ ($e $xs*) : Tm $S $n) = ($D).recursor $Pw ($e $ws*) :=
      $pr Ren.succ $params*)]
  let methods ← Tm.methodLemmas e xs S
  return ⟨Lean.mkNullNode (#[methods] ++ thms.toArray.map (·.raw))⟩

macro_rules
  | `(recursor_lemmas $p:ident : $Δ:ident[$c:num] $P:term $e:ident $xs:ident* in $S) => do
    Tm.recursorLemmas p (← `($Δ[$c])) P e xs none S
  | `(recursor_lemmas $p:ident : $Δ:ident[$c:num] $P:term $e:ident $xs:ident* with $f:ident $ys:ident* in $S) => do
    Tm.recursorLemmas p (← `($Δ[$c])) P e xs (some (f, ys)) S
