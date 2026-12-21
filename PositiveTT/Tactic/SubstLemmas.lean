module

public import PositiveTT.Typing.Substitution
public import Mathlib.Tactic.FinCases
public import PositiveTT.Syntax.SyntaxProperties
public import PositiveTT.Syntax.SignatureProperties

syntax "term_lemmas " ("public ")? ident " : " ident ident* " in " term : command

meta def Tm.termLemmas (pub : Bool) (p h : Lean.Ident) (xs : Array Lean.Ident) (S : Lean.Term) :
    Lean.MacroM (Lean.TSyntax `command) := do
  let fresh (x : Lean.Name) : Lean.MacroM Lean.Ident :=
    return Lean.mkIdent (← Lean.MonadQuotation.addMacroScope x)
  let n ← fresh `n
  let m ← fresh `m
  let σ ← fresh `σ
  let r ← fresh `r
  let ps := Lean.mkIdent (.mkSimple (p.getId.getString! ++ "_subst"))
  let pr := Lean.mkIdent (.mkSimple (p.getId.getString! ++ "_rename"))
  let pw := Lean.mkIdent (.mkSimple (p.getId.getString! ++ "_weaken"))
  let ws ← xs.mapM fun x => `(⇡ $x)
  let bs ← xs.mapM fun x => `(Lean.Parser.Term.bracketedBinderF| ($x : Tm $S $n))
  let subs ← xs.mapM fun x => `(($x).subst $σ)
  let rens ← xs.mapM fun x => `(($x).rename $r)
  let thms : Array (Lean.TSyntax `command) := #[
    ← `(@[simp] theorem $ps:ident {$n $m : Nat} ($σ : Subst $n $m $S) $bs:bracketedBinder* :
          (($h $xs*) : Tm $S $n).subst $σ = $h $subs* := by
        first | rfl | (simp [$h:ident]; done) | simp [$h:ident, Tm.weaken_subst]),
    ← `(@[simp] theorem $pr:ident {$n $m : Nat} ($r : Ren $n $m) $bs:bracketedBinder* :
          (($h $xs*) : Tm $S $n).rename $r = $h $rens* := by
        simp only [Tm.rename_eq_subst, $ps:ident]),
    ← `(@[simp] theorem $pw:ident {$n : Nat} $bs:bracketedBinder* :
          ⇡ (($h $xs*) : Tm $S $n) = $h $ws* :=
        $pr Ren.succ $xs*)]
  let cmds ← if pub then pure (#[← `(public section)] ++ thms ++ #[← `(end)]) else pure thms
  return ⟨Lean.mkNullNode (cmds.map (·.raw))⟩

macro_rules
  | `(term_lemmas public $p:ident : $h:ident $xs:ident* in $S) => Tm.termLemmas true p h xs S
  | `(term_lemmas $p:ident : $h:ident $xs:ident* in $S) => Tm.termLemmas false p h xs S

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
    @[simp] theorem $ps:ident {$n $m : Nat} ($σ : Subst $n $m $S) $bs:bracketedBinder* :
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
    @[simp] theorem $es:ident {$n $m : Nat} ($σ : Subst $n $m $S) $bs:bracketedBinder* :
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
    ← `(command| @[simp] theorem $ps:ident {$n $m : Nat} ($σ : Subst $n $m $S) $bs:bracketedBinder* :
        (($D).recursor $P₀ ($e $xs*) : Tm $S $n).subst $σ = ($D).recursor $Ps ($e $subs*) :=
      (Decl.recursor_subst _ _ _ $σ).trans (congrArg₂ ($D).recursor
        (by first | rfl | (simp [Tm.weaken_subst]; done) | simp [Tm.weaken_subst, $P:term])
        (funext ($es $σ $xs*)))),
    ← `(command| @[simp] theorem $pr:ident {$n $m : Nat} ($r : Ren $n $m) $bs:bracketedBinder* :
        (($D).recursor $P₀ ($e $xs*) : Tm $S $n).rename $r = ($D).recursor $Pr ($e $rens*) := by
      simp only [Tm.rename_eq_subst, $ps:ident]),
    ← `(command| @[simp] theorem $pw:ident {$n : Nat} $bs:bracketedBinder* :
        ⇡ (($D).recursor $P₀ ($e $xs*) : Tm $S $n) = ($D).recursor $Pw ($e $ws*) :=
      $pr Ren.succ $params*)]
  let methods ← Tm.methodLemmas e xs S
  return ⟨Lean.mkNullNode (#[methods] ++ thms.toArray.map (·.raw))⟩

macro_rules
  | `(recursor_lemmas $p:ident : $Δ:ident[$c:num] $P:term $e:ident $xs:ident* in $S) => do
    Tm.recursorLemmas p (← `($Δ[$c])) P e xs none S
  | `(recursor_lemmas $p:ident : $Δ:ident[$c:num] $P:term $e:ident $xs:ident* with $f:ident $ys:ident* in $S) => do
    Tm.recursorLemmas p (← `($Δ[$c])) P e xs (some (f, ys)) S
