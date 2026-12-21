module

public import PositiveTT.Domains.Dinf
public import PositiveTT.Syntax.Syntax
import PositiveTT.Syntax.SyntaxProperties

public abbrev ValEnv (n : Nat) := Env (fun _ => D∞) n

@[fun_prop]
public theorem Env.cons_scottContinuous [Preorder E] {g : E → ValEnv n}
    (hg : ScottContinuous g) (hv : ScottContinuous v) (i : Fin (n + 1)) :
    ScottContinuous fun e => (g e ∷ v e) i := by
  induction i using Fin.lastCases <;> simp [Env.cons] <;> fun_prop

@[simp, expose]
public def Env.rename (r : Ren m n) (ρ : ValEnv n) : ValEnv m := fun i => ρ.get (r i.rev)

@[simp]
public theorem Env.rename_lift_cons (r : Ren m n) (ρ : ValEnv n) (v : D∞) :
    (ρ ∷ v).rename r.lift = ρ.rename r ∷ v := by
  ext i
  induction i using Fin.cases <;> simp [Ren.lift]

public theorem Env.rename_succ_cons (ρ : ValEnv n) (v : D∞) : (ρ ∷ v).rename Ren.succ = ρ :=
  Env.ext fun i => by simp

@[expose]
public def Env.prepend (v : D∞) (ρ : ValEnv n) : ValEnv (n + 1) := Fin.cases v ρ

@[simp]
public theorem Env.prepend_empty (v : D∞) : Env.prepend v ∅ = ∅ ∷ v := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl

@[simp]
public theorem Env.prepend_cons (v : D∞) (ρ : ValEnv n) (d : D∞) :
    Env.prepend v (ρ ∷ d) = Env.prepend v ρ ∷ d := by
  funext i
  induction i using Fin.lastCases with
  | last => rw [Env.cons_last, ← Fin.succ_last, Env.prepend, Fin.cases_succ, Env.cons_last]
  | cast j =>
    rw [Env.cons_castSucc]
    induction j using Fin.cases <;> simp [Env.prepend, Fin.castSucc_zero, Fin.castSucc_succ]

@[simp]
public theorem Env.get_prepend_last (v : D∞) (ρ : ValEnv n) :
    (Env.prepend v ρ).get (Fin.last n) = v := by
  simp [Env.get, Env.prepend]

@[simp]
public theorem Env.rename_castSucc_prepend (v : D∞) (ρ : ValEnv n) :
    (Env.prepend v ρ).rename Ren.castSucc = ρ :=
  Env.ext fun i => by simp [Env.get, Env.prepend, Fin.rev_castSucc]
