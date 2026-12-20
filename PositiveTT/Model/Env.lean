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
public def Env.Agree (i : Fin n) (ρ₁ ρ₂ : ValEnv n) : Prop := ∀ j, j ≠ i → ρ₁.get j = ρ₂.get j

public theorem Env.Agree.symm (h : Env.Agree i ρ₁ ρ₂) :
    Env.Agree i ρ₂ ρ₁ := fun j hj => (h j hj).symm

public theorem Env.Agree.cons (h : Env.Agree i ρ₁ ρ₂) (d : D∞) :
    Env.Agree i.succ (ρ₁ ∷ d) (ρ₂ ∷ d) := by
  intro j hj
  induction j using Fin.cases with
  | zero => simp
  | succ j => simpa using h j (fun e => hj (e ▸ rfl))

public structure Env.Differ (i : Fin m) (ρ σ : ValEnv m) (x y : D∞) : Prop where
  left : ρ.get i = x
  right : σ.get i = y
  agree : Env.Agree i ρ σ

@[simp]
public theorem Env.agree_family (F G i : D∞) : Env.Agree 1 (∅ ∷ F ∷ i : ValEnv 2) (∅ ∷ G ∷ i) := by
  intro j hj
  match j with
  | 0 => rfl
  | 1 => exact absurd rfl hj

public theorem Env.Differ.cons (h : Env.Differ i ρ σ x y) (d : D∞) :
    Env.Differ i.succ (ρ ∷ d) (σ ∷ d) x y :=
  ⟨by simpa using h.left, by simpa using h.right, h.agree.cons d⟩

public theorem Env.Differ.trans (h : Env.Differ i ρ σ x y) (h' : Env.Differ i ρ τ x z) :
    Env.Differ i σ τ y z :=
  ⟨h.right, h'.right, fun j hj => (h.agree j hj).symm.trans (h'.agree j hj)⟩

public theorem Env.Differ.symm (h : Env.Differ i ρ σ x y) : Env.Differ i σ ρ y x :=
  ⟨h.right, h.left, h.agree.symm⟩

public theorem Env.cons_le (hρ : (ρ₁ : ValEnv n) ≤ ρ₂) (hv : (v₁ : D∞) ≤ v₂) : ρ₁ ∷ v₁ ≤ ρ₂ ∷ v₂ :=
  fun i => by
  induction i using Fin.lastCases with
  | last => simpa [Env.cons] using hv
  | cast i => simpa [Env.cons] using hρ i
