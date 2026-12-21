module

public import PositiveTT.Syntax.Signature
public import Mathlib.Data.Nat.Basic
import PositiveTT.Syntax.SyntaxProperties

public theorem Tm.map_comap_subst (τ : Tm s m) (i : Fin m) (θ : Subst m m' s) (r t : Tm s m')
    (σ : Subst m' k s) :
    (τ.map i θ r t).subst σ = τ.map i (θ.comp σ) (r.subst σ) (t.subst σ) ∧
      (τ.comap i θ r t).subst σ = τ.comap i (θ.comp σ) (r.subst σ) (t.subst σ) := by
  induction τ generalizing m' k t with
  | app f a =>
    cases f with
    | var x => by_cases hx : x = i <;> simp [hx]
    | _ => exact ⟨rfl, rfl⟩
  | pi τ υ ihτ ihυ => simp [ihτ, ihυ, Subst.weaken_comp_lift, Subst.lift_comp]
  | sigma τ υ ihτ ihυ => simp [ihτ, ihυ]
  | _ => exact ⟨rfl, rfl⟩

public theorem Tm.map_comap_embed (h : s ≤ s') (τ : Tm s m) (i : Fin m) (θ : Subst m m' s)
    (r t : Tm s m') :
    (τ.map i θ r t).embed h = (τ.embed h).map i (θ.embed h) (r.embed h) (t.embed h) ∧
      (τ.comap i θ r t).embed h = (τ.embed h).comap i (θ.embed h) (r.embed h) (t.embed h) := by
  induction τ generalizing m' t with
  | app f a =>
    cases f with
    | var x => by_cases hx : x = i <;> simp [hx]
    | _ => exact ⟨rfl, rfl⟩
  | pi τ υ ihτ ihυ => simp [ihτ, ihυ]
  | sigma τ υ ihτ ihυ => simp [ihτ, ihυ]
  | _ => exact ⟨rfl, rfl⟩

@[simp]
theorem Tm.map_subst (τ : Tm s m) (i : Fin m) (θ : Subst m m' s) (r t : Tm s m')
    (σ : Subst m' k s) :
    (τ.map i θ r t).subst σ = τ.map i (θ.comp σ) (r.subst σ) (t.subst σ) :=
  (τ.map_comap_subst i θ r t σ).1

@[simp]
theorem Tm.comap_subst (τ : Tm s m) (i : Fin m) (θ : Subst m m' s) (r t : Tm s m')
    (σ : Subst m' k s) :
    (τ.comap i θ r t).subst σ = τ.comap i (θ.comp σ) (r.subst σ) (t.subst σ) :=
  (τ.map_comap_subst i θ r t σ).2

@[simp]
public theorem Sig.decl_code (Δ : Sig s) (c : Fin s) : Δ[c].code = c := rfl

public theorem Sig.decl_arity (Δ : Sig s) (c : Fin s) : Δ[c].arity = (Δ c).arity := rfl

@[simp]
public theorem Decl.indexTy_subst (D : Decl s) (σ : Subst n m s) :
    (D.indexTy : Tm s n).subst σ = D.indexTy :=
  Tm.ofClosed_subst _ σ

@[simp]
public theorem Decl.indexTy_weaken (D : Decl s) : ⇡ (D.indexTy : Tm s n) = D.indexTy := by
  rw [Tm.weaken, Tm.rename_eq_subst, Decl.indexTy_subst]

@[simp]
public theorem Decl.total_subst (D : Decl s) (P : Tm s (n + 2)) (σ : Subst n m s) :
    (D.total P).subst σ = D.total (P.subst σ.lift.lift) := by
  simp [Decl.total]

@[simp]
public theorem Decl.recursor_subst (D : Decl s) (P : Tm s (n + 2))
    (e : Fin D.arity → Tm s (n + 2)) (σ : Subst n m s) :
    (D.recursor P e).subst σ
      = D.recursor (P.subst σ.lift.lift) (fun k => (e k).subst σ.lift.lift) := by
  simp [Decl.recursor, Tm.weakenUnder2_subst]

@[simp]
public theorem Decl.down_subst (D : Decl s) (k : Fin D.arity) (j t : Tm s n)
    (σ : Subst n m s) :
    (D.down k j t).subst σ = D.down k (j.subst σ) (t.subst σ) := by
  simp [Decl.down]

@[simp]
public theorem Decl.up_subst (D : Decl s) (k : Fin D.arity) (P : Tm s (n + 2))
    (e : Fin D.arity → Tm s (n + 2)) (j t : Tm s n) (σ : Subst n m s) :
    (D.up k P e j t).subst σ
      = D.up k (P.subst σ.lift.lift) (fun k => (e k).subst σ.lift.lift) (j.subst σ)
          (t.subst σ) := by
  simp [Decl.up]

@[simp]
public theorem Decl.methodTy_subst (D : Decl s) (k : Fin D.arity) (P : Tm s (n + 2))
    (σ : Subst n m s) :
    (D.methodTy k P).subst σ.lift.lift = D.methodTy k (P.subst σ.lift.lift) := by
  simp [Decl.methodTy, Tm.weakenUnder2_subst]

@[simp]
public theorem Sig.prefix_cons_last (Δ : Sig s) (e : Entry s) :
    Sig.prefix (Δ ∷ e) (le_of_lt (Fin.last s).isLt) = Δ :=
  funext (Env.cons_castSucc Δ e)

public theorem Sig.prefix_cons_castSucc (Δ : Sig s) (e : Entry s) (c : Fin s) :
    Sig.prefix (Δ ∷ e) (le_of_lt c.castSucc.isLt) = Δ.prefix (le_of_lt c.isLt) :=
  funext fun i => Env.cons_castSucc Δ e (Fin.castLE _ i)

public theorem Sig.decl_body_zero (Δ : Sig s) (c : Fin s) (k : Fin Δ[c].arity) :
    (Δ[c].body k : Tm s 2) = ((Δ c).body k).embed (Nat.le_of_lt c.isLt) := by
  show Tm.rename _ _ = _
  rw [Tm.rename_eq_subst, Subst.ext_two (Subst.ren _) Subst.id rfl rfl, Tm.subst_id]

public theorem Sig.decl_body_subst2 (Δ : Sig s) (c : Fin s) (k : Fin Δ[c].arity) (X j : Tm s n) :
    Δ[c].body k [/ X , j ] = (Δ[c].body k).subst (Subst.pair X j) := by
  rw [Sig.decl_body_zero, Tm.subst2]
  show (Tm.rename _ _).subst _ = _
  rw [Tm.rename_subst, Subst.ext_two ((Subst.ren _).comp _) (Subst.pair X j) rfl rfl]

@[simp]
public theorem Sig.decl_body_subst (Δ : Sig s) (c : Fin s) (k : Fin Δ[c].arity) (σ : Subst n m s) :
    (Δ[c].body k : Tm s (n + 2)).subst σ.lift.lift = Δ[c].body k := by
  show (Tm.rename _ _).subst _ = Tm.rename _ _
  rw [Tm.rename_subst, Tm.rename_eq_subst,
    Subst.ext_two ((Subst.ren _).comp _) (Subst.ren Ren.elim0.lift.lift) rfl rfl]
