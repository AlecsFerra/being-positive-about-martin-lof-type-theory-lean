module

public import PositiveTT.Syntax.Syntax
import Mathlib.Basic.Logic.Basic

@[ext]
public theorem Env.ext {ρ ρ' : Env α n} (h : ∀ i, ρ.get i = ρ'.get i) : ρ = ρ' := by
  funext i
  rw [← Fin.rev_rev i]
  simp [h]

@[simp]
public theorem Env.cons_last (ρ : Env α n) (v : α n) : (ρ ∷ v) (Fin.last n) = v :=
  Fin.lastCases_last

@[simp]
public theorem Env.cons_castSucc (ρ : Env α n) (v : α n) (i : Fin n) : (ρ ∷ v) i.castSucc = ρ i :=
  Fin.lastCases_castSucc i

public theorem Env.cons_inj (h : (ρ ∷ v) = (ρ' ∷ v')) : ρ = ρ' ∧ v = v' := by
  constructor
  · funext i
    simpa using congrFun h i.castSucc
  · simpa using congrFun h (Fin.last _)

@[simp]
public theorem Env.get_cons_zero (ρ : Env α n) (v : α n) : (ρ ∷ v).get 0 = v :=
  Fin.lastCases_last

theorem Env.get_cons_succ_heq (ρ : Env α n) (v : α n) (i : Fin n) :
    HEq ((ρ ∷ v).get i.succ) (ρ.get i) :=
  (congr_arg_heq (ρ ∷ v) (Fin.rev_succ i)).trans (heq_of_eq (Fin.lastCases_castSucc ..))

@[simp]
public theorem Env.get_cons_succ (ρ : Env (fun _ => β) n) (v : β) (i : Fin n) :
    (ρ ∷ v).get i.succ = ρ.get i :=
  eq_of_heq (ρ.get_cons_succ_heq v i)

@[simp]
public theorem Env.get_cons_one (ρ : Env (fun _ => β) n) (v w : β) : (ρ ∷ v ∷ w).get 1 = v :=
  (Env.get_cons_succ (ρ ∷ v) w 0).trans (Env.get_cons_zero ρ v)

@[simp]
public theorem Ren.succ_apply (i : Fin n) : Ren.succ i = i.succ := rfl

@[simp]
public theorem Ren.comp_apply (r₁ : Ren n m) (r₂ : Ren m k) (i : Fin n) : r₁.comp r₂ i = r₂
    (r₁ i) := rfl

@[simp]
public theorem Subst.id_apply (i : Fin n) : (Subst.id i : Tm s n) = # i := rfl

@[simp]
public theorem Ren.lift_zero (r : Ren n m) : r.lift 0 = 0 := rfl

@[simp]
public theorem Ren.lift_succ (r : Ren n m) (i : Fin n) : r.lift i.succ = (r i).succ := rfl

@[simp]
theorem Ren.succ_comp_lift (r : Ren n m) : Ren.succ.comp r.lift = r.comp Ren.succ := rfl

@[simp]
public theorem Subst.ren_apply (r : Ren n m) (i : Fin n) : (Subst.ren r i : Tm s m) = # (r i) := rfl

@[simp]
public theorem Subst.extend_zero (σ : Subst n m s) (u : Tm s m) : σ.extend u 0 = u := rfl

@[simp]
public theorem Subst.extend_succ (σ : Subst n m s) (u : Tm s m) (i : Fin n) :
    σ.extend u i.succ = σ i := rfl

@[simp]
public theorem Subst.extend_one (σ : Subst (n + 1) m s) (u : Tm s m) :
    σ.extend u (1 : Fin (n + 2)) = σ 0 := rfl

@[simp]
public theorem Subst.weaken_apply (σ : Subst n m s) (i : Fin n) : σ.weaken i = ⇡ (σ i) := rfl

@[simp]
public theorem Subst.lift_zero (σ : Subst n m s) : σ.lift 0 = # 0 := rfl

@[simp]
public theorem Subst.lift_succ (σ : Subst n m s) (i : Fin n) : σ.lift i.succ = ⇡ (σ i) := rfl

@[simp]
public theorem Subst.lift_one (σ : Subst (n + 1) m s) : σ.lift 1 = ⇡ (σ 0) := Subst.extend_one _ _

@[simp]
public theorem Subst.lift_two (σ : Subst (n + 2) m s) : σ.lift 2 = ⇡ (σ 1) := rfl

@[simp]
public theorem Subst.lift_three (σ : Subst (n + 3) m s) : σ.lift 3 = ⇡ (σ 2) := rfl

@[simp]
public theorem Subst.lift_four (σ : Subst (n + 4) m s) : σ.lift 4 = ⇡ (σ 3) := rfl

@[simp]
theorem Subst.comp_apply (σ : Subst n m s) (θ : Subst m k s) (i : Fin n) :
    σ.comp θ i = (σ i).subst θ := rfl

public theorem Ren.lift_comp (r₁ : Ren n m) (r₂ : Ren m k) : r₁.lift.comp r₂.lift =
    (r₁.comp r₂).lift :=
  funext fun i => by induction i using Fin.cases <;> rfl

@[simp]
public theorem Tm.rename_rename (t : Tm s n) (r₁ : Ren n m) (r₂ : Ren m k) :
    (t.rename r₁).rename r₂ = t.rename (r₁.comp r₂) := by
  induction t generalizing m k <;> simp_all [Ren.lift_comp]

@[simp]
public theorem Tm.weaken_var (i : Fin n) : ⇡ (# i : Tm s n) = # i.succ := rfl

@[simp]
public theorem Tm.weaken_rename (t : Tm s n) (r : Ren n m) : (⇡ t).rename r.lift = ⇡
    (t.rename r) := by
  simp [Tm.weaken]

public theorem Subst.ren_lift (r : Ren n m) :
    (Subst.ren r.lift : Subst (n + 1) (m + 1) s) = (Subst.ren r).lift := by
  funext i
  induction i using Fin.cases <;> rfl

public theorem Tm.rename_eq_subst (t : Tm s n) (r : Ren n m) : t.rename r = t.subst
    (Subst.ren r) := by
  induction t generalizing m <;> simp_all [Subst.ren_lift]

theorem Ren.eq_elim0 (r : Ren 0 n) : r = Ren.elim0 := funext fun i => i.elim0

public theorem Subst.eq_nil (σ : Subst 0 n s) : σ = Subst.nil := funext fun i => i.elim0

@[simp]
theorem Tm.subst_closed (t : Tm s 0) (σ : Subst 0 n s) : t.subst σ = t.rename Ren.elim0 := by
  rw [Tm.rename_eq_subst, Subst.eq_nil σ, Subst.eq_nil (Subst.ren _)]

public theorem Subst.ren_comp_lift (r : Ren n m) (σ : Subst m k s) :
    (Subst.ren r.lift).comp σ.lift = ((Subst.ren r).comp σ).lift := by
  funext i
  induction i using Fin.cases <;> rfl

public theorem Subst.lift_comp_ren (σ : Subst n m s) (r : Ren m k) :
    σ.lift.comp (Subst.ren r.lift) = (σ.comp (Subst.ren r)).lift := by
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    show (⇡ (σ i)).subst (Subst.ren r.lift) = ⇡ ((σ i).subst (Subst.ren r))
    rw [← Tm.rename_eq_subst, ← Tm.rename_eq_subst, Tm.weaken_rename]

@[simp]
public theorem Tm.rename_subst (t : Tm s n) (r : Ren n m) (σ : Subst m k s) :
    (t.rename r).subst σ = t.subst ((Subst.ren r).comp σ) := by
  induction t generalizing m k <;> simp_all [Subst.ren_comp_lift]

@[simp]
public theorem Tm.subst_rename (t : Tm s n) (σ : Subst n m s) (r : Ren m k) :
    (t.subst σ).rename r = t.subst (σ.comp (Subst.ren r)) := by
  rw [Tm.rename_eq_subst]
  induction t generalizing m k <;> simp_all [Subst.lift_comp_ren, ← Subst.ren_lift]

@[simp]
public theorem Subst.comp_ren_succ (θ : Subst m n s) : θ.comp (Subst.ren Ren.succ) = θ.weaken := by
  funext i
  simp [Tm.weaken, Tm.rename_eq_subst]

@[simp]
public theorem Tm.weaken_subst (t : Tm s n) (σ : Subst n m s) : (⇡ t).subst σ.lift = ⇡
    (t.subst σ) := by
  rw [Tm.weaken, Tm.rename_subst, Tm.weaken, Tm.subst_rename, Subst.comp_ren_succ]
  rfl

public theorem Subst.lift_comp (σ : Subst n m s) (θ : Subst m k s) :
    σ.lift.comp θ.lift = (σ.comp θ).lift := by
  funext i
  induction i using Fin.cases <;> simp

@[simp]
public theorem Tm.subst_subst (t : Tm s n) (σ : Subst n m s) (θ : Subst m k s) :
    (t.subst σ).subst θ = t.subst (σ.comp θ) := by
  induction t generalizing m k <;> simp_all [Subst.lift_comp]

@[simp]
public theorem Subst.id_lift : Subst.lift (Subst.id : Subst n n s) = Subst.id := by
  funext i
  induction i using Fin.cases <;> rfl

@[simp]
public theorem Tm.subst_id (t : Tm s n) : t.subst Subst.id = t := by
  induction t <;> simp_all

@[simp]
public theorem Subst.id_comp (σ : Subst n m s) : Subst.id.comp σ = σ := rfl

@[simp]
public theorem Subst.comp_id (σ : Subst n m s) : σ.comp Subst.id = σ :=
  funext fun i => Tm.subst_id (σ i)

@[simp]
public theorem Subst.extend_comp (σ : Subst n m s) (u : Tm s m) (θ : Subst m k s) :
    (σ.extend u).comp θ = (σ.comp θ).extend (u.subst θ) := by
  funext i
  induction i using Fin.cases <;> rfl

@[simp]
theorem Subst.weaken_comp_extend (σ : Subst n m s) (θ : Subst m k s) (u : Tm s k) :
    σ.weaken.comp (θ.extend u) = σ.comp θ := by
  funext i
  rw [Subst.comp_apply, Subst.weaken_apply, Tm.weaken, Tm.rename_subst]
  rfl

public theorem Subst.weaken_comp_lift (σ : Subst n m s) (θ : Subst m k s) :
    σ.weaken.comp θ.lift = (σ.comp θ).weaken := by
  funext i
  simp

public theorem Subst.ext_two (σ σ' : Subst 2 m s) (h₀ : σ 0 = σ' 0) (h₁ : σ 1 = σ' 1) : σ = σ' :=
  funext fun i => match i with | 0 => h₀ | 1 => h₁

@[simp]
public theorem Subst.pair_zero (X j : Tm s n) : Subst.pair X j 0 = j := rfl

@[simp]
public theorem Subst.pair_one (X j : Tm s n) : Subst.pair X j 1 = X := rfl

@[simp]
public theorem Subst.pair_weaken (X j : Tm s n) : (Subst.pair X j).weaken = Subst.pair (⇡ X) (⇡ j) :=
  Subst.ext_two _ _ rfl rfl

@[simp]
public theorem Subst.pair_comp (X j : Tm s n) (θ : Subst n m s) :
    (Subst.pair X j).comp θ = Subst.pair (X.subst θ) (j.subst θ) := by
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl

@[simp]
public theorem Tm.weaken_subst_extend (t : Tm s n) (σ : Subst n m s) (u : Tm s m) :
    (⇡ t).subst (σ.extend u) = t.subst σ := by
  rw [Tm.weaken, Tm.rename_subst]
  rfl

@[simp]
public theorem Tm.weaken_subst_single (t u : Tm s n) : (⇡ t).subst (Subst.single u) = t := by
  rw [Subst.single, Tm.weaken_subst_extend, Tm.subst_id]

@[simp]
public theorem Tm.weaken_subst1 (t v : Tm s n) : ⇡ t [/ v] = t :=
  Tm.weaken_subst_single t v

@[simp]
public theorem Tm.subst1_subst (t : Tm s (n + 1)) (u : Tm s n) (θ : Subst n m s) :
    (t [/ u]).subst θ = t.subst θ.lift [/ u.subst θ] := by
  simp [Tm.subst1, Subst.single, Subst.lift]

@[simp]
public theorem Subst.single_zero (u : Tm s n) : Subst.single u 0 = u := rfl

@[simp]
public theorem Subst.single_succ (u : Tm s n) (i : Fin n) : Subst.single u i.succ = # i := rfl

@[simp]
public theorem Tm.subst2_subst (t : Tm s (n + 2)) (j u : Tm s n) (σ : Subst n m s) :
    (t [/ j , u ]).subst σ = (t.subst σ.lift.lift) [/ j.subst σ , u.subst σ ] := by
  simp [Tm.subst2, Subst.lift]

public theorem Tm.ofClosed_subst (t : Tm s 0) (σ : Subst n m s) :
    (t.ofClosed : Tm s n).subst σ = t.ofClosed := by
  rw [Tm.ofClosed, Tm.ofClosed, Tm.rename_subst, Tm.subst_closed]

public theorem Tm.weakenUnder2_subst (t : Tm s (n + 2)) (σ : Subst n m s) :
    t.weakenUnder2.subst σ.lift.lift.lift.lift = (t.subst σ.lift.lift).weakenUnder2 := by
  rw [Tm.weakenUnder2, Tm.weakenUnder2, Tm.rename_subst, Tm.subst_rename]
  refine congrArg (fun θ => t.subst θ) (funext fun i => ?_)
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      simp [Tm.weaken, Tm.rename_eq_subst]
      rfl

@[simp]
public theorem Subst.lift_lift_two (σ : Subst (n + 1) m s) : σ.lift.lift 2 = ⇡ ⇡ (σ 0) := rfl

@[simp]
public theorem Tm.embed_rename (h : s ≤ s') (t : Tm s n) (r : Ren n m) :
    (t.rename r).embed h = (t.embed h).rename r := by
  induction t generalizing m <;> simp_all

@[simp]
public theorem Tm.embed_weaken (h : s ≤ s') (t : Tm s n) : (⇡ t).embed h = ⇡ (t.embed h) := by
  simp [Tm.weaken]

@[simp]
public theorem Subst.embed_extend (h : s ≤ s') (σ : Subst n m s) (u : Tm s m) :
    (σ.extend u).embed h = (σ.embed h).extend (u.embed h) := by
  funext i
  induction i using Fin.cases <;> rfl

@[simp]
public theorem Subst.embed_weaken (h : s ≤ s') (σ : Subst n m s) :
    σ.weaken.embed h = (σ.embed h).weaken := by
  funext i
  simp [Subst.weaken]

@[simp]
public theorem Subst.embed_lift (h : s ≤ s') (σ : Subst n m s) :
    σ.lift.embed h = (σ.embed h).lift := by
  simp [Subst.lift]

@[simp]
public theorem Tm.embed_subst (h : s ≤ s') (t : Tm s n) (σ : Subst n m s) :
    (t.subst σ).embed h = (t.embed h).subst (σ.embed h) := by
  induction t generalizing m <;> simp_all


@[simp]
public theorem Tm.embed_rfl (t : Tm s n) : t.embed le_rfl = t := by
  induction t <;> simp_all

public theorem Subst.lift_comp_single (σ : Subst n m s) (a : Tm s m) :
    σ.lift.comp (Subst.single a) = σ.extend a := by
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ i => simp [Subst.comp, Subst.single]

public theorem Tm.subst_lift_subst1 (t : Tm s (n + 1)) (σ : Subst n m s) (a : Tm s m) :
    t.subst σ.lift [/ a ] = t.subst (σ.extend a) := by
  rw [Tm.subst1, Tm.subst_subst, Subst.lift_comp_single]

public theorem Tm.subst_lift_subst2 (t : Tm s (n + 2)) (σ : Subst n m s) (x y : Tm s m) :
    t.subst σ.lift.lift [/ x , y ] = t.subst ((σ.extend x).extend y) := by
  rw [Tm.subst2, Tm.subst_subst]
  congr 1
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    induction i using Fin.cases with
    | zero => simp [Subst.comp, Subst.double]
    | succ i => simp [Subst.comp, Subst.double]

public theorem Tm.weakenUnder2_subst_double (t : Tm s (n + 2)) (x y : Tm s n) :
    t.weakenUnder2.subst ((Subst.id.extend x).extend y).lift.lift = t := by
  rw [Tm.weakenUnder2, Tm.rename_subst]
  refine (congrArg (fun σ => t.subst σ) (funext fun i => ?_)).trans (Tm.subst_id t)
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl

public theorem Tm.recursor_body (c : Fin s) (e : Fin a → Tm s (n + 2)) (x y : Tm s n) :
    (Tm.elim c a (fun k => (e k).weakenUnder2) # 1 # 0).subst (Subst.single x).lift [/ y ]
      = Tm.elim c a e x y := by
  rw [Tm.subst1, Tm.subst_subst, Subst.lift_comp_single, Subst.single, Tm.subst]
  simp [Tm.weakenUnder2_subst_double]

public theorem Ren.castSucc_ne_last (x : Fin n) : Ren.castSucc x ≠ Fin.last n :=
  Fin.ne_of_lt (Fin.castSucc_lt_last x)

@[simp]
public theorem Ren.lift_castSucc : (Ren.castSucc : Ren n (n + 1)).lift = Ren.castSucc :=
  funext fun i => by induction i using Fin.cases <;> rfl
