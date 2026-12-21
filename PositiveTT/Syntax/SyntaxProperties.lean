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
public theorem Ren.id_apply (i : Fin n) : Ren.id i = i := rfl

@[simp]
public theorem Ren.succ_apply (i : Fin n) : Ren.succ i = i.succ := rfl

@[simp]
public theorem Ren.castSucc_apply (i : Fin n) : Ren.castSucc i = i.castSucc := rfl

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
public theorem Subst.comp_apply (σ : Subst n m s) (θ : Subst m k s) (i : Fin n) :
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

theorem Subst.eq_nil (σ : Subst 0 n s) : σ = Subst.nil := funext fun i => i.elim0

@[simp]
theorem Tm.subst_closed (t : Tm s 0) (σ : Subst 0 n s) : t.subst σ = t.rename Ren.elim0 := by
  rw [Tm.rename_eq_subst, Subst.eq_nil σ, Subst.eq_nil (Subst.ren _)]

public theorem Subst.ren_comp_lift (r : Ren n m) (σ : Subst m k s) :
    (Subst.ren r.lift).comp σ.lift = ((Subst.ren r).comp σ).lift := by
  funext i
  induction i using Fin.cases <;> rfl

theorem Subst.lift_comp_ren (σ : Subst n m s) (r : Ren m k) :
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

@[simp]
public theorem Subst.nil_comp (σ : Subst n m s) : Subst.nil.comp σ = Subst.nil :=
  funext fun i => i.elim0

@[simp]
public theorem Subst.embed_id (h : s ≤ s') : (Subst.id : Subst n n s).embed h = Subst.id := rfl

@[simp]
public theorem Subst.embed_nil (h : s ≤ s') : (Subst.nil : Subst 0 n s).embed h = Subst.nil :=
  funext fun i => i.elim0

@[simp]
public theorem Subst.embed_pair (h : s ≤ s') (X j : Tm s n) :
    (Subst.pair X j).embed h = Subst.pair (X.embed h) (j.embed h) :=
  Subst.ext_two _ _ rfl rfl

@[simp]
public theorem Tm.ofClosed_rename (t : Tm s 0) (r : Ren n m) :
    (t.ofClosed : Tm s n).rename r = t.ofClosed := by
  rw [Tm.ofClosed, Tm.ofClosed, Tm.rename_rename, Ren.eq_elim0 (Ren.elim0.comp r)]

@[simp]
public theorem Tm.ofClosed_weaken (t : Tm s 0) :
    ⇡ (t.ofClosed : Tm s n) = t.ofClosed :=
  Tm.ofClosed_rename t Ren.succ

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
public theorem Subst.embed_single (h : s ≤ s') (u : Tm s n) :
    (Subst.single u).embed h = Subst.single (u.embed h) := by
  simp [Subst.single]

@[simp]
public theorem Subst.embed_double (h : s ≤ s') (j u : Tm s n) :
    (Subst.double j u).embed h = Subst.double (j.embed h) (u.embed h) := by
  simp [Subst.double]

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

@[simp]
public theorem Tm.embed_embed (h₁ : s₁ ≤ s₂) (h₂ : s₂ ≤ s₃) (t : Tm s₁ n) :
    (t.embed h₁).embed h₂ = t.embed (Nat.le_trans h₁ h₂) := by
  induction t <;> simp_all

@[simp]
public theorem Tm.embed_ofClosed (h : s ≤ s') (t : Tm s 0) :
    (t.ofClosed : Tm s n).embed h = (t.embed h).ofClosed := by
  simp [Tm.ofClosed]

@[simp]
public theorem Tm.embed_weakenUnder2 (h : s ≤ s') (t : Tm s (n + 2)) :
    t.weakenUnder2.embed h = (t.embed h).weakenUnder2 := by
  simp [Tm.weakenUnder2]

@[simp]
public theorem Tm.embed_subst1 (h : s ≤ s') (t : Tm s (n + 1)) (u : Tm s n) :
    (t [/ u ]).embed h = (t.embed h) [/ u.embed h ] := by
  simp [Tm.subst1]

@[simp]
public theorem Tm.embed_subst2 (h : s ≤ s') (t : Tm s (n + 2)) (j u : Tm s n) :
    (t [/ j , u ]).embed h = (t.embed h) [/ j.embed h , u.embed h ] := by
  simp [Tm.subst2]

@[simp]
public theorem Tm.rename_succ_lift_subst1 (t : Tm s (n + 1)) (u : Tm s (n + 1)) :
    (t.rename Ren.succ.lift) [/ u ] = t [// u ] := by
  rw [Tm.subst1, Tm.rename_subst]
  congr 1
  funext i
  induction i using Fin.cases <;> rfl

@[simp]
public theorem Tm.rename_succ_lift_subst1_zero (t : Tm s (n + 1)) :
    (t.rename Ren.succ.lift) [/ # 0 ] = t := by
  rw [Tm.rename_succ_lift_subst1]
  refine (congrArg (fun σ => t.subst σ) (funext fun i => ?_)).trans (Tm.subst_id t)
  induction i using Fin.cases <;> rfl

@[simp]
public theorem Tm.weaken_head (t : Tm s n) (u : Tm s (n + 1)) :
    (⇡ t) [// u ] = ⇡ t := by
  rw [Tm.weaken, Tm.rename_subst, Tm.rename_eq_subst]
  rfl

@[simp]
public theorem Subst.weaken_comp_head (σ : Subst m n s) (u : Tm s (n + 1)) :
    σ.weaken.comp (Subst.head u) = σ.weaken :=
  funext fun i => Tm.weaken_head (σ i) u

@[simp]
public theorem Subst.weaken_comp_single (σ : Subst m n s) (u : Tm s n) :
    σ.weaken.comp (Subst.single u) = σ :=
  funext fun i => Tm.weaken_subst_single (σ i) u

@[simp]
public theorem Tm.weaken_weaken_subst_double (t a b : Tm s n) :
    (⇡ ⇡ t) [/ a , b ] = t := by
  simp [Tm.subst2, Subst.double]

@[simp]
public theorem Subst.lift_weaken_comp_double (σ : Subst m n s) (a b : Tm s n) :
    σ.lift.weaken.comp (Subst.double a b) = σ.extend a := by
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ j => simp [Subst.comp, Subst.double]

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
    t.weakenUnder2.subst (Subst.double x y).lift.lift = t := by
  rw [Tm.weakenUnder2, Tm.rename_subst]
  refine (congrArg (fun σ => t.subst σ) (funext fun i => ?_)).trans (Tm.subst_id t)
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl

public theorem Tm.weakenUnder2_vars (P : Tm s (n + 2)) : P.weakenUnder2 [/ # 1 , # 0 ] = P := by
  rw [Tm.subst2, Tm.weakenUnder2, Tm.rename_subst]
  refine (congrArg (fun σ => P.subst σ) (funext fun i => ?_)).trans (Tm.subst_id P)
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl

public theorem Tm.recursor_body (c : Fin s) (e : Fin a → Tm s (n + 2)) (x y : Tm s n) :
    (Tm.elim c a (fun k => (e k).weakenUnder2) # 1 # 0).subst (Subst.single x).lift [/ y ]
      = Tm.elim c a e x y := by
  rw [Tm.subst1, Tm.subst_subst, Subst.lift_comp_single,
    show (Subst.single x).extend y = Subst.double x y from rfl, Tm.subst]
  simp only [Tm.weakenUnder2_subst_double]
  rfl

@[simp]
public theorem Ren.lift_id : (Ren.id : Ren n n).lift = Ren.id :=
  funext fun i => by induction i using Fin.cases <;> rfl

@[simp]
public theorem Tm.rename_id (t : Tm s n) : t.rename Ren.id = t := by
  induction t <;> simp_all

@[simp]
public theorem Ren.lift_castSucc : (Ren.castSucc : Ren n (n + 1)).lift = Ren.castSucc :=
  funext fun i => by
    induction i using Fin.cases with
    | zero => exact Fin.castSucc_zero.symm
    | succ j => exact (Fin.castSucc_succ j).symm

@[simp]
public theorem Ren.liftLast_last (r : Ren m n) : r.liftLast (Fin.last m) = Fin.last n :=
  Fin.lastCases_last

@[simp]
public theorem Ren.liftLast_castSucc (r : Ren m n) (i : Fin m) :
    r.liftLast i.castSucc = (r i).castSucc :=
  Fin.lastCases_castSucc i

@[simp]
public theorem Ren.liftLast_lift (r : Ren m n) : r.liftLast.lift = r.lift.liftLast := by
  funext i
  induction i using Fin.lastCases with
  | last => rw [Ren.liftLast_last, ← Fin.succ_last, Ren.lift_succ, Ren.liftLast_last, Fin.succ_last]
  | cast j =>
    rw [Ren.liftLast_castSucc]
    induction j using Fin.cases <;> simp [Fin.castSucc_zero, Fin.castSucc_succ]

@[simp]
public theorem Ren.castSucc_comp_liftLast (r : Ren m n) :
    Ren.castSucc.comp r.liftLast = r.comp Ren.castSucc :=
  funext fun i => by simp

@[simp]
public theorem Ren.castSucc_comp_succ :
    (Ren.castSucc : Ren m (m + 1)).comp Ren.succ = Ren.succ.comp Ren.castSucc :=
  funext fun i => by simp

@[simp]
public theorem Ren.liftLast_succ : (Ren.succ : Ren m (m + 1)).liftLast = Ren.succ := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [Fin.succ_last]
  | cast j => simp

public theorem Ren.lift_injective {r : Ren m n} (hr : Function.Injective r) :
    Function.Injective r.lift := by
  intro i j h
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => rfl
    | succ j => exact absurd h (Fin.succ_ne_zero _).symm
  | succ i =>
    induction j using Fin.cases with
    | zero => exact absurd h (Fin.succ_ne_zero _)
    | succ j => exact congrArg Fin.succ (hr (Fin.succ_inj.mp h))

@[simp]
public theorem Subst.snoc_last (σ : Subst m n s) (F : Tm s n) : σ.snoc F (Fin.last m) = F :=
  Fin.lastCases_last

@[simp]
public theorem Subst.snoc_castSucc (σ : Subst m n s) (F : Tm s n) (i : Fin m) :
    σ.snoc F i.castSucc = σ i :=
  Fin.lastCases_castSucc i

@[simp]
public theorem Subst.snoc_weaken (σ : Subst m n s) (F : Tm s n) :
    (σ.snoc F).weaken = σ.weaken.snoc (⇡ F) := by
  funext i
  induction i using Fin.lastCases <;> simp

@[simp]
public theorem Subst.snoc_lift (σ : Subst m n s) (F : Tm s n) :
    (σ.snoc F).lift = σ.lift.snoc (⇡ F) := by
  funext i
  induction i using Fin.lastCases with
  | last => rw [Subst.snoc_last, ← Fin.succ_last, Subst.lift_succ, Subst.snoc_last]
  | cast j =>
    rw [Subst.snoc_castSucc]
    induction j using Fin.cases <;> simp [Fin.castSucc_zero, Fin.castSucc_succ]

@[simp]
public theorem Subst.snoc_extend (σ : Subst m n s) (F u : Tm s n) :
    (σ.snoc F).extend u = (σ.extend u).snoc F := by
  funext i
  induction i using Fin.lastCases with
  | last => rw [Subst.snoc_last, ← Fin.succ_last, Subst.extend_succ, Subst.snoc_last]
  | cast j =>
    rw [Subst.snoc_castSucc]
    induction j using Fin.cases <;> simp [Fin.castSucc_zero, Fin.castSucc_succ]

@[simp]
public theorem Subst.snoc_comp (σ : Subst m n s) (F : Tm s n) (θ : Subst n k s) :
    (σ.snoc F).comp θ = (σ.comp θ).snoc (F.subst θ) := by
  funext i
  induction i using Fin.lastCases <;> simp

public theorem Tm.subst_snoc_weaken (B : Tm s (m + 1)) (σ : Subst m n s) (F : Tm s n) :
    ⇡ (B.subst (σ.snoc F)) = B.subst (σ.weaken.snoc (⇡ F)) := by
  rw [Tm.weaken, Tm.subst_rename, Subst.comp_ren_succ, Subst.snoc_weaken]
  rfl

public theorem Tm.subst_snoc_lift_subst1 (B : Tm s (m + 2)) (σ : Subst m n s) (F u : Tm s n) :
    (B.subst (σ.lift.snoc (⇡ F))) [/ u ] = B.subst ((σ.extend u).snoc F) := by
  rw [← Subst.snoc_lift, Tm.subst_lift_subst1, Subst.snoc_extend]

public theorem Tm.subst_lift_weaken_snoc (B : Tm s (m + 2)) (σ : Subst m n s) (F : Tm s n) :
    ⇡ (B.subst (σ.lift.snoc (⇡ F))) = B.subst (σ.lift.weaken.snoc (⇡ ⇡ F)) :=
  Tm.subst_snoc_weaken B σ.lift (⇡ F)

@[simp]
public theorem Tm.rename_castSucc_subst_snoc (A : Tm s m) (σ : Subst m n s) (F : Tm s n) :
    (A.rename Ren.castSucc).subst (σ.snoc F) = A.subst σ := by
  rw [Tm.rename_subst]
  congr 1
  funext i
  simp

@[simp]
public theorem Subst.snoc_extend_nil (F j : Tm s n) :
    (Subst.nil.extend j).snoc F = Subst.pair F j :=
  Subst.ext_two _ _ rfl rfl

@[simp]
public theorem Subst.liftLast_last (σ : Subst m n s) : σ.liftLast (Fin.last m) = # (Fin.last n) := by
  simp [Subst.liftLast]

@[simp]
public theorem Subst.liftLast_castSucc (σ : Subst m n s) (i : Fin m) :
    σ.liftLast i.castSucc = (σ i).rename Ren.castSucc := by
  simp [Subst.liftLast, Tm.rename_eq_subst]

@[simp]
public theorem Subst.liftLast_lift (σ : Subst m n s) : σ.liftLast.lift = σ.lift.liftLast := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    rw [Subst.liftLast_last, ← Fin.succ_last, Subst.lift_succ, Subst.liftLast_last, Tm.weaken_var,
      Fin.succ_last]
  | cast j =>
    rw [Subst.liftLast_castSucc]
    induction j using Fin.cases <;>
      simp [Fin.castSucc_zero, Fin.castSucc_succ, Tm.weaken, Ren.castSucc_comp_succ]

@[simp]
public theorem Subst.liftLast_single (u : Tm s n) :
    (Subst.single u).liftLast = Subst.single (u.rename Ren.castSucc) := by
  funext i
  induction i using Fin.lastCases with
  | last => rw [Subst.liftLast_last, ← Fin.succ_last, Subst.single_succ]
  | cast j =>
    rw [Subst.liftLast_castSucc]
    induction j using Fin.cases <;> simp [Fin.castSucc_zero, Fin.castSucc_succ]

@[simp]
public theorem Tm.rename_castSucc_subst_liftLast (A : Tm s m) (σ : Subst m n s) :
    (A.rename Ren.castSucc).subst σ.liftLast = (A.subst σ).rename Ren.castSucc := by
  rw [Subst.liftLast, Tm.rename_castSucc_subst_snoc, Tm.subst_rename]

@[simp]
public theorem Subst.liftLast_comp_snoc (σ : Subst m n s) (θ : Subst n k s) (F : Tm s k) :
    σ.liftLast.comp (θ.snoc F) = (σ.comp θ).snoc F := by
  funext i
  induction i using Fin.lastCases with
  | last => simp
  | cast j =>
    simp only [Subst.comp_apply, Subst.liftLast_castSucc, Tm.rename_castSucc_subst_snoc,
      Subst.snoc_castSucc]

public theorem Subst.ren_liftLast (r : Ren m n) :
    (Subst.ren r.liftLast : Subst (m + 1) (n + 1) s) = (Subst.ren r).liftLast := by
  funext i
  induction i using Fin.lastCases <;> simp

theorem Fin.anyBool_congr {f g : Fin k → Bool} (h : ∀ c, f c = g c) :
    Fin.anyBool k f = Fin.anyBool k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Fin.anyBool, h 0, ih fun c => h c.succ]

theorem Fin.sequenceOpt_eq_some_iff {f : Fin k → Option α} {g : Fin k → α} :
    Fin.sequenceOpt k f = some g ↔ ∀ c, f c = some (g c) := by
  induction k with
  | zero =>
    simp only [Fin.sequenceOpt, Option.some.injEq]
    exact ⟨fun h c => c.elim0, fun _ => funext fun c => c.elim0⟩
  | succ k ih =>
    constructor
    · intro h c
      simp only [Fin.sequenceOpt] at h
      cases h0 : f 0 with
      | none => simp [h0] at h
      | some x =>
        cases htl : Fin.sequenceOpt k (fun j => f j.succ) with
        | none => simp [h0, htl] at h
        | some xs =>
          simp only [h0, htl, Option.some.injEq] at h
          subst h
          induction c using Fin.cases with
          | zero => exact h0
          | succ j => exact ih.mp htl j
    · intro h
      have htl : Fin.sequenceOpt k (fun j => f j.succ) = some (fun j => g j.succ) :=
        ih.mpr fun j => h j.succ
      simp only [Fin.sequenceOpt, h 0, htl, Option.some.injEq]
      funext c
      induction c using Fin.cases <;> rfl

theorem Fin.sequenceOpt_isSome {f : Fin k → Option α} :
    (Fin.sequenceOpt k f).isSome = !Fin.anyBool k (fun c => !(f c).isSome) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Fin.sequenceOpt, Fin.anyBool]
    cases h0 : f 0 with
    | none => simp
    | some x =>
      cases htl : Fin.sequenceOpt k (fun j => f j.succ) with
      | none =>
        have h := ih (f := fun j => f j.succ)
        simp [htl] at h
        simp [h]
      | some xs =>
        have h := ih (f := fun j => f j.succ)
        simp [htl] at h
        simp [h]

theorem Fin.sequenceOpt_map {f : Fin k → Option α} {φ : α → β} :
    Fin.sequenceOpt k (fun c => (f c).map φ) = (Fin.sequenceOpt k f).map (fun g c => φ (g c)) := by
  induction k with
  | zero =>
    simp only [Fin.sequenceOpt, Option.map_some, Option.some.injEq]
    funext c
    exact c.elim0
  | succ k ih =>
    simp only [Fin.sequenceOpt, ih]
    cases f 0 <;> cases Fin.sequenceOpt k (fun c => f c.succ) <;> simp
    funext c
    induction c using Fin.cases <;> rfl

@[simp]
public theorem Ren.liftOpt_zero (f : Fin n → Option (Fin m)) : Ren.liftOpt f 0 = some 0 := rfl

@[simp]
public theorem Ren.liftOpt_succ (f : Fin n → Option (Fin m)) (i : Fin n) :
    Ren.liftOpt f i.succ = (f i).map Fin.succ := rfl

@[simp]
public theorem Ren.strengthenLast?_last :
    (Ren.strengthenLast? : Fin (m + 1) → Option (Fin m)) (Fin.last m) = none :=
  Fin.lastCases_last

@[simp]
public theorem Ren.strengthenLast?_castSucc (i : Fin m) :
    Ren.strengthenLast? i.castSucc = some i :=
  Fin.lastCases_castSucc i

@[simp]
public theorem Ren.strengthenZero?_zero :
    (Ren.strengthenZero? : Fin (m + 1) → Option (Fin m)) 0 = none := rfl

@[simp]
public theorem Ren.strengthenZero?_succ (i : Fin m) :
    Ren.strengthenZero? i.succ = some i := rfl

@[simp]
public theorem Ren.liftOpt_strengthenLast? :
    Ren.liftOpt (Ren.strengthenLast? : Fin (m + 1) → Option (Fin m)) = Ren.strengthenLast? := by
  funext i
  induction i using Fin.lastCases with
  | last => rw [Ren.strengthenLast?_last, ← Fin.succ_last, Ren.liftOpt_succ, Ren.strengthenLast?_last]; rfl
  | cast j =>
    rw [Ren.strengthenLast?_castSucc]
    induction j using Fin.cases <;> simp [Fin.castSucc_zero, Fin.castSucc_succ]

theorem Ren.strengthenLast?_iff :
    ∀ (i : Fin (m + 1)) (j : Fin m), Ren.strengthenLast? i = some j ↔ Ren.castSucc j = i := by
  intro i j
  induction i using Fin.lastCases with
  | last =>
    simp [Fin.ext_iff, Nat.ne_of_lt j.isLt]
  | cast k =>
    simp [Fin.ext_iff, eq_comm]

theorem Ren.strengthenZero?_iff :
    ∀ (i : Fin (m + 1)) (j : Fin m), Ren.strengthenZero? i = some j ↔ Ren.succ j = i := by
  intro i j
  induction i using Fin.cases with
  | zero => simp [Fin.succ_ne_zero]
  | succ k => simp [eq_comm]

theorem Ren.liftOpt_isSome {f : Fin n → Option (Fin m)} {k : Fin n}
    (h : ∀ i, (f i).isSome = !decide (i = k)) :
    ∀ i, (Ren.liftOpt f i).isSome = !decide (i = k.succ) := by
  intro i
  induction i using Fin.cases with
  | zero => simp [(Fin.succ_ne_zero k).symm]
  | succ j => simp [h j]

private theorem Option.isSome_bind_const (o : Option α) (g : α → Option β) (b : Bool)
    (hg : ∀ x, (g x).isSome = b) : (o.bind g).isSome = (o.isSome && b) := by
  cases o <;> simp [hg]

private theorem Tm.unrename?_rename_eq_some {r : Ren m n} {f : Fin n → Option (Fin m)}
    (h : ∀ j, f (r j) = some j) (t₀ : Tm s m) :
    (t₀.rename r).unrename? f = some t₀ := by
  have hlift : ∀ {m n} {r : Ren m n} {f : Fin n → Option (Fin m)},
      (∀ j, f (r j) = some j) → ∀ j, Ren.liftOpt f (r.lift j) = some j := by
    intro _ _ r f h j
    induction j using Fin.cases <;> simp [h]
  induction t₀ generalizing n with
  | elim _ _ _ _ _ ihe ihj iha =>
    simp [Fin.sequenceOpt_eq_some_iff.mpr fun κ => ihe κ (hlift (hlift h)), ihj h, iha h]
  | _ => simp_all [hlift h]

private theorem Tm.rename_of_unrename?_eq_some {r : Ren m n} {f : Fin n → Option (Fin m)}
    (h : ∀ i j, f i = some j → r j = i) {t : Tm s n} {t₀ : Tm s m}
    (ht : t.unrename? f = some t₀) :
    t₀.rename r = t := by
  have hlift : ∀ {m n} {r : Ren m n} {f : Fin n → Option (Fin m)},
      (∀ i j, f i = some j → r j = i) → ∀ i j, Ren.liftOpt f i = some j → r.lift j = i := by
    intro _ _ r f h i j hij
    induction i using Fin.cases with
    | zero =>
      simp only [Ren.liftOpt_zero, Option.some.injEq] at hij
      subst hij; rfl
    | succ i =>
      simp only [Ren.liftOpt_succ, Option.map_eq_some_iff] at hij
      obtain ⟨j', hj', rfl⟩ := hij
      simp [h i j' hj']
  induction t generalizing m t₀ with
  | var x =>
    simp only [Tm.unrename?, Option.map_eq_some_iff] at ht
    obtain ⟨j, hj, rfl⟩ := ht
    simp [h x j hj]
  | elim c k e ix a ihe ihj iha =>
    simp only [Tm.unrename?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨e', he', ix', hix', a', ha', rfl⟩ := ht
    simp only [Tm.rename, ihj h hix', iha h ha']
    congr 1
    funext κ
    exact ihe κ (hlift (hlift h)) (Fin.sequenceOpt_eq_some_iff.mp he' κ)
  | top | star | «refl» | u _ =>
    simp only [Tm.unrename?, Option.some.injEq] at ht
    subst ht; rfl
  | lam _ ih =>
    simp only [Tm.unrename?, Option.map_eq_some_iff] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    exact congrArg Tm.lam (ih (hlift h) hx)
  | fst _ ih | snd _ ih | mu _ _ ih | ctor _ _ _ ih =>
    simp only [Tm.unrename?, Option.map_eq_some_iff] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    simp [ih h hx]
  | pi _ _ ih₁ ih₂ | sigma _ _ ih₁ ih₂ =>
    simp only [Tm.unrename?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    simp [ih₁ h hx, ih₂ (hlift h) hy]
  | app _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | topElim _ _ ih₁ ih₂ | j _ _ ih₁ ih₂ =>
    simp only [Tm.unrename?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    simp [ih₁ h hx, ih₂ h hy]
  | id _ _ _ ih₁ ih₂ ih₃ =>
    simp only [Tm.unrename?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := ht
    simp [ih₁ h hx, ih₂ h hy, ih₃ h hz]

public theorem Tm.unrename?_eq_some_iff {r : Ren m n} {f : Fin n → Option (Fin m)}
    (h : ∀ i j, f i = some j ↔ r j = i) (t : Tm s n) (t₀ : Tm s m) :
    t.unrename? f = some t₀ ↔ t₀.rename r = t :=
  ⟨Tm.rename_of_unrename?_eq_some fun i j => (h i j).mp,
   fun heq => heq ▸ Tm.unrename?_rename_eq_some (fun j => (h (r j) j).mpr rfl) t₀⟩

public theorem Tm.unrename?_isSome_of_forbid {f : Fin n → Option (Fin m)} {k : Fin n}
    (h : ∀ i, (f i).isSome = !decide (i = k)) (t : Tm s n) :
    (t.unrename? f).isSome = !t.hasVar k := by
  induction t generalizing m with
  | var x => simp [h x]
  | pi _ _ ih₁ ih₂ | sigma _ _ ih₁ ih₂ =>
    simp [Option.isSome_bind_const _ _ _ fun _ => Option.isSome_map,
      ih₁ h, ih₂ (Ren.liftOpt_isSome h)]
  | lam _ ih => simpa using ih (Ren.liftOpt_isSome h)
  | app _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | topElim _ _ ih₁ ih₂ | j _ _ ih₁ ih₂ =>
    simp [Option.isSome_bind_const _ _ _ fun _ => Option.isSome_map, ih₁ h, ih₂ h]
  | fst _ ih | snd _ ih | mu _ _ ih | ctor _ _ _ ih => simpa using ih h
  | id _ _ _ ih₁ ih₂ ih₃ =>
    simp [Option.isSome_bind_const _ _ _ fun _ =>
      Option.isSome_bind_const _ _ _ fun _ => Option.isSome_map, ih₁ h, ih₂ h, ih₃ h,
      Bool.and_assoc]
  | top | star | «refl» | u _ => rfl
  | elim c l e ix a ihe ihj iha =>
    have he : (Fin.sequenceOpt l fun κ => (e κ).unrename? (Ren.liftOpt (Ren.liftOpt f))).isSome =
        !Fin.anyBool l (fun κ => (e κ).hasVar k.succ.succ) := by
      rw [Fin.sequenceOpt_isSome]
      congr 1
      exact Fin.anyBool_congr fun κ => by
        rw [ihe κ (Ren.liftOpt_isSome (Ren.liftOpt_isSome h)), Bool.not_not]
    simp [Option.isSome_bind_const _ _ _ fun _ =>
      Option.isSome_bind_const _ _ _ fun _ => Option.isSome_map, he, ihj h, iha h, Bool.and_assoc]

@[simp]
public theorem Tm.unrename?_embed (h : s ≤ s') (f : Fin n → Option (Fin m)) (t : Tm s n) :
    (t.embed h).unrename? f = (t.unrename? f).map (Tm.embed h) := by
  induction t generalizing m with
  | elim _ _ _ _ _ ihe ihj iha =>
    simp [ihe, ihj, iha, Fin.sequenceOpt_map, Option.map_bind, Option.bind_map, Function.comp_def]
  | _ => simp_all [Option.map_bind, Option.bind_map, Function.comp_def]

public theorem Tm.unrename?_rename (r : Ren n k) (f : Fin k → Option (Fin l)) (t : Tm s n) :
    (t.rename r).unrename? f = t.unrename? (fun i => f (r i)) := by
  have hlift : ∀ {n k l} (r : Ren n k) (f : Fin k → Option (Fin l)),
      (fun i => Ren.liftOpt f (r.lift i)) = Ren.liftOpt (fun i => f (r i)) := by
    intro _ _ _ r f
    funext i
    induction i using Fin.cases <;> rfl
  induction t generalizing k l with
  | elim _ _ _ _ _ ihe ihj iha =>
    simp only [Tm.rename, Tm.unrename?, ihe, ihj, iha, hlift]
  | _ => simp_all

public theorem Tm.unrename?_map_rename (r : Ren m k) (f : Fin n → Option (Fin m)) (t : Tm s n) :
    (t.unrename? f).map (Tm.rename r) = t.unrename? (fun i => (f i).map r) := by
  have hlift : ∀ {n m k} (r : Ren m k) (f : Fin n → Option (Fin m)),
      Ren.liftOpt (fun i => (f i).map r) = fun i => (Ren.liftOpt f i).map r.lift := by
    intro _ _ _ r f
    funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ j => cases hfj : f j <;> simp [hfj] <;> rfl
  induction t generalizing m k with
  | var x => cases hfx : f x <;> simp [hfx] <;> rfl
  | pi _ _ ih₁ ih₂ | sigma _ _ ih₁ ih₂ =>
    simp [← ih₁, ← ih₂, hlift, Option.map_bind, Option.bind_map, Function.comp_def]
  | lam _ ih =>
    simp [← ih, hlift, Function.comp_def]
  | app _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | topElim _ _ ih₁ ih₂ | j _ _ ih₁ ih₂ =>
    simp [← ih₁, ← ih₂, Option.map_bind, Option.bind_map, Function.comp_def]
  | fst _ ih | snd _ ih | mu _ _ ih | ctor _ _ _ ih =>
    simp [← ih, Function.comp_def]
  | id _ _ _ ih₁ ih₂ ih₃ =>
    simp [← ih₁, ← ih₂, ← ih₃, Option.map_bind, Option.bind_map, Function.comp_def]
  | top | star | «refl» | u _ => rfl
  | elim c l e ix a ihe ihj iha =>
    have hseq : (Fin.sequenceOpt l fun κ => (e κ).unrename? fun i =>
        (Ren.liftOpt (Ren.liftOpt f) i).map r.lift.lift) =
        (Fin.sequenceOpt l fun κ => (e κ).unrename? (Ren.liftOpt (Ren.liftOpt f))).map
          (fun g κ => (g κ).rename r.lift.lift) := by
      rw [← Fin.sequenceOpt_map]
      congr 1
      funext κ
      exact (ihe κ r.lift.lift _).symm
    simp [← ihj, ← iha, hlift, hseq, Option.map_bind, Option.bind_map, Function.comp_def]

public theorem Tm.strengthenLast?_eq_some_iff (t : Tm s (m + 1)) (t₀ : Tm s m) :
    t.strengthenLast? = some t₀ ↔ t₀.rename Ren.castSucc = t :=
  Tm.unrename?_eq_some_iff Ren.strengthenLast?_iff t t₀

public theorem Tm.strengthenZero?_eq_some_iff (t : Tm s (m + 1)) (t₀ : Tm s m) :
    t.strengthenZero? = some t₀ ↔ ⇡ t₀ = t :=
  Tm.unrename?_eq_some_iff Ren.strengthenZero?_iff t t₀

@[simp]
public theorem Tm.strengthenLast?_rename_castSucc (t₀ : Tm s m) :
    (t₀.rename Ren.castSucc).strengthenLast? = some t₀ :=
  (Tm.strengthenLast?_eq_some_iff _ _).mpr rfl

@[simp]
public theorem Tm.strengthenZero?_weaken (t₀ : Tm s m) :
    (⇡ t₀).strengthenZero? = some t₀ :=
  (Tm.strengthenZero?_eq_some_iff _ _).mpr rfl

public theorem Tm.strengthenLast?_isSome (t : Tm s (m + 1)) :
    t.strengthenLast?.isSome = !t.hasVar (Fin.last m) :=
  Tm.unrename?_isSome_of_forbid (fun i => by
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp [Fin.ext_iff, Nat.ne_of_lt j.isLt]) t

public theorem Tm.strengthenLast?_eq_none_iff (t : Tm s (m + 1)) :
    t.strengthenLast? = none ↔ t.hasVar (Fin.last m) = true := by
  have h := Tm.strengthenLast?_isSome t
  cases h1 : t.strengthenLast? <;> cases h2 : t.hasVar (Fin.last m) <;> simp_all

public theorem Tm.strengthenZero?_isSome (t : Tm s (m + 1)) :
    t.strengthenZero?.isSome = !t.hasVar 0 :=
  Tm.unrename?_isSome_of_forbid (fun i => by
    induction i using Fin.cases with
    | zero => simp
    | succ j => simp [Fin.succ_ne_zero]) t

public theorem Tm.strengthenZero?_eq_none_iff (t : Tm s (m + 1)) :
    t.strengthenZero? = none ↔ t.hasVar 0 = true := by
  have h := Tm.strengthenZero?_isSome t
  cases h1 : t.strengthenZero? <;> cases h2 : t.hasVar 0 <;> simp_all

@[simp]
public theorem Tm.strengthenLast?_embed (h : s ≤ s') (t : Tm s (m + 1)) :
    (t.embed h).strengthenLast? = t.strengthenLast?.map (Tm.embed h) :=
  Tm.unrename?_embed h Ren.strengthenLast? t

@[simp]
public theorem Tm.strengthenZero?_embed (h : s ≤ s') (t : Tm s (m + 1)) :
    (t.embed h).strengthenZero? = t.strengthenZero?.map (Tm.embed h) :=
  Tm.unrename?_embed h Ren.strengthenZero? t

@[simp]
public theorem Tm.strengthenLast?_rename_liftLast (r : Ren m k) (t : Tm s (m + 1)) :
    (t.rename r.liftLast).strengthenLast? = t.strengthenLast?.map (Tm.rename r) := by
  unfold Tm.strengthenLast?
  rw [Tm.unrename?_rename, Tm.unrename?_map_rename]
  congr 1
  funext i
  induction i using Fin.lastCases <;> simp <;> rfl

@[simp]
public theorem Tm.strengthenLast?_weaken (t : Tm s (m + 1)) :
    (⇡ t).strengthenLast? = t.strengthenLast?.map Tm.weaken := by
  simpa [Tm.weaken] using Tm.strengthenLast?_rename_liftLast Ren.succ t

public theorem Tm.strengthenLast?_pi (τ : Tm s (m + 1)) (υ : Tm s (m + 2)) :
    (Π̶ τ υ).strengthenLast? = τ.strengthenLast?.bind fun τ' => υ.strengthenLast?.map (Tm.pi τ') := by
  simp [Tm.strengthenLast?]

public theorem Tm.strengthenLast?_sigma (τ : Tm s (m + 1)) (υ : Tm s (m + 2)) :
    (Σ̶ τ υ).strengthenLast? = τ.strengthenLast?.bind fun τ' => υ.strengthenLast?.map (Tm.sigma τ') := by
  simp [Tm.strengthenLast?]

@[simp]
public theorem Tm.hasVar_embed (h : s ≤ s') (t : Tm s n) (i : Fin n) :
    (t.embed h).hasVar i = t.hasVar i := by
  induction t with
  | elim _ _ _ _ _ ihe ihj iht =>
    simp [Fin.anyBool_congr fun c => ihe c _, ihj, iht]
  | _ => simp_all

@[simp]
public theorem Tm.hasVar_castSucc (A : Tm s m) :
    (A.rename Ren.castSucc).hasVar (Fin.last m) = false := by
  have h := Tm.strengthenLast?_isSome (A.rename Ren.castSucc)
  simp at h
  exact h

@[simp]
public theorem Tm.hasVar_weaken_zero (B : Tm s n) :
    (⇡ B).hasVar 0 = false := by
  have h := Tm.strengthenZero?_isSome (⇡ B)
  simp at h
  exact h

@[simp]
public theorem Tm.hasVar_rename_liftLast (r : Ren m k) (t : Tm s (m + 1)) :
    (t.rename r.liftLast).hasVar (Fin.last k) = t.hasVar (Fin.last m) := by
  have h1 := Tm.strengthenLast?_isSome (t.rename r.liftLast)
  have h2 := Tm.strengthenLast?_isSome t
  rw [Tm.strengthenLast?_rename_liftLast, Option.isSome_map] at h1
  cases h3 : (t.rename r.liftLast).hasVar (Fin.last k) <;> cases h4 : t.hasVar (Fin.last m) <;>
    simp_all

@[simp]
public theorem Tm.hasVar_weaken_last (t : Tm s (m + 1)) :
    (⇡ t).hasVar (Fin.last (m + 1)) = t.hasVar (Fin.last m) := by
  simpa [Tm.weaken] using Tm.hasVar_rename_liftLast Ren.succ t

public theorem Tm.hasVar_rename_inj {r : Ren m n} (hr : Function.Injective r) (t : Tm s m)
    (i : Fin m) : (t.rename r).hasVar (r i) = t.hasVar i := by
  induction t generalizing n with
  | var x => simp [hr.eq_iff]
  | pi _ _ ihτ ihυ =>
    simp [ihτ hr, ← Ren.lift_succ, ihυ (Ren.lift_injective hr)]
  | lam _ iht =>
    simp [← Ren.lift_succ, iht (Ren.lift_injective hr)]
  | sigma _ _ ihτ ihυ =>
    simp [ihτ hr, ← Ren.lift_succ, ihυ (Ren.lift_injective hr)]
  | elim _ _ _ _ _ ihe ihj iht =>
    have hm : ∀ c, ((_ : Tm s _).rename r.lift.lift).hasVar (r i).succ.succ = _ :=
      fun c => by simpa [Ren.lift_succ] using ihe c (Ren.lift_injective (Ren.lift_injective hr)) i.succ.succ
    simp [Fin.anyBool_congr hm, ihj hr, iht hr]
  | _ => simp_all

@[simp]
public theorem Tm.hasVar_weaken_succ (B : Tm s n) (i : Fin n) :
    (⇡ B).hasVar i.succ = B.hasVar i :=
  Tm.hasVar_rename_inj (fun _ _ h => Fin.succ_inj.mp h) B i

public theorem Tm.subst_snoc_congr_of_not_hasVar {B : Tm s (m + 1)} {σ : Subst m n s}
    {F₁ F₂ : Tm s n} (h : B.hasVar (Fin.last m) = false) :
    B.subst (σ.snoc F₁) = B.subst (σ.snoc F₂) := by
  have hsome : B.strengthenLast?.isSome = true := by rw [Tm.strengthenLast?_isSome, h]; rfl
  obtain ⟨B₀, hB₀⟩ := Option.isSome_iff_exists.mp hsome
  rw [← (Tm.strengthenLast?_eq_some_iff B B₀).mp hB₀,
    Tm.rename_castSucc_subst_snoc, Tm.rename_castSucc_subst_snoc]
