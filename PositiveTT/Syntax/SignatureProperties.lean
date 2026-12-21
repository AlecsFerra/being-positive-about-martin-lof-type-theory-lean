module

public import PositiveTT.Syntax.Signature
public import Mathlib.Data.Nat.Basic
import PositiveTT.Syntax.SyntaxProperties

theorem Subst.ren_succ_comp_lift (σ : Subst n m s) : (Subst.ren Ren.succ).comp σ.lift = σ.weaken :=
  rfl

@[simp]
public theorem Tm.weakenMap_subst (f : Tm s (n + 2)) (σ : Subst n m s) :
    f.weakenMap.subst σ.lift.lift.lift = (f.subst σ.lift.lift).weakenMap := by
  rw [Tm.weakenMap, Tm.weakenMap, Tm.rename_eq_subst, Tm.rename_eq_subst, Tm.subst_subst,
    Tm.subst_subst, Subst.ren_comp_lift, Subst.ren_comp_lift, Subst.lift_comp_ren,
    Subst.lift_comp_ren, Subst.ren_succ_comp_lift, Subst.comp_ren_succ]

@[simp]
public theorem Tm.act_subst (τ : Tm s k) (i : Fin k) (θ : Subst k n s) (f : Tm s (n + 2))
    (t : Tm s n) (σ : Subst n m s) :
    (τ.act i θ f t).subst σ = τ.act i (θ.comp σ) (f.subst σ.lift.lift) (t.subst σ) := by
  induction τ generalizing n m with
  | app g a =>
    cases g with
    | var x => by_cases hx : x = i <;> simp [hx, Tm.subst2_subst]
    | _ => rfl
  | pi τ υ ihτ ihυ =>
    rw [Tm.act, Tm.act]
    split <;> simp_all [Subst.weaken_comp_lift, Subst.lift_comp]
  | sigma τ υ ihτ ihυ =>
    rw [Tm.act, Tm.act]
    split <;> simp_all
  | _ => rfl

@[simp]
public theorem Subst.embed_id (h : s ≤ s') : (Subst.id : Subst n n s).embed h = Subst.id :=
  rfl

@[simp]
public theorem Tm.occurs_embed (h : s ≤ s') (t : Tm s n) (i : Fin n) :
    (t.embed h).occurs i = t.occurs i := by
  induction t <;> simp_all

@[simp]
public theorem Tm.act_embed (h : s ≤ s') (τ : Tm s k) (i : Fin k) (θ : Subst k n s)
    (f : Tm s (n + 2)) (t : Tm s n) :
    (τ.act i θ f t).embed h = (τ.embed h).act i (θ.embed h) (f.embed h) (t.embed h) := by
  induction τ generalizing n with
  | app g a =>
    cases g with
    | var x => by_cases hx : x = i <;> simp [hx, Tm.subst2]
    | _ => rfl
  | pi τ υ ihτ ihυ =>
    rw [Tm.act, Tm.embed, Tm.act]
    split <;> simp_all [Tm.weakenMap]
  | sigma τ υ ihτ ihυ =>
    rw [Tm.act, Tm.embed, Tm.act]
    split <;> simp_all
  | _ => rfl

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
public theorem Decl.recursor_subst (D : Decl s) (e : Fin D.arity → Tm s (n + 2))
    (σ : Subst n m s) :
    (D.recursor e).subst σ = D.recursor (fun k => (e k).subst σ.lift.lift) := by
  simp [Decl.recursor, Tm.weakenUnder2_subst]

@[simp]
public theorem Decl.comap_subst (D : Decl s) (k : Fin D.arity) (j t : Tm s n)
    (σ : Subst n m s) :
    (D.comap k j t).subst σ = D.comap k (j.subst σ) (t.subst σ) := by
  simp [Decl.comap]

@[simp]
public theorem Decl.map_subst (D : Decl s) (k : Fin D.arity)
    (e : Fin D.arity → Tm s (n + 2)) (j t : Tm s n) (σ : Subst n m s) :
    (D.map k e j t).subst σ
      = D.map k (fun k => (e k).subst σ.lift.lift) (j.subst σ) (t.subst σ) := by
  simp [Decl.map]

@[simp]
public theorem Decl.etaMethods_subst (D : Decl s) (k : Fin D.arity) (σ : Subst n m s) :
    (D.etaMethods k : Tm s (n + 2)).subst σ.lift.lift = D.etaMethods k := by
  simp [Decl.etaMethods]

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

public theorem Tm.act_of_not_occurs (τ : Tm s k) (h : τ.occurs i = false) (θ : Subst k n s)
    (f : Tm s (n + 2)) (t : Tm s n) : τ.act i θ f t = t := by
  cases τ with
  | app g a => cases g <;> simp_all
  | pi τ υ => simp_all
  | sigma τ υ => simp_all
  | _ => rfl

public theorem Ren.lift_injective (r : Ren k m) (hr : Function.Injective r) :
    Function.Injective (Ren.lift r) := by
  intro x y h
  induction x using Fin.cases <;> induction y using Fin.cases <;>
    simp_all [Ren.lift, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, hr.eq_iff]

public theorem Tm.occurs_rename (t : Tm s k) (r : Ren k m) (hr : Function.Injective r) (i : Fin k) :
    (t.rename r).occurs (r i) = t.occurs i := by
  induction t generalizing m with
  | var x => simp [hr.eq_iff]
  | pi _ _ ih₁ ih₂ => simp [ih₁ r hr, ← Ren.lift_succ, ih₂ _ (Ren.lift_injective _ hr)]
  | lam _ ih => simp [← Ren.lift_succ, ih _ (Ren.lift_injective _ hr)]
  | sigma _ _ ih₁ ih₂ => simp [ih₁ r hr, ← Ren.lift_succ, ih₂ _ (Ren.lift_injective _ hr)]
  | elim _ _ _ _ _ ih₁ ih₂ ih₃ =>
    simp [ih₂ r hr, ih₃ r hr, ← Ren.lift_succ, ih₁ _ _ (Ren.lift_injective _
      (Ren.lift_injective _ hr))]
  | _ => simp_all


public theorem Tm.not_occurs_rename (t : Tm s k) (r : Ren k m) (j : Fin m) (h : ∀ x, r x ≠ j) :
    (t.rename r).occurs j = false := by
  have hl : ∀ {k m} {r : Ren k m} {j : Fin m}, (∀ x, r x ≠ j) → ∀ x, r.lift x ≠ j.succ := by
    intro k m r j h x
    induction x using Fin.cases with
    | zero => exact (Fin.succ_ne_zero _).symm
    | succ x => rw [Ren.lift_succ]; exact fun e => h x (Fin.succ_inj.mp e)
  induction t generalizing m with
  | var x => simpa using h x
  | pi _ _ ih₁ ih₂ => simp [ih₁ r j h, ih₂ _ _ (hl h)]
  | lam _ ih => simp [ih _ _ (hl h)]
  | sigma _ _ ih₁ ih₂ => simp [ih₁ r j h, ih₂ _ _ (hl h)]
  | elim _ _ _ _ _ ih₁ ih₂ ih₃ => simp [ih₂ r j h, ih₃ r j h, ih₁ _ _ _ (hl (hl h))]
  | _ => simp_all

@[simp]
public theorem Tm.occurs_castSucc (t : Tm s n) : (t.rename Ren.castSucc).occurs (Fin.last n)
    = false :=
  t.not_occurs_rename _ _ fun x => Fin.ne_of_lt (Fin.castSucc_lt_last x)

public theorem Tm.subst_agree (t : Tm s k) (h : t.occurs i = false) (θ θ' : Subst k m s)
    (hθ : ∀ x, x ≠ i → θ x = θ' x) : t.subst θ = t.subst θ' := by
  have hl : ∀ {k n} {θ θ' : Subst k n s} {i : Fin k}, (∀ x, x ≠ i → θ x = θ' x) →
      ∀ x, x ≠ i.succ → θ.lift x = θ'.lift x := by
    intro k n θ θ' i hθ x hx
    induction x using Fin.cases with
    | zero => rfl
    | succ x => rw [Subst.lift_succ, Subst.lift_succ, hθ x (fun e => hx (e ▸ rfl))]
  induction t generalizing m with
  | var x => simp_all
  | pi _ _ ih₁ ih₂ => simp at h; simp [ih₁ h.1 _ _ hθ, ih₂ h.2 _ _ (hl hθ)]
  | lam _ ih => simp at h; simp [ih h _ _ (hl hθ)]
  | app _ _ ih₁ ih₂ => simp at h; simp [ih₁ h.1 _ _ hθ, ih₂ h.2 _ _ hθ]
  | sigma _ _ ih₁ ih₂ => simp at h; simp [ih₁ h.1 _ _ hθ, ih₂ h.2 _ _ (hl hθ)]
  | pair _ _ ih₁ ih₂ => simp at h; simp [ih₁ h.1 _ _ hθ, ih₂ h.2 _ _ hθ]
  | fst _ ih => simp at h; simp [ih h _ _ hθ]
  | snd _ ih => simp at h; simp [ih h _ _ hθ]
  | id _ _ _ ih₁ ih₂ ih₃ => simp at h; simp [ih₁ h.1.1 _ _ hθ, ih₂ h.1.2 _ _ hθ, ih₃ h.2 _ _ hθ]
  | j _ _ ih₁ ih₂ => simp at h; simp [ih₁ h.1 _ _ hθ, ih₂ h.2 _ _ hθ]
  | topElim _ _ ih₁ ih₂ => simp at h; simp [ih₁ h.1 _ _ hθ, ih₂ h.2 _ _ hθ]
  | mu _ _ ih => simp at h; simp [ih h _ _ hθ]
  | ctor _ _ _ ih => simp at h; simp [ih h _ _ hθ]
  | elim _ _ _ _ _ ih₁ ih₂ ih₃ =>
    simp at h
    simp [ih₂ h.1.2 _ _ hθ, ih₃ h.2 _ _ hθ]
    exact funext fun k => ih₁ k (h.1.1 k) _ _ (hl (hl hθ))
  | _ => rfl

public theorem Tm.act_rename (τ : Tm s k) (r : Ren k m) (hr : Function.Injective r) (i : Fin k)
    (θ : Subst m n s) (f : Tm s (n + 2)) (t : Tm s n) :
    (τ.rename r).act (r i) θ f t = τ.act i ((Subst.ren r).comp θ) f t := by
  induction τ generalizing m n with
  | app g a =>
    cases g with
    | var x => by_cases hx : x = i <;> simp [hx, hr.eq_iff, Tm.subst2]
    | _ => rfl
  | pi τ υ ihτ ihυ =>
    have e : (Π̶ (τ.rename r) (υ.rename r.lift)).occurs (r i) = (Π̶ τ υ).occurs i :=
      Tm.occurs_rename (Π̶ τ υ) r hr i
    rw [Tm.rename, Tm.act, Tm.act, e]
    split
    · rw [← Ren.lift_succ, ihυ _ (Ren.lift_injective _ hr), ihτ _ hr, Subst.ren_comp_lift]
      rfl
    · rfl
  | sigma τ υ ihτ ihυ =>
    have e : (Σ̶ (τ.rename r) (υ.rename r.lift)).occurs (r i) = (Σ̶ τ υ).occurs i :=
      Tm.occurs_rename (Σ̶ τ υ) r hr i
    rw [Tm.rename, Tm.act, Tm.act, e]
    split
    · rw [← Ren.lift_succ, ihυ _ (Ren.lift_injective _ hr), ihτ _ hr]
      congr 2
      funext x
      induction x using Fin.cases <;> rfl
    · rfl
  | _ => rfl

@[simp]
public theorem Tm.act_weaken_lift (τ : Tm s (k + 1)) (θ : Subst (k + 1) n s) (f : Tm s (n + 1 + 2))
    (t : Tm s (n + 1)) : (⇡ τ).act (Fin.last (k + 1)) θ.lift f t = τ.act (Fin.last k)
    θ.weaken f t :=
  Tm.act_rename τ Ren.succ (fun _ _ h => Fin.succ_inj.mp h) (Fin.last k) θ.lift f t

@[simp]
public theorem Tm.act_weaken_extend (τ : Tm s (k + 1)) (θ : Subst (k + 1) n s) (u : Tm s n)
    (f : Tm s (n + 2)) (t : Tm s n) : (⇡ τ).act (Fin.last (k + 1)) (θ.extend u) f t = τ.act
    (Fin.last k) θ f t :=
  Tm.act_rename τ Ren.succ (fun _ _ h => Fin.succ_inj.mp h) (Fin.last k) (θ.extend u) f t

@[simp]
public theorem Subst.inst_last (ρ : Subst n m s) (F : Tm s m) : ρ.inst F (Fin.last n) = F :=
  Fin.lastCases_last

@[simp]
public theorem Subst.inst_castSucc (ρ : Subst n m s) (F : Tm s m) (x : Fin n) :
    ρ.inst F x.castSucc = ρ x :=
  Fin.lastCases_castSucc _

@[simp]
public theorem Subst.ren_castSucc_comp_inst (ρ : Subst n m s) (F : Tm s m) :
    (Subst.ren Ren.castSucc).comp (ρ.inst F) = ρ :=
  funext fun x => Subst.inst_castSucc ρ F x

public theorem Subst.inst_agree (ρ : Subst n m s) (F F' : Tm s m) (x : Fin (n + 1))
    (hx : x ≠ Fin.last n) :
    ρ.inst F x = ρ.inst F' x := by
  induction x using Fin.lastCases with
  | last => exact absurd rfl hx
  | cast x => simp

public theorem Subst.ext_last {σ τ : Subst (n + 1) m s} (hl : σ (Fin.last n) = τ (Fin.last n))
    (hc : ∀ x : Fin n, σ x.castSucc = τ x.castSucc) : σ = τ :=
  funext fun x => Fin.lastCases (motive := fun x => σ x = τ x) hl hc x

@[simp]
public theorem Subst.inst_lift (ρ : Subst n m s) (F : Tm s m) :
    (ρ.inst F).lift = ρ.lift.inst ⇡ F := by
  refine Subst.ext_last ?_ fun x => ?_
  · show (ρ.inst F).lift (Fin.last n).succ = _
    rw [Subst.lift_succ, Subst.inst_last, Subst.inst_last]
  · rw [Subst.inst_castSucc]
    induction x using Fin.cases with
    | zero => rw [Fin.castSucc_zero, Subst.lift_zero, Subst.lift_zero]
    | succ x => rw [← Fin.succ_castSucc, Subst.lift_succ, Subst.inst_castSucc, Subst.lift_succ]

@[simp]
public theorem Subst.inst_weaken (ρ : Subst n m s) (F : Tm s m) :
    (ρ.inst F).weaken = ρ.weaken.inst ⇡ F := by
  refine Subst.ext_last ?_ fun x => ?_
  · rw [Subst.weaken_apply, Subst.inst_last, Subst.inst_last]
  · rw [Subst.weaken_apply, Subst.inst_castSucc, Subst.inst_castSucc, Subst.weaken_apply]

@[simp]
public theorem Subst.inst_extend (ρ : Subst n m s) (F u : Tm s m) : (ρ.inst F).extend u =
    (ρ.extend u).inst F := by
  refine Subst.ext_last ?_ fun x => ?_
  · show (ρ.inst F).extend u (Fin.last n).succ = _
    rw [Subst.extend_succ, Subst.inst_last, Subst.inst_last]
  · rw [Subst.inst_castSucc]
    induction x using Fin.cases with
    | zero => rw [Fin.castSucc_zero, Subst.extend_zero, Subst.extend_zero]
    | succ x => rw [← Fin.succ_castSucc, Subst.extend_succ, Subst.inst_castSucc, Subst.extend_succ]

public theorem Tm.subst_inst_agree (B : Tm s (n + 1)) (h : B.occurs (Fin.last n) = false)
    (ρ : Subst n m s)
    (F F' : Tm s m) : B.subst (ρ.inst F) = B.subst (ρ.inst F') :=
  B.subst_agree h _ _ (Subst.inst_agree ρ F F')

public theorem Tm.weakenMap_subst_extend (f : Tm s (n + 2)) (π : Subst (n + 1) m s) (a u : Tm s m) :
    f.weakenMap.subst ((π.extend a).extend u) = f.subst
    (((Subst.ren Ren.succ).comp π |>.extend a).extend u) := by
  rw [Tm.weakenMap, Tm.rename_subst]
  congr 1
  funext x
  induction x using Fin.cases with
  | zero => rfl
  | succ x => induction x using Fin.cases <;> rfl

@[simp]
public theorem Subst.ren_castSucc_comp_extend (θ : Subst (n + 1) m s) (u : Tm s m) :
    (Subst.ren Ren.castSucc).comp (θ.extend u) = ((Subst.ren Ren.castSucc).comp θ).extend u := by
  funext x
  induction x using Fin.cases <;> rfl

@[simp]
public theorem Subst.ren_castSucc_comp_lift (θ : Subst (n + 1) m s) :
    (Subst.ren Ren.castSucc).comp θ.lift = ((Subst.ren Ren.castSucc).comp θ).lift := by
  rw [← Ren.lift_castSucc, Subst.ren_comp_lift]

@[simp]
public theorem Subst.ren_castSucc_comp_weaken (θ : Subst (n + 1) m s) :
    (Subst.ren Ren.castSucc).comp θ.weaken = ((Subst.ren Ren.castSucc).comp θ).weaken :=
  rfl

@[simp]
public theorem Tm.weaken_ofClosed (t : Tm s 0) : ⇡ (t.ofClosed : Tm s n) = t.ofClosed := by
  rw [Tm.weaken, Tm.rename_eq_subst, Tm.ofClosed_subst]

public theorem Tm.subst_weaken (t : Tm s k) (σ : Subst k n s) : t.subst σ.weaken = ⇡ (t.subst σ)
    := by
  rw [Tm.weaken, Tm.subst_rename, Subst.comp_ren_succ]

@[simp]
public theorem Tm.subst_inst_lift_subst1 (B : Tm s (n + 1 + 1)) (ρ : Subst n m s) (F u : Tm s m) :
    (B.subst (ρ.lift.inst ⇡ F)) [/ u ] = B.subst ((ρ.extend u).inst F) := by
  rw [← Subst.inst_lift, Tm.subst_lift_subst1, Subst.inst_extend]

@[simp]
public theorem Tm.subst_inst_weaken (B : Tm s (n + 1)) (ρ : Subst n m s) (F : Tm s m) :
    B.subst (ρ.weaken.inst ⇡ F) = ⇡ (B.subst (ρ.inst F)) := by
  rw [← Subst.inst_weaken, Tm.subst_weaken]

@[simp]
public theorem Tm.weaken_subst_inst_lift (B : Tm s (n + 1)) (ρ : Subst n m s) (F : Tm s m) :
    (⇡ B).subst (ρ.lift.inst ⇡ F) = ⇡ (B.subst (ρ.inst F)) := by
  rw [← Subst.inst_lift, Tm.weaken_subst]

@[simp]
public theorem Tm.act_castSucc (A : Tm s n) (θ : Subst (n + 1) m s) (f : Tm s (m + 2)) (t : Tm s m)
    :
    (A.rename Ren.castSucc).act (Fin.last n) θ f t = t :=
  Tm.act_of_not_occurs _ (Tm.occurs_castSucc A) θ f t

@[simp]
public theorem Tm.weaken_subst_head (u : Tm s n) (X : Tm s (n + 1)) : (⇡ u).subst (Subst.head X)
    = ⇡ u := by
  rw [Subst.head, Tm.weaken_subst_extend, Tm.weaken, Tm.rename_eq_subst]

@[simp]
public theorem Subst.weaken_comp_head (θ : Subst k n s) (X : Tm s (n + 1)) : θ.weaken.comp
    (Subst.head X) = θ.weaken :=
  funext fun x => Tm.weaken_subst_head (θ x) X

@[simp]
public theorem Tm.weakenMap_subst_head (f : Tm s (n + 2)) (X : Tm s (n + 1)) :
    f.weakenMap.subst (Subst.head X).lift.lift = f.weakenMap := by
  rw [Tm.weakenMap, Tm.rename_subst, Tm.rename_eq_subst]
  congr 1
  funext x
  induction x using Fin.cases with
  | zero => rfl
  | succ x => induction x using Fin.cases <;> rfl

@[simp]
public theorem Subst.head_zero : (Subst.head (# 0) : Subst (n + 1) (n + 1) s) = Subst.id := by
  funext x
  induction x using Fin.cases <;> rfl

@[simp]
public theorem Subst.head_apply_zero (X : Tm s (n + 1)) : Subst.head X 0 = X :=
  rfl

public theorem Tm.rename_succ_lift_subst1 (t X : Tm s (k + 1)) :
    (t.rename Ren.succ.lift) [/ X ] = t.subst (Subst.head X) := by
  rw [Tm.subst1, Tm.rename_subst]
  congr 1
  funext x
  induction x using Fin.cases <;> rfl

@[simp]
public theorem Tm.weakenUnder2_subst_extend (t : Tm s (n + 2)) (σ : Subst n m s) (a b c d : Tm s m)
    :
    t.weakenUnder2.subst ((((σ.extend a).extend b).extend c).extend d) = t.subst
    ((σ.extend c).extend d) := by
  rw [Tm.weakenUnder2, Tm.rename_subst]
  congr 1
  funext x
  induction x using Fin.cases with
  | zero => rfl
  | succ x => induction x using Fin.cases <;> rfl
