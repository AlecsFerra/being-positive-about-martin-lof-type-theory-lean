module

public import PositiveTT.Syntax.Signature
public import Mathlib.Data.Nat.Basic
import PositiveTT.Syntax.SyntaxProperties

@[simp]
public theorem Polarity.flip_flip (p : Polarity) : p.flip.flip = p := by
  cases p <;> rfl

@[simp]
public theorem Polarity.select_flip (p : Polarity) (x y : α) :
    p.flip.select x y = p.select y x := by
  cases p <;> rfl

@[simp]
public theorem Polarity.select_same (p : Polarity) (x : α) : p.select x x = x := by
  cases p <;> rfl

@[simp]
public theorem Polarity.select_weaken (p : Polarity) (x y : Tm s n) :
    ⇡ (p.select x y) = p.select (⇡ x) (⇡ y) := by
  cases p <;> rfl

@[simp]
public theorem Polarity.select_subst (p : Polarity) (x y : Tm s n) (σ : Subst n m s) :
    (p.select x y).subst σ = p.select (x.subst σ) (y.subst σ) := by
  cases p <;> rfl

@[simp]
public theorem Polarity.select_fam_weaken (p : Polarity) (f g : FamMap s n) :
    (p.select f g).weaken = p.select f.weaken g.weaken := by
  cases p <;> rfl

@[simp]
public theorem Polarity.select_fam_subst (p : Polarity) (f g : FamMap s n) (σ : Subst n m s) :
    (p.select f g).subst σ = p.select (f.subst σ) (g.subst σ) := by
  cases p <;> rfl

@[simp]
public theorem Tm.subst_weaken_snoc_select_subst1 (B : Tm s (m + 1)) (σ : Subst m n s)
    (p : Polarity) (F₁ F₂ u : Tm s n) :
    (B.subst (σ.weaken.snoc (p.select (⇡ F₁) (⇡ F₂)))) [/ u ] =
      B.subst (σ.snoc (p.select F₁ F₂)) := by
  rw [← Polarity.select_weaken, Tm.subst_weaken_snoc_subst1]

@[simp]
public theorem Tm.subst_snoc_lift_select_subst1 (B : Tm s (m + 2)) (σ : Subst m n s)
    (p : Polarity) (F₁ F₂ u : Tm s n) :
    (B.subst (σ.lift.snoc (p.select (⇡ F₁) (⇡ F₂)))) [/ u ] =
      B.subst ((σ.extend u).snoc (p.select F₁ F₂)) := by
  rw [← Polarity.select_weaken, Tm.subst_snoc_lift_subst1]

@[simp]
public theorem FamMap.apply_subst (f : FamMap s n) (σ : Subst n m s) (a u : Tm s n) :
    (f.apply a u).subst σ = (f.subst σ).apply (a.subst σ) (u.subst σ) := by
  induction f generalizing u <;> simp_all

@[simp]
public theorem FamMap.apply_rename (f : FamMap s n) (r : Ren n m) (a u : Tm s n) :
    (f.apply a u).rename r = (f.rename r).apply (a.rename r) (u.rename r) := by
  induction f generalizing u <;> simp_all

@[simp]
public theorem FamMap.rename_succ (f : FamMap s n) : f.rename Ren.succ = f.weaken := by
  induction f <;> simp_all [Tm.weaken]

@[simp]
public theorem FamMap.apply_weaken (f : FamMap s n) (a u : Tm s n) :
    ⇡ (f.apply a u) = f.weaken.apply (⇡ a) (⇡ u) := by
  rw [Tm.weaken, FamMap.apply_rename, FamMap.rename_succ]

@[simp]
public theorem FamMap.apply_embed (f : FamMap s n) (h : s ≤ s') (a u : Tm s n) :
    (f.apply a u).embed h = (f.embed h).apply (a.embed h) (u.embed h) := by
  induction f generalizing u <;> simp_all

public theorem FamMap.rename_eq_subst (f : FamMap s n) (r : Ren n m) :
    f.rename r = f.subst (Subst.ren r) := by
  induction f <;> simp_all [Tm.rename_eq_subst]

@[simp]
public theorem FamMap.weaken_rename (f : FamMap s n) (r : Ren n m) :
    f.weaken.rename r.lift = (f.rename r).weaken := by
  induction f <;> simp_all

@[simp]
public theorem FamMap.weaken_subst (f : FamMap s n) (σ : Subst n m s) :
    f.weaken.subst σ.lift = (f.subst σ).weaken := by
  induction f <;> simp_all

@[simp]
public theorem FamMap.weaken_embed (f : FamMap s n) (h : s ≤ s') :
    f.weaken.embed h = (f.embed h).weaken := by
  induction f <;> simp_all

@[simp]
public theorem FamMap.weaken_subst_single (f : FamMap s n) (u : Tm s n) :
    f.weaken.subst (Subst.single u) = f := by
  induction f <;> simp_all

@[simp]
public theorem FamMap.weaken_subst_head (f : FamMap s n) (u : Tm s (n + 1)) :
    f.weaken.subst (Subst.head u) = f.weaken := by
  induction f <;> simp_all

@[simp]
public theorem FamMap.weaken_weaken_subst_double (f : FamMap s n) (a b : Tm s n) :
    f.weaken.weaken.subst (Subst.double a b) = f := by
  induction f <;> simp_all [Subst.double]

@[simp]
public theorem Tm.act_rename_castSucc (p : Polarity) (A : Tm s m)
    (θ : Subst m m' s) (f : FamMap s m') (t : Tm s m') :
    (A.rename Ren.castSucc).act p θ f t = t := by
  cases A with
  | app g a =>
    cases p with
    | neg => rfl
    | pos =>
      cases g with
      | var x =>
        have hx : x.castSucc ≠ Fin.last m := fun e =>
          Nat.ne_of_lt x.isLt (congrArg Fin.val e)
        simp [hx]
      | _ => rfl
  | pi _ _ => simp
  | sigma _ _ => simp
  | _ => rfl

public theorem Tm.act_of_strengthenLast? {p : Polarity} {B : Tm s (m + 1)} {B₀ : Tm s m}
    {θ : Subst m m' s} {f : FamMap s m'} {t : Tm s m'} (h : B.strengthenLast? = some B₀) :
    B.act p θ f t = t := by
  rw [← (Tm.strengthenLast?_eq_some_iff B B₀).mp h]
  exact Tm.act_rename_castSucc p B₀ θ f t

@[simp]
public theorem Tm.act_subst (p : Polarity) (B : Tm s (m + 1)) (θ : Subst m m' s)
    (f : FamMap s m') (t : Tm s m') (σ : Subst m' k s) :
    (B.act p θ f t).subst σ = B.act p (θ.comp σ) (f.subst σ) (t.subst σ) := by
  cases B with
  | app g a =>
    cases p with
    | neg => rfl
    | pos =>
      cases g with
      | var x =>
        simp only [Tm.act_app_var]
        split <;> cases ha : a.strengthenLast? <;> simp
      | _ => rfl
  | pi τ υ =>
    cases hb : (τ.strengthenLast?.isNone || υ.strengthenLast?.isNone) with
    | false => simp [hb]
    | true =>
      simp [hb, Tm.act_subst _ τ, Tm.act_subst _ υ, Subst.lift_comp, Subst.weaken_comp_lift]
  | sigma τ υ =>
    cases hb : (τ.strengthenLast?.isNone || υ.strengthenLast?.isNone) with
    | false => simp [hb]
    | true => simp [hb, Tm.act_subst _ τ, Tm.act_subst _ υ]
  | _ => rfl

@[simp]
public theorem Tm.act_rename (p : Polarity) (B : Tm s (m + 1)) (θ : Subst m m' s)
    (f : FamMap s m') (t : Tm s m') (r : Ren m' k) :
    (B.act p θ f t).rename r =
      B.act p (θ.comp (Subst.ren r)) (f.rename r) (t.rename r) := by
  rw [Tm.rename_eq_subst, Tm.act_subst, FamMap.rename_eq_subst, ← Tm.rename_eq_subst]

@[simp]
public theorem Tm.weaken_act (p : Polarity) (B : Tm s (m + 1)) (θ : Subst m m' s)
    (f : FamMap s m') (t : Tm s m') :
    ⇡ (B.act p θ f t) = B.act p θ.weaken f.weaken (⇡ t) := by
  rw [Tm.weaken, Tm.act_rename, Subst.comp_ren_succ, FamMap.rename_succ]

@[simp]
public theorem Tm.act_embed (h : s ≤ s') (p : Polarity) (B : Tm s (m + 1))
    (θ : Subst m m' s) (f : FamMap s m') (t : Tm s m') :
    (B.act p θ f t).embed h =
      (B.embed h).act p (θ.embed h) (f.embed h) (t.embed h) := by
  cases B with
  | app g a =>
    cases p with
    | neg => rfl
    | pos =>
      cases g with
      | var x =>
        simp only [Tm.act_app_var, Tm.embed, Tm.strengthenLast?_embed]
        split <;> cases ha : a.strengthenLast? <;> simp
      | _ => rfl
  | pi τ υ =>
    cases hb : (τ.strengthenLast?.isNone || υ.strengthenLast?.isNone) with
    | false => simp [hb]
    | true => simp [hb, Tm.act_embed h _ τ, Tm.act_embed h _ υ]
  | sigma τ υ =>
    cases hb : (τ.strengthenLast?.isNone || υ.strengthenLast?.isNone) with
    | false => simp [hb]
    | true => simp [hb, Tm.act_embed h _ τ, Tm.act_embed h _ υ]
  | _ => rfl

public theorem Tm.act_rename_liftLast (r : Ren m k) (p : Polarity) (B : Tm s (m + 1))
    (θ : Subst k m' s) (f : FamMap s m') (t : Tm s m') :
    (B.rename r.liftLast).act p θ f t = B.act p ((Subst.ren r).comp θ) f t := by
  cases B with
  | app g a =>
    cases p with
    | neg => rfl
    | pos =>
      cases g with
      | var x =>
        induction x using Fin.lastCases with
        | last => cases ha : a.strengthenLast? <;> simp [ha]
        | cast j =>
          have hne : (r j).castSucc ≠ Fin.last k := fun e =>
            Nat.ne_of_lt (r j).isLt (congrArg Fin.val e)
          have hne' : j.castSucc ≠ Fin.last m := fun e =>
            Nat.ne_of_lt j.isLt (congrArg Fin.val e)
          simp [hne, hne']
      | _ => rfl
  | pi τ υ =>
    have hwk : (Subst.ren r).comp θ.weaken = ((Subst.ren r).comp θ).weaken := rfl
    cases hb : (τ.strengthenLast?.isNone || υ.strengthenLast?.isNone) with
    | false =>
      simp only [Tm.rename, Tm.act_pi, Ren.liftLast_lift, Tm.strengthenLast?_rename_liftLast,
        Option.isNone_map, hb, Bool.false_eq_true, ↓reduceIte]
    | true =>
      simp only [Tm.rename, Tm.act_pi, Ren.liftLast_lift, Tm.strengthenLast?_rename_liftLast,
        Option.isNone_map, hb, ↓reduceIte]
      rw [Tm.act_rename_liftLast r.lift p υ, Tm.act_rename_liftLast r p.flip τ,
        Subst.ren_comp_lift, hwk]
  | sigma τ υ =>
    have hext : ∀ u, (Subst.ren r.lift).comp (θ.extend u) = ((Subst.ren r).comp θ).extend u := by
      intro u; funext j; induction j using Fin.cases <;> rfl
    cases hb : (τ.strengthenLast?.isNone || υ.strengthenLast?.isNone) with
    | false =>
      simp only [Tm.rename, Tm.act_sigma, Ren.liftLast_lift, Tm.strengthenLast?_rename_liftLast,
        Option.isNone_map, hb, Bool.false_eq_true, ↓reduceIte]
    | true =>
      simp only [Tm.rename, Tm.act_sigma, Ren.liftLast_lift, Tm.strengthenLast?_rename_liftLast,
        Option.isNone_map, hb, ↓reduceIte]
      rw [Tm.act_rename_liftLast r p τ, Tm.act_rename_liftLast r.lift p υ, hext]
  | _ => rfl

public theorem Tm.act_weaken (p : Polarity) (B : Tm s (m + 1)) (θ : Subst (m + 1) m' s)
    (f : FamMap s m') (t : Tm s m') :
    (⇡ B).act p θ f t = B.act p ((Subst.ren Ren.succ).comp θ) f t := by
  simpa [Tm.weaken] using Tm.act_rename_liftLast Ren.succ p B θ f t

@[simp]
public theorem Tm.act_weaken_lift (p : Polarity) (B : Tm s (m + 1)) (θ : Subst m m' s)
    (f : FamMap s (m' + 1)) (t : Tm s (m' + 1)) :
    (⇡ B).act p θ.lift f t = B.act p θ.weaken f t := by
  rw [Tm.act_weaken]
  rfl

@[simp]
public theorem Tm.act_weaken_extend (p : Polarity) (B : Tm s (m + 1)) (θ : Subst m m' s)
    (u : Tm s m') (f : FamMap s m') (t : Tm s m') :
    (⇡ B).act p (θ.extend u) f t = B.act p θ f t := by
  rw [Tm.act_weaken]
  rfl

@[simp]
public theorem Tm.map_subst (τ : Tm s (m + 1)) (θ : Subst m m' s) (r t : Tm s m')
    (σ : Subst m' k s) :
    (τ.map θ r t).subst σ = τ.map (θ.comp σ) (r.subst σ) (t.subst σ) := by
  simp [Tm.map]

@[simp]
public theorem Tm.comap_subst (τ : Tm s (m + 1)) (θ : Subst m m' s) (t : Tm s m')
    (σ : Subst m' k s) :
    (τ.comap θ t).subst σ = τ.comap (θ.comp σ) (t.subst σ) := by
  simp [Tm.comap]

@[simp]
public theorem Tm.map_embed (h : s ≤ s') (τ : Tm s (m + 1)) (θ : Subst m m' s)
    (r t : Tm s m') :
    (τ.map θ r t).embed h = (τ.embed h).map (θ.embed h) (r.embed h) (t.embed h) := by
  simp [Tm.map]

@[simp]
public theorem Tm.comap_embed (h : s ≤ s') (τ : Tm s (m + 1)) (θ : Subst m m' s)
    (t : Tm s m') :
    (τ.comap θ t).embed h = (τ.embed h).comap (θ.embed h) (t.embed h) := by
  simp [Tm.comap]

@[simp]
public theorem Sig.decl_code (Δ : Sig s) (c : Fin s) : Δ[c].code = c := rfl

@[simp]
public theorem Decl.indexTy_rename (D : Decl s) (r : Ren n m) :
    (D.indexTy : Tm s n).rename r = D.indexTy :=
  Tm.ofClosed_rename D.index r

@[simp]
public theorem Decl.indexTy_subst (D : Decl s) (σ : Subst n m s) :
    (D.indexTy : Tm s n).subst σ = D.indexTy :=
  Tm.ofClosed_subst _ σ

@[simp]
public theorem Decl.indexTy_weaken (D : Decl s) : ⇡ (D.indexTy : Tm s n) = D.indexTy :=
  Tm.ofClosed_weaken D.index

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
public theorem Decl.down_subst (D : Decl s) (k : Fin D.arity) (j t : Tm s n)
    (σ : Subst n m s) :
    (D.down k j t).subst σ = D.down k (j.subst σ) (t.subst σ) := by
  simp [Decl.down]

@[simp]
public theorem Decl.up_subst (D : Decl s) (k : Fin D.arity)
    (e : Fin D.arity → Tm s (n + 2)) (j t : Tm s n) (σ : Subst n m s) :
    (D.up k e j t).subst σ
      = D.up k (fun k => (e k).subst σ.lift.lift) (j.subst σ) (t.subst σ) := by
  simp [Decl.up]

@[simp]
public theorem Decl.etaMethods_subst (D : Decl s) (k : Fin D.arity) (σ : Subst n m s) :
    (D.etaMethods k : Tm s (n + 2)).subst σ.lift.lift = D.etaMethods k := by
  simp [Decl.etaMethods]

@[simp]
public theorem Decl.etaMethods_subst2 (D : Decl s) (k : Fin D.arity) (j u : Tm s n) :
    (D.etaMethods k) [/ j , u ] = Tm.ctor D.code k (D.down k j u) := by
  simp [Decl.etaMethods, Tm.subst2]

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

public theorem Sig.prefix_decl_index (Δ : Sig s') (h : s ≤ s') (c : Fin s) :
    ((Δ.prefix h)[c].index).embed h = Δ[Fin.castLE h c].index := by
  simp [Sig.decl, Sig.prefix]

public theorem Sig.prefix_decl_indexTy (Δ : Sig s') (h : s ≤ s') (c : Fin s) :
    ((Δ.prefix h)[c].indexTy : Tm s n).embed h = Δ[Fin.castLE h c].indexTy := by
  simp [Decl.indexTy, Sig.prefix_decl_index]

public theorem Sig.prefix_decl_body (Δ : Sig s') (h : s ≤ s') (c : Fin s)
    (k : Fin (Δ.prefix h)[c].arity) :
    ((Δ.prefix h)[c].body k : Tm s (n + 2)).embed h = Δ[Fin.castLE h c].body k := by
  simp [Sig.decl, Sig.prefix]

public theorem Sig.prefix_decl_total (Δ : Sig s') (h : s ≤ s') (c : Fin s) (P : Tm s (n + 2)) :
    ((Δ.prefix h)[c].total P).embed h = Δ[Fin.castLE h c].total (P.embed h) := by
  simp [Decl.total, Sig.decl]

public theorem Sig.prefix_decl_recursor (Δ : Sig s') (h : s ≤ s') (c : Fin s)
    (e : Fin (Δ.prefix h)[c].arity → Tm s (n + 2)) :
    ((Δ.prefix h)[c].recursor e).embed h =
      Δ[Fin.castLE h c].recursor (fun k => (e k).embed h) := by
  simp [Decl.recursor, Sig.decl]

public theorem Sig.prefix_decl_down (Δ : Sig s') (h : s ≤ s') (c : Fin s)
    (k : Fin (Δ.prefix h)[c].arity) (j t : Tm s n) :
    ((Δ.prefix h)[c].down k j t).embed h =
      Δ[Fin.castLE h c].down k (j.embed h) (t.embed h) := by
  simp [Decl.down, Sig.prefix_decl_body]

public theorem Sig.prefix_decl_up (Δ : Sig s') (h : s ≤ s') (c : Fin s)
    (k : Fin (Δ.prefix h)[c].arity) (e : Fin (Δ.prefix h)[c].arity → Tm s (n + 2))
    (j t : Tm s n) :
    ((Δ.prefix h)[c].up k e j t).embed h =
      Δ[Fin.castLE h c].up k (fun k => (e k).embed h) (j.embed h) (t.embed h) := by
  simp [Decl.up, Sig.prefix_decl_body, Sig.prefix_decl_recursor]

public theorem Sig.prefix_decl_etaMethods (Δ : Sig s') (h : s ≤ s') (c : Fin s)
    (k : Fin (Δ.prefix h)[c].arity) :
    ((Δ.prefix h)[c].etaMethods k : Tm s (n + 2)).embed h =
      Δ[Fin.castLE h c].etaMethods k := by
  simp [Decl.etaMethods, Sig.prefix_decl_down]

public theorem Sig.prefix_decl_methodTy (Δ : Sig s') (h : s ≤ s') (c : Fin s)
    (k : Fin (Δ.prefix h)[c].arity) (P : Tm s (n + 2)) :
    ((Δ.prefix h)[c].methodTy k P).embed h =
      Δ[Fin.castLE h c].methodTy k (P.embed h) := by
  simp [Decl.methodTy, Sig.prefix_decl_etaMethods]

public theorem Sig.up_eq (Δ : Sig s) (c : Fin s) (k : Fin Δ[c].arity)
    (e : Fin Δ[c].arity → Tm s (m + 2)) (j u : Tm s m) :
    Δ[c].up k e j u = (((Δ c).actionTm k).embed (Nat.le_of_lt c.isLt)).subst
      (((Subst.nil.extend j).extend (Δ[c].recursor e)).extend u) := by
  rw [Decl.up, Sig.decl_body_zero]
  unfold Entry.actionTm
  rw [Tm.map_embed, Tm.map_subst]
  congr 1
  funext i
  match i with
  | 0 => rfl
