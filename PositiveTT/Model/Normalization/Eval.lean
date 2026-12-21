module

public import PositiveTT.Domains.Dinf
public import PositiveTT.Model.Env
public import PositiveTT.Syntax.Signature
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Syntax.SignatureProperties
public import PositiveTT.Typing.Typing

namespace Normalization

open Normalization

noncomputable section

@[expose]
public def ActionEnv (s : Nat) : Type := Fin s → (a : Nat) → Fin a → D∞ →ₛ D∞ →ₛ D∞ →ₛ D∞

@[expose]
public def Dinf.strictFam (c : Nat) : D∞ := Dinf.lam (ƛₛ d ↦ d ⨾ Dinf.mu c d)

@[expose]
public def Dinf.methodsTest (a : Nat) (E : Fin a → ValEnv (n + 2) →ₛ D∞) : ValEnv n →ₛ D∞ :=
  ƛₛ ρ ↦ Dinf.seqFin a (fun k => E k (ρ ∷ Dinf.ne ∷ Dinf.ne)) Dinf.ne

@[expose]
public def Dinf.elimFun : D∞ →ₛ (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ :=
  ƛₛ m g ↦ m ⨾ Dinf.lam (ƛₛ i ↦ m ⨾ i ⨾ Dinf.lam (ƛₛ x ↦ m ⨾ i ⨾ g i x))

@[expose]
public def Dinf.elimFix (a : Nat) (U : Fin a → D∞ →ₛ D∞ →ₛ D∞ →ₛ D∞)
    (E : Fin a → ValEnv (n + 2) →ₛ D∞) : ValEnv n →ₛ (D∞ →ₛ D∞ →ₛ D∞) :=
  ƛₛ ρ ↦ ScottContinuous.lfp (ƛₛ g i x ↦ Dinf.dispatchNe a (fun k => ƛₛ v ↦
    E k (ρ ∷ i ∷ U k i (Dinf.elimFun (Dinf.methodsTest a E ρ) g) v)) x)

public theorem Dinf.elimFix_eq (a : Nat) (U : Fin a → D∞ →ₛ D∞ →ₛ D∞ →ₛ D∞)
    (E : Fin a → ValEnv (n + 2) →ₛ D∞) (ρ : ValEnv n) (i x : D∞) :
    Dinf.elimFix a U E ρ i x = Dinf.dispatchNe a (fun k => ƛₛ v ↦
      E k (ρ ∷ i ∷ U k i (Dinf.elimFun (Dinf.methodsTest a E ρ) (Dinf.elimFix a U E ρ)) v)) x := by
  exact congrArg (fun f : D∞ →ₛ D∞ →ₛ D∞ => f i x) (ScottContinuous.lfp_fix _).symm

public theorem Dinf.elimFix_congr {ρ₁ : ValEnv n} {ρ₂ : ValEnv m}
    {E₁ : Fin a → ValEnv (n + 2) →ₛ D∞} {E₂ : Fin a → ValEnv (m + 2) →ₛ D∞}
    (hE : ∀ k i v, E₁ k (ρ₁ ∷ i ∷ v) = E₂ k (ρ₂ ∷ i ∷ v)) :
    Dinf.elimFix a U E₁ ρ₁ = Dinf.elimFix a U E₂ ρ₂ := by
  simp [Dinf.elimFix, Dinf.methodsTest, hE]

public theorem Dinf.methodsTest_le {E₁ E₂ : Fin a → ValEnv (n + 2) →ₛ D∞}
    (hE : ∀ k ρ, E₁ k ρ ≤ E₂ k ρ) (ρ : ValEnv n) :
    Dinf.methodsTest a E₁ ρ ≤ Dinf.methodsTest a E₂ ρ := by
  simp [Dinf.methodsTest]
  exact ScottContinuousF.le₂ (Dinf.seqFin a) (fun k => hE k _) le_rfl

public theorem Dinf.elimFix_le {E₁ E₂ : Fin a → ValEnv (n + 2) →ₛ D∞} (hE : ∀ k ρ, E₁ k ρ ≤ E₂ k ρ)
    (ρ : ValEnv n) :
    Dinf.elimFix a U E₁ ρ ≤ Dinf.elimFix a U E₂ ρ := by
  simp [Dinf.elimFix]
  refine ScottContinuousF.le₁ ScottContinuous.lfp fun g i x => ?_
  simp
  refine ScottContinuousF.le₂ (Dinf.dispatchNe a) (fun k v => ?_) le_rfl
  simp
  refine le_trans (hE k _) (ScottContinuousF.le₁ (E₂ k) (Env.cons_le le_rfl ?_))
  exact ScottContinuousF.le₃ (U k) le_rfl
    (ScottContinuousF.le₂ Dinf.elimFun (Dinf.methodsTest_le hE ρ) le_rfl) le_rfl

section
set_option hygiene false

scoped notation:max "⟦" Δ:51 " ∣ " t:51 "⟧ᵈ" => Tm.eval Δ t

@[simp, expose]
public def Tm.eval (Δ : ActionEnv s) : Tm s n → ValEnv n →ₛ D∞
  | # i => ƛₛ ρ ↦ ρ.get i
  | 𝓤 ℓ => ƛₛ _ ↦ Dinf.univ ℓ
  | Π̶ τ υ => ƛₛ ρ ↦ ⟦ Δ ∣ τ ⟧ᵈ ρ ⨾ ⟦ Δ ∣ υ ⟧ᵈ (ρ ∷ Dinf.ne) ⨾
      Dinf.pi (⟦ Δ ∣ τ ⟧ᵈ ρ) (ƛₛ d ↦ ⟦ Δ ∣ υ ⟧ᵈ (ρ ∷ d))
  | Σ̶ τ υ => ƛₛ ρ ↦ ⟦ Δ ∣ τ ⟧ᵈ ρ ⨾ ⟦ Δ ∣ υ ⟧ᵈ (ρ ∷ Dinf.ne) ⨾
      Dinf.sigma (⟦ Δ ∣ τ ⟧ᵈ ρ) (ƛₛ d ↦ ⟦ Δ ∣ υ ⟧ᵈ (ρ ∷ d))
  | ƛ t => ƛₛ ρ ↦ ⟦ Δ ∣ t ⟧ᵈ (ρ ∷ Dinf.ne) ⨾ Dinf.lam (ƛₛ d ↦ ⟦ Δ ∣ t ⟧ᵈ (ρ ∷ d))
  | .app f a => ƛₛ ρ ↦ ⟦ Δ ∣ a ⟧ᵈ ρ ⨾ Dinf.appNe (⟦ Δ ∣ f ⟧ᵈ ρ) (⟦ Δ ∣ a ⟧ᵈ ρ)
  | ⸨ a , b ⸩ => ƛₛ ρ ↦ ⟦ Δ ∣ a ⟧ᵈ ρ ⨾ ⟦ Δ ∣ b ⟧ᵈ ρ ⨾ Dinf.pair (⟦ Δ ∣ a ⟧ᵈ ρ) (⟦ Δ ∣ b ⟧ᵈ ρ)
  | pr₁ p => ƛₛ ρ ↦ Dinf.fstNe (⟦ Δ ∣ p ⟧ᵈ ρ)
  | pr₂ p => ƛₛ ρ ↦ Dinf.sndNe (⟦ Δ ∣ p ⟧ᵈ ρ)
  | Id τ a b => ƛₛ ρ ↦ ⟦ Δ ∣ τ ⟧ᵈ ρ ⨾ ⟦ Δ ∣ a ⟧ᵈ ρ ⨾ ⟦ Δ ∣ b ⟧ᵈ ρ ⨾
      Dinf.id (⟦ Δ ∣ τ ⟧ᵈ ρ) (⟦ Δ ∣ a ⟧ᵈ ρ) (⟦ Δ ∣ b ⟧ᵈ ρ)
  | refl => ƛₛ _ ↦ Dinf.refl
  | J d p => ƛₛ ρ ↦ ⟦ Δ ∣ d ⟧ᵈ ρ ⨾ Dinf.whenRefl (⟦ Δ ∣ p ⟧ᵈ ρ) (⟦ Δ ∣ d ⟧ᵈ ρ)
  | ⊤̶ => ƛₛ _ ↦ Dinf.top
  | ⋆ => ƛₛ _ ↦ Dinf.star
  | .topElim d t => ƛₛ ρ ↦ Dinf.whenStar (⟦ Δ ∣ t ⟧ᵈ ρ) (⟦ Δ ∣ d ⟧ᵈ ρ)
  | μ c a => ƛₛ ρ ↦ ⟦ Δ ∣ a ⟧ᵈ ρ ⨾ Dinf.mu c (⟦ Δ ∣ a ⟧ᵈ ρ)
  | .ctor c k t => ƛₛ ρ ↦ ⟦ Δ ∣ t ⟧ᵈ ρ ⨾ Dinf.inj c k (⟦ Δ ∣ t ⟧ᵈ ρ)
  | .elim c a e ix t => ƛₛ ρ ↦ Dinf.methodsTest a (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ ⨾ ⟦ Δ ∣ ix ⟧ᵈ ρ ⨾
      Dinf.elimFix a (Δ c a) (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ (⟦ Δ ∣ ix ⟧ᵈ ρ) (⟦ Δ ∣ t ⟧ᵈ ρ)

public theorem Tm.eval_rename (t : Tm s n) (r : Ren n m) (ρ : ValEnv m) :
    ⟦ Δ ∣ t.rename r ⟧ᵈ ρ = ⟦ Δ ∣ t ⟧ᵈ (ρ.rename r) := by
  induction t generalizing m
  case elim ihe ihj iht =>
    simp [iht, ihj, Dinf.methodsTest, ihe]
    exact congrArg (fun f : D∞ →ₛ D∞ →ₛ D∞ => _ ⨾ _ ⨾ f _ _)
      (Dinf.elimFix_congr fun k i v => by simp [ihe])
  all_goals simp_all

@[simp]
public theorem Tm.eval_weaken (t : Tm s n) (ρ : ValEnv n) (d : D∞) :
    ⟦ Δ ∣ ⇡ t ⟧ᵈ (ρ ∷ d) = ⟦ Δ ∣ t ⟧ᵈ ρ := by
  rw [Tm.weaken, Tm.eval_rename, Env.rename_succ_cons]

@[simp, expose]
public def Subst.eval (Δ : ActionEnv s) (σ : Subst n m s) (ρ : ValEnv m) : ValEnv n :=
  fun i => ⟦ Δ ∣ σ i.rev ⟧ᵈ ρ

@[simp]
theorem Subst.eval_lift_cons (σ : Subst n m s) (ρ : ValEnv m) (d : D∞) :
    σ.lift.eval Δ (ρ ∷ d) = σ.eval Δ ρ ∷ d := by
  ext i
  induction i using Fin.cases <;> simp [Subst.lift]

@[simp]
public theorem Tm.eval_subst (t : Tm s n) (σ : Subst n m s) (ρ : ValEnv m) :
    ⟦ Δ ∣ t.subst σ ⟧ᵈ ρ = ⟦ Δ ∣ t ⟧ᵈ (σ.eval Δ ρ) := by
  induction t generalizing m
  case elim ihe ihj iht =>
    simp [iht, ihj, Dinf.methodsTest, ihe]
    exact congrArg (fun f : D∞ →ₛ D∞ →ₛ D∞ => _ ⨾ _ ⨾ f _ _)
      (Dinf.elimFix_congr fun k i v => by simp [ihe])
  all_goals simp_all

@[simp]
public theorem Subst.eval_extend (θ : Subst n m s) (u : Tm s m) (ρ : ValEnv m) :
    (θ.extend u).eval Δ ρ = θ.eval Δ ρ ∷ ⟦ Δ ∣ u ⟧ᵈ ρ := by
  ext j
  induction j using Fin.cases <;> simp

@[simp]
public theorem Subst.eval_weaken (θ : Subst m m' s) (ρ : ValEnv m') (x : D∞) :
    θ.weaken.eval Δ (ρ ∷ x) = θ.eval Δ ρ := by
  ext j
  simp

@[simp]
public theorem Subst.eval_id (ρ : ValEnv n) : (Subst.id : Subst n n s).eval Δ ρ = ρ :=
  Env.ext fun i => by simp [Subst.id, Env.get]

@[simp]
public theorem Tm.eval_subst1 (t : Tm s (n + 1)) (u : Tm s n) (ρ : ValEnv n) :
    ⟦ Δ ∣ t [/ u ] ⟧ᵈ ρ = ⟦ Δ ∣ t ⟧ᵈ (ρ ∷ ⟦ Δ ∣ u ⟧ᵈ ρ) := by
  simp [Tm.subst1, Subst.single]

@[simp]
public theorem Tm.eval_subst2 (t : Tm s (n + 2)) (j u : Tm s n) (ρ : ValEnv n) :
    ⟦ Δ ∣ t [/ j , u ] ⟧ᵈ ρ = ⟦ Δ ∣ t ⟧ᵈ (ρ ∷ ⟦ Δ ∣ j ⟧ᵈ ρ ∷ ⟦ Δ ∣ u ⟧ᵈ ρ) := by
  simp [Tm.subst2, Subst.double]

public theorem Tm.eval_weakenUnder2 (t : Tm s (n + 2)) (ρ : ValEnv n) (k v a b : D∞) :
    ⟦ Δ ∣ t.weakenUnder2 ⟧ᵈ (ρ ∷ k ∷ v ∷ a ∷ b) = ⟦ Δ ∣ t ⟧ᵈ (ρ ∷ a ∷ b) := by
  have e : Env.rename (Ren.succ.comp Ren.succ) (ρ ∷ k ∷ v) = ρ := Env.ext fun i => by simp
  rw [Tm.weakenUnder2, Tm.eval_rename]
  simp [e]

public theorem Tm.eval_embed (h : s ≤ s') {Δ : ActionEnv s} {Δ' : ActionEnv s'}
    (hΔ : ∀ c, Δ' (Fin.castLE h c) = Δ c) (t : Tm s n) (ρ : ValEnv n) :
    ⟦ Δ' ∣ t.embed h ⟧ᵈ ρ = ⟦ Δ ∣ t ⟧ᵈ ρ := by
  induction t with
  | elim c' k e j t ihe ihj iht =>
    have he : ∀ i, ⟦ Δ' ∣ (e i).embed h ⟧ᵈ = ⟦ Δ ∣ e i ⟧ᵈ :=
      fun i => ScottContinuousF.ext (ihe i)
    simp [iht, ihj, he, hΔ]
  | _ => simp_all

@[expose]
public def Dinf.callNe : D∞ →ₛ D∞ →ₛ D∞ →ₛ D∞ :=
  ƛₛ r a y ↦ y ⨾ Dinf.appNe (a ⨾ Dinf.appNe r a) y

@[expose]
public def Dinf.sectionFn (g : D∞ →ₛ D∞ →ₛ D∞) : D∞ →ₛ D∞ →ₛ D∞ :=
  ƛₛ a y ↦ y ⨾ g a y ⨾ Dinf.pair y (g a y)

@[expose]
public def Dinf.fstFn : D∞ →ₛ D∞ →ₛ D∞ := ƛₛ _ y ↦ Dinf.fstNe y

@[simp, expose]
public def Tm.actDen (Δ : ActionEnv s) :
    Tm s m → Fin m → ValEnv m →ₛ (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞
  | .app # x a, i => if x = i then ƛₛ ρ g t ↦ g (⟦ Δ ∣ a ⟧ᵈ ρ) t else ƛₛ _ _ t ↦ t
  | Π̶ τ υ, i => if (Π̶ τ υ).occurs i then ƛₛ ρ g t ↦
      Tm.actDen Δ υ i.succ (ρ ∷ Dinf.ne) g
          (Tm.actDen Δ τ i ρ g Dinf.ne ⨾ Dinf.appNe t (Tm.actDen Δ τ i ρ g Dinf.ne)) ⨾
        Dinf.lam (ƛₛ d ↦ Tm.actDen Δ υ i.succ (ρ ∷ d) g
          (Tm.actDen Δ τ i ρ g d ⨾ Dinf.appNe t (Tm.actDen Δ τ i ρ g d)))
    else ƛₛ _ _ t ↦ t
  | Σ̶ τ υ, i => if (Σ̶ τ υ).occurs i then ƛₛ ρ g t ↦
      Tm.actDen Δ τ i ρ g (Dinf.fstNe t) ⨾
        Tm.actDen Δ υ i.succ (ρ ∷ Dinf.fstNe t) g (Dinf.sndNe t) ⨾
        Dinf.pair (Tm.actDen Δ τ i ρ g (Dinf.fstNe t))
          (Tm.actDen Δ υ i.succ (ρ ∷ Dinf.fstNe t) g (Dinf.sndNe t))
    else ƛₛ _ _ t ↦ t
  | _, _ => ƛₛ _ _ t ↦ t

public theorem Tm.actDen_of_not_occurs (τ : Tm s m) (h : τ.occurs i = false) (ρ : ValEnv m)
    (g : D∞ →ₛ D∞ →ₛ D∞) (t : D∞) : Tm.actDen Δ τ i ρ g t = t := by
  cases τ with
  | app f a => cases f <;> simp_all
  | _ => simp_all

@[simp]
public theorem Tm.eval_weakenMap (f : Tm s (n + 2)) (ρ : ValEnv n) (d a y : D∞) :
    ⟦ Δ ∣ f.weakenMap ⟧ᵈ (ρ ∷ d ∷ a ∷ y) = ⟦ Δ ∣ f ⟧ᵈ (ρ ∷ a ∷ y) := by
  simp [Tm.weakenMap, Tm.eval_rename, Env.rename_succ_cons]

public theorem Tm.eval_act (τ : Tm s m) (i : Fin m) (θ : Subst m n s) (f : Tm s (n + 2))
    (t : Tm s n) (ρ : ValEnv n) : ⟦ Δ ∣ τ.act i θ f t ⟧ᵈ ρ =
      Tm.actDen Δ τ i (θ.eval Δ ρ) (ƛₛ a y ↦ ⟦ Δ ∣ f ⟧ᵈ (ρ ∷ a ∷ y)) (⟦ Δ ∣ t ⟧ᵈ ρ) := by
  induction τ generalizing n with
  | app g a =>
    cases g with
    | var y => by_cases hy : y = i <;> simp [hy]
    | _ => simp
  | pi τ υ ihτ ihυ => by_cases h : (Π̶ τ υ).occurs i <;> simp_all
  | sigma τ υ ihτ ihυ => by_cases h : (Σ̶ τ υ).occurs i <;> simp_all
  | _ => simp

public theorem Tm.actDen_embed (h : s ≤ s') {Δ : ActionEnv s} {Δ' : ActionEnv s'}
    (hΔ : ∀ c, Δ' (Fin.castLE h c) = Δ c) (t : Tm s m) :
    Tm.actDen Δ' (t.embed h) = Tm.actDen Δ t := by
  induction t with
  | app f a =>
    cases f with
    | var y =>
      funext i
      by_cases hy : y = i <;> simp [hy, Tm.eval_embed h hΔ]
    | _ => simp
  | pi τ υ ihτ ihυ => simp [ihτ, ihυ]
  | sigma τ υ ihτ ihυ => simp [ihτ, ihυ]
  | _ => simp

end

@[expose]
public def Entry.actionTm (E : Entry c) (k : Fin E.arity) : Tm c 4 :=
  (E.body k).act (Fin.last 1) (Subst.pair (# 3) (# 2)) ⸨ # 0 , # 3 # 1 # 0 ⸩ (# 0)

@[expose]
public def Sig.action (Δ : Sig s) (c a : Nat) (k : Fin a) : D∞ →ₛ D∞ →ₛ D∞ →ₛ D∞ :=
  if hc : c < s then
    if ha : a = (Δ ⟨c, hc⟩).arity then
      ƛₛ j r u ↦ ⟦ (fun x : Fin c => Sig.action Δ x.val) ∣ (Δ ⟨c, hc⟩).actionTm (Fin.cast ha k) ⟧ᵈ
        (∅ ∷ Dinf.strictFam c ∷ j ∷ r ∷ u)
    else ƛₛ _ _ u ↦ u
  else ƛₛ _ _ u ↦ u
termination_by c
decreasing_by all_goals exact x.isLt

@[expose]
public def Sig.actions (Δ : Sig s) : ActionEnv k := fun c => Δ.action c.val

public scoped instance {Δ : Sig s} : CoeT (Sig s) Δ (ActionEnv k) := ⟨Δ.actions⟩

@[simp]
public theorem Tm.eval_fam (c : Fin s) (ρ : ValEnv n) :
    ⟦ Δ ∣ ƛ (μ c # 0) ⟧ᵈ ρ = Dinf.strictFam c := by
  simp [Dinf.strictFam, Dinf.seq_of_ne_bot]

public theorem Decl.eval_recursor (Δ : ActionEnv s) (D : Decl s)
    (e : Fin D.arity → Tm s (n + 2)) (ρ : ValEnv n) :
    ⟦ Δ ∣ D.recursor e ⟧ᵈ ρ = Dinf.elimFun (Dinf.methodsTest _ (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ)
      (Dinf.elimFix _ (Δ D.code D.arity) (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ) := by
  have hM : ∀ i x, Dinf.methodsTest _ (fun k => ⟦ Δ ∣ (e k).weakenUnder2 ⟧ᵈ) (ρ ∷ i ∷ x)
      = Dinf.methodsTest _ (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ := fun i x => by
    simp [Dinf.methodsTest, Tm.eval_weakenUnder2]
  have hR : ∀ i x, Dinf.elimFix _ (Δ D.code D.arity) (fun k => ⟦ Δ ∣ (e k).weakenUnder2 ⟧ᵈ)
      (ρ ∷ i ∷ x) = Dinf.elimFix _ (Δ D.code D.arity) (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ :=
    fun i x => Dinf.elimFix_congr fun k a v => by simp [Tm.eval_weakenUnder2]
  simp [Decl.recursor, hM, hR, Dinf.elimFun, Dinf.elimFix_eq _ _ _ _ _ Dinf.ne, Dinf.seq_assoc,
    Dinf.seq_of_ne_bot]

public theorem Dinf.callNe_elimFun (m : D∞) (g : D∞ →ₛ D∞ →ₛ D∞) (a y : D∞) :
    Dinf.callNe (Dinf.elimFun m g) a y = m ⨾ a ⨾ y ⨾ g a y := by
  simp [Dinf.callNe, Dinf.elimFun]
  by_cases hm : m = ⊥
  · simp [hm]
  by_cases ha : a = ⊥
  · simp [ha]
  by_cases hy : y = ⊥
  · simp [hy]
  simp [Dinf.seq_of_ne_bot hm, Dinf.seq_of_ne_bot ha, Dinf.seq_of_ne_bot hy, Dinf.appNe_lam]

public theorem Sig.eval_recursor (Δ : Sig s) (c : Fin s) (e : Fin Δ[c].arity → Tm s (n + 2))
    (ρ : ValEnv n) :
    ⟦ Δ ∣ Δ[c].recursor e ⟧ᵈ ρ = Dinf.elimFun (Dinf.methodsTest _ (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ)
      (Dinf.elimFix _ ((Δ : ActionEnv s) c Δ[c].arity) (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ) :=
  Decl.eval_recursor _ _ e ρ

public theorem Sig.actions_sem (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity) (i r u : D∞) :
    (Δ : ActionEnv k) c (Δ.prefix hk)[c].arity j i r u =
      Tm.actDen Δ ((Δ (Fin.castLE hk c)).body j) 1 (∅ ∷ Dinf.strictFam c ∷ i)
        (Dinf.sectionFn (Dinf.callNe r)) u := by
  have hc := lt_of_lt_of_le c.isLt hk
  have e : (Subst.pair (# 3) (# 2) : Subst 2 4 c).eval (fun x : Fin c => Sig.action Δ x.val)
      (∅ ∷ Dinf.strictFam c ∷ i ∷ r ∷ u) = ∅ ∷ Dinf.strictFam c ∷ i := Env.ext fun x => by
    match x with
    | 0 => rfl
    | 1 => rfl
  simp [Sig.actions, Sig.action, hc, Entry.actionTm,
    show (Δ.prefix hk)[c].arity = (Δ ⟨c, hc⟩).arity from rfl]
  refine (Tm.eval_act ..).trans ?_
  rw [e]
  rfl


end

end Normalization
