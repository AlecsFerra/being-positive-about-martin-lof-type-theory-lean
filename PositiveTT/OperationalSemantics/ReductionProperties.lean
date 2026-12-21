module

public import PositiveTT.OperationalSemantics.Reduction
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Basic
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Syntax.SignatureProperties

@[simp]
public theorem Steps.refl (t : Tm s n) : Δ ⊢ t ⟶* t := Relation.ReflTransGen.refl

public theorem Steps.trans (h : Δ ⊢ t ⟶* u) (h' : Δ ⊢ u ⟶* v) :
    Δ ⊢ t ⟶* v := Relation.ReflTransGen.trans h h'

public theorem Step.steps (h : Δ ⊢ t ⟶ u) : Δ ⊢ t ⟶* u :=
  Relation.ReflTransGen.single h

public theorem Steps.congr {f : Tm s n → Tm s m}
    (hf : ∀ a b, Δ ⊢ a ⟶ b → Δ ⊢ f a ⟶ f b) {a b : Tm s n} (h : Δ ⊢ a ⟶* b) :
    Δ ⊢ f a ⟶* f b :=
  h.lift f hf

theorem Steps.congr₂ {F : Tm s n → Tm s m → Tm s k}
    (h₁ : ∀ {a a' b}, Δ ⊢ a ⟶ a' → Δ ⊢ F a b ⟶ F a' b)
    (h₂ : ∀ {a b b'}, Δ ⊢ b ⟶ b' → Δ ⊢ F a b ⟶ F a b')
    (ha : Δ ⊢ a ⟶* a') (hb : Δ ⊢ b ⟶* b') :
    Δ ⊢ F a b ⟶* F a' b' := by
  refine (Steps.congr (fun _ _ => h₁) ha).trans ?_
  exact Steps.congr (fun _ _ => h₂) hb

theorem Steps.congr₃ {F : Tm s n → Tm s m → Tm s k → Tm s l}
    (h₁ : ∀ {a a' b c}, Δ ⊢ a ⟶ a' → Δ ⊢ F a b c ⟶ F a' b c)
    (h₂ : ∀ {a b b' c}, Δ ⊢ b ⟶ b' → Δ ⊢ F a b c ⟶ F a b' c)
    (h₃ : ∀ {a b c c'}, Δ ⊢ c ⟶ c' → Δ ⊢ F a b c ⟶ F a b c')
    (ha : Δ ⊢ a ⟶* a') (hb : Δ ⊢ b ⟶* b') (hc : Δ ⊢ c ⟶* c') : Δ ⊢ F a b c ⟶* F a' b' c' := by
  refine (Steps.congr₂ (F := fun a b => F a b c) h₁ h₂ ha hb).trans ?_
  exact Steps.congr (fun _ _ => h₃) hc

public theorem Steps.head_cases (h : Δ ⊢ t ⟶* u) :
    t = u ∨ ∃ t', Δ ⊢ t ⟶ t' ∧ Δ ⊢ t' ⟶* u :=
  Relation.ReflTransGen.cases_head h

@[simp]
theorem Sig.elimArg_subst (Δ : Sig s) (c : Fin s) (a : Nat) (k : Fin a) (P : Tm s (n + 2))
    (e : Fin a → Tm s (n + 2)) (j u : Tm s n) (σ : Subst n m s) :
    (Δ.elimArg c a k P e j u).subst σ = Δ.elimArg c a k (P.subst σ.lift.lift)
      (fun i => (e i).subst σ.lift.lift) (j.subst σ) (u.subst σ) := by
  by_cases h : a = Δ[c].arity <;> simp [Sig.elimArg, h]

theorem Tm.subst_update (e : Fin a → Tm s n) (κ : Fin a) (u : Tm s n) (σ : Subst n m s) :
    (fun i => (Function.update e κ u i).subst σ)
      = Function.update (fun i => (e i).subst σ) κ (u.subst σ) := by
  funext i; by_cases hi : i = κ <;> simp [hi]

public theorem Step.subst {t t' : Tm s n} (h : Δ ⊢ t ⟶ t') (σ : Subst n m s) :
    Δ ⊢ t.subst σ ⟶ t'.subst σ := by
  induction h generalizing m
  all_goals try constructor <;> simp_all
  case appLam =>
    simpa [Tm.subst1_subst] using Step.appLam _ _ _
  case elimCtor k P e j u =>
    simpa using Step.elimCtor _ _ _ _ _
  case elimMethod κ _ ih =>
    simpa [Tm.subst, Tm.subst_update] using Step.elimMethod _ (ih σ.lift.lift)

public theorem Steps.subst {Δ : Sig s} {t t' : Tm s n} (h : Δ ⊢ t ⟶* t') (σ : Subst n m s) :
    Δ ⊢ t.subst σ ⟶* t'.subst σ :=
  Steps.congr (fun _ _ h => h.subst σ) h

public theorem Steps.rename {Δ : Sig s} {t t' : Tm s n} (h : Δ ⊢ t ⟶* t') (r : Ren n m) :
    Δ ⊢ t.rename r ⟶* t'.rename r := by
  simpa [Tm.rename_eq_subst] using h.subst (Subst.ren r)

public theorem Steps.pointwise {f : (Fin a → Tm s n) → Tm s m}
    (hf : ∀ e κ u, Δ ⊢ e κ ⟶ u → Δ ⊢ f e ⟶ f (Function.update e κ u))
    (h : ∀ κ, Δ ⊢ e κ ⟶* e' κ) : Δ ⊢ f e ⟶* f e' := by
  induction a with
  | zero =>
    obtain rfl : e = e' := Subsingleton.elim _ _
    exact Steps.refl _
  | succ a ih =>
    rw [← Fin.cons_self_tail e, ← Fin.cons_self_tail e']
    refine Steps.trans (u := f (Fin.cons (e' 0) (Fin.tail e))) ?_ ?_
    · refine Steps.congr (f := fun x => f (Fin.cons x (Fin.tail e))) (fun x y hs => ?_) (h 0)
      simpa [Fin.update_cons_zero] using hf (Fin.cons x (Fin.tail e)) 0 y (by simpa using hs)
    · refine ih (f := fun tl => f (Fin.cons (e' 0) tl)) (fun tl κ u hs => ?_) fun κ => h κ.succ
      simpa [Fin.cons_update] using hf (Fin.cons (e' 0) tl) κ.succ u (by simpa using hs)

public theorem Steps.subst_pointwise {Δ : Sig s} (t : Tm s n) :
    ∀ {m} {σ σ' : Subst n m s}, (∀ i, Δ ⊢ σ i ⟶* σ' i) → Δ ⊢ t.subst σ ⟶* t.subst σ' := by
  have lift : ∀ {n m} {σ σ' : Subst n m s}, (∀ i, Δ ⊢ σ i ⟶* σ' i) →
      ∀ i, Δ ⊢ σ.lift i ⟶* σ'.lift i := by
    intro n m σ σ' h i
    induction i using Fin.cases with
    | zero => exact Steps.refl _
    | succ i => simpa [Subst.lift_succ, Tm.weaken] using (h i).rename Ren.succ
  induction t <;> intro m σ σ' h <;> simp [Tm.subst, Steps.refl]
  all_goals try
    apply Steps.congr₃ <;> intros <;> solve_by_elim [lift]
  all_goals try
    apply Steps.congr₂ <;> intros <;> solve_by_elim [lift]
  all_goals try
    apply Steps.congr  <;> intros <;> solve_by_elim [lift]
  case var i => exact h i
  case elim c a P e j t ihP ihe ihj iht =>
    refine (Steps.congr (f := fun P => Tm.elim c a P _ _ _) (fun _ _ hs => Step.elimMotive hs)
      (ihP (lift (lift h)))).trans ?_
    refine (Steps.pointwise (e' := ?_) (fun _ κ _ => Step.elimMethod κ) ?_).trans ?_
    · exact fun i => (e i).subst σ'.lift.lift
    · exact fun κ => ihe κ (lift (lift h))
    · apply Steps.congr₂ <;> intros <;> solve_by_elim [lift]

public theorem SN.step (h : SN Δ t) (hs : Δ ⊢ t ⟶ t') : SN Δ t' :=
  h.inv hs

public theorem SN.steps (h : SN Δ t) (hs : Δ ⊢ t ⟶* t') :
    SN Δ t' := by
  induction hs with
  | «refl» => exact h
  | tail _ hs ih => exact ih.step hs

public theorem SN.intro (h : ∀ t', Δ ⊢ t ⟶ t' → SN Δ t') : SN Δ t :=
  Acc.intro t h

public theorem SN.of_congr {f : Tm s n → Tm s m}
    (hf : ∀ a b, Δ ⊢ a ⟶ b → Δ ⊢ f a ⟶ f b) (h : SN Δ (f a)) : SN Δ a := by
  generalize hu : f a = u at h
  induction h generalizing a with
  | intro u _ ih =>
    subst hu
    refine SN.intro fun a' hs => ?_
    exact ih _ (hf _ _ hs) rfl

public theorem SN.of_subst {Δ : Sig s} {t : Tm s n} {σ : Subst n m s} (h : SN Δ (t.subst σ)) :
    SN Δ t :=
  SN.of_congr (fun _ _ hs => hs.subst σ) h

public theorem SN.induction₂ {P : Tm s n → Tm s m → Prop}
    (h : ∀ a b, SN Δ a → SN Δ b → (∀ a', Δ ⊢ a ⟶ a' → P a' b) → (∀ b', Δ ⊢ b ⟶ b' → P a b') →
      P a b) (ha : SN Δ a) (hb : SN Δ b) : P a b := by
  induction ha generalizing b with
  | intro a ha iha =>
    induction hb with
    | intro b hb ihb =>
      refine h a b (Acc.intro a ha) (Acc.intro b hb) (fun a' h' => ?_) ihb
      exact iha a' h' (hb := Acc.intro b hb)

public theorem SN.induction₃ {P : Tm s n → Tm s m → Tm s k → Prop}
    (h : ∀ a b c, SN Δ a → SN Δ b → SN Δ c → (∀ a', Δ ⊢ a ⟶ a' → P a' b c) →
      (∀ b', Δ ⊢ b ⟶ b' → P a b' c) → (∀ c', Δ ⊢ c ⟶ c' → P a b c') → P a b c)
    (ha : SN Δ a) (hb : SN Δ b) (hc : SN Δ c) : P a b c := by
  induction ha generalizing b c with
  | intro a ha iha =>
    refine SN.induction₂ (fun b c hb hc ihb ihc => ?_) hb hc
    refine h a b c (Acc.intro a ha) hb hc (fun a' h' => ?_) ihb ihc
    exact iha a' h' hb hc

theorem FamilyStep.acc_cons {Δ : Sig s} {x : Tm s n} {tl : Fin a → Tm s n} (hx : SN Δ x)
    (htl : Acc (FamilyStep Δ) tl) : Acc (FamilyStep Δ) (Fin.cons x tl : Fin (a + 1) → Tm s n) := by
  induction hx generalizing tl with
  | intro x hx ihx =>
    induction htl with
    | intro tl htl ihtl =>
      refine Acc.intro _ fun e' ⟨κ, u, hs, he⟩ => ?_
      subst he
      induction κ using Fin.cases with
      | zero =>
        rw [Fin.update_cons_zero]
        exact ihx u hs (Acc.intro tl htl)
      | succ κ =>
        rw [← Fin.cons_update]
        exact ihtl _ ⟨κ, u, by simpa using hs, rfl⟩

public theorem FamilyStep.acc {e : Fin a → Tm s n} (h : ∀ κ, SN Δ (e κ)) :
    Acc (FamilyStep Δ) e := by
  induction a with
  | zero =>
    refine Acc.intro e fun _ ⟨κ, _⟩ => ?_
    exact κ.elim0
  | succ a ih =>
    rw [← Fin.cons_self_tail e]
    exact FamilyStep.acc_cons (h 0) (ih fun κ => h κ.succ)

theorem Steps.inv₁ {F : Tm s n → Tm s m}
    (hF : ∀ {a u}, Δ ⊢ F a ⟶ u → ∃ a', Δ ⊢ a ⟶ a' ∧ u = F a') {a : Tm s n} {u : Tm s m}
    (h : Δ ⊢ F a ⟶* u) : ∃ a', u = F a' ∧ Δ ⊢ a ⟶* a' := by
  induction h with
  | «refl» => exact ⟨a, rfl, Steps.refl _⟩
  | tail _ hs ih =>
    obtain ⟨a', rfl, h₁⟩ := ih
    obtain ⟨_, h, rfl⟩ := hF hs
    exact ⟨_, rfl, by solve_by_elim [Relation.ReflTransGen.tail]⟩

theorem Steps.inv₂ {F : Tm s n → Tm s m → Tm s k}
    (hF : ∀ {a b u}, Δ ⊢ F a b ⟶ u →
      (∃ a', Δ ⊢ a ⟶ a' ∧ u = F a' b) ∨ (∃ b', Δ ⊢ b ⟶ b' ∧ u = F a b'))
    (h : Δ ⊢ F a b ⟶* u) :
    ∃ a' b', u = F a' b' ∧ Δ ⊢ a ⟶* a' ∧ Δ ⊢ b ⟶* b' := by
  induction h with
  | «refl» => exact ⟨a, b, rfl, Steps.refl _, Steps.refl _⟩
  | tail _ hs ih =>
    obtain ⟨a', b', rfl, h₁, h₂⟩ := ih
    rcases hF hs with ⟨_, h, rfl⟩ | ⟨_, h, rfl⟩
    all_goals
      refine ⟨_, _, rfl, ?_, ?_⟩ <;> solve_by_elim [Relation.ReflTransGen.tail]

theorem Steps.inv₃ {F : Tm s n → Tm s m → Tm s k → Tm s l}
    (hF : ∀ {a b c u}, Δ ⊢ F a b c ⟶ u →
      (∃ a', Δ ⊢ a ⟶ a' ∧ u = F a' b c) ∨ (∃ b', Δ ⊢ b ⟶ b' ∧ u = F a b' c) ∨
        (∃ c', Δ ⊢ c ⟶ c' ∧ u = F a b c'))
    (h : Δ ⊢ F a b c ⟶* u) :
    ∃ a' b' c', u = F a' b' c' ∧ Δ ⊢ a ⟶* a' ∧ Δ ⊢ b ⟶* b' ∧ Δ ⊢ c ⟶* c' := by
  induction h with
  | «refl» => exact ⟨a, b, c, rfl, Steps.refl _, Steps.refl _, Steps.refl _⟩
  | tail _ hs ih =>
    obtain ⟨a', b', c', rfl, h₁, h₂, h₃⟩ := ih
    rcases hF hs with ⟨_, h, rfl⟩ | ⟨_, h, rfl⟩ | ⟨_, h, rfl⟩
    all_goals
      refine ⟨_, _, _, rfl, ?_, ?_, ?_⟩ <;> solve_by_elim [Relation.ReflTransGen.tail]

theorem SN.of₁ {F : Tm s n → Tm s m}
    (hF : ∀ {a u}, Δ ⊢ F a ⟶ u → ∃ a', Δ ⊢ a ⟶ a' ∧ u = F a') (ha : SN Δ a) :
    SN Δ (F a) := by
  induction ha with
  | intro a _ ih =>
    refine SN.intro fun _ hs => ?_
    obtain ⟨a', h, rfl⟩ := hF hs
    exact ih _ h

theorem SN.of₂ {F : Tm s n → Tm s m → Tm s k}
    (hF : ∀ {a b u}, Δ ⊢ F a b ⟶ u →
      (∃ a', Δ ⊢ a ⟶ a' ∧ u = F a' b) ∨ (∃ b', Δ ⊢ b ⟶ b' ∧ u = F a b'))
    (ha : SN Δ a) (hb : SN Δ b) : SN Δ (F a b) := by
  refine SN.induction₂ (fun _ _ _ _ ih₁ ih₂ => SN.intro fun _ hs => ?_) ha hb
  rcases hF hs with ⟨_, h, rfl⟩ | ⟨_, h, rfl⟩ <;> solve_by_elim

theorem SN.of₃ {F : Tm s n → Tm s m → Tm s k → Tm s l}
    (hF : ∀ {a b c u}, Δ ⊢ F a b c ⟶ u →
      (∃ a', Δ ⊢ a ⟶ a' ∧ u = F a' b c) ∨ (∃ b', Δ ⊢ b ⟶ b' ∧ u = F a b' c) ∨
        (∃ c', Δ ⊢ c ⟶ c' ∧ u = F a b c'))
    (ha : SN Δ a) (hb : SN Δ b) (hc : SN Δ c) : SN Δ (F a b c) := by
  refine SN.induction₃ (fun _ _ _ _ _ _ ih₁ ih₂ ih₃ => SN.intro fun _ hs => ?_) ha hb hc
  rcases hF hs with ⟨_, h, rfl⟩ | ⟨_, h, rfl⟩ | ⟨_, h, rfl⟩ <;> solve_by_elim

meta partial def Tm.primeVar (x : Lean.Syntax) (x' : Lean.Syntax) : Lean.Syntax → Lean.Syntax
  | stx@(.ident _ _ v _) => if v == x.getId then x' else stx
  | .node i k as => .node i k (as.map (Tm.primeVar x x'))
  | stx => stx

syntax "intro_inversion " ident " [" ident,* "] " term : command

macro_rules
  | `(intro_inversion $n:ident [$xs:ident,*] $t) => do
    let xs := xs.getElems
    let prime (x : Lean.Ident) : Lean.Ident := Lean.mkIdent (.mkSimple (x.getId.toString ++ "'"))
    let hyp (x : Lean.Ident) : Lean.Ident := Lean.mkIdent (.mkSimple ("h" ++ x.getId.toString))
    let primedAt (i : Nat) : Lean.Term := ⟨Tm.primeVar xs[i]! (prime xs[i]!) t.raw⟩
    let all : Lean.Term := ⟨xs.foldl (fun (r : Lean.Syntax) (x : Lean.Ident) => Tm.primeVar x (prime x) r) t.raw⟩
    let stepInv := Lean.mkIdent (`Step ++ .mkSimple (n.getId.toString ++ "_inv"))
    let stepsInv := Lean.mkIdent (`Steps ++ .mkSimple (n.getId.toString ++ "_inv"))
    let sn := Lean.mkIdent (`SN ++ n.getId)
    let Δ := Lean.mkIdent `Δ
    let u := Lean.mkIdent `u
    match xs with
    | #[x] =>
      `(theorem $stepInv:ident (h : $Δ ⊢ $t ⟶ $u) : ∃ $(prime x):ident, $Δ ⊢ $x ⟶ $(prime x) ∧ $u = $all := by
          cases h; simp_all
        public theorem $stepsInv:ident (h : $Δ ⊢ $t ⟶* $u) : ∃ $(prime x):ident, $u = $all ∧ $Δ ⊢ $x ⟶* $(prime x) :=
          Steps.inv₁ $stepInv h
        public theorem $sn:ident ($(hyp x) : SN $Δ $x) : SN $Δ $t := SN.of₁ $stepInv $(hyp x))
    | #[x, y] =>
      `(theorem $stepInv:ident (h : $Δ ⊢ $t ⟶ $u) :
            (∃ $(prime x):ident, $Δ ⊢ $x ⟶ $(prime x) ∧ $u = $(primedAt 0)) ∨
              (∃ $(prime y):ident, $Δ ⊢ $y ⟶ $(prime y) ∧ $u = $(primedAt 1)) := by
          cases h <;> simp_all
        public theorem $stepsInv:ident (h : $Δ ⊢ $t ⟶* $u) :
            ∃ $(prime x):ident $(prime y):ident, $u = $all ∧ $Δ ⊢ $x ⟶* $(prime x) ∧ $Δ ⊢ $y ⟶* $(prime y) :=
          Steps.inv₂ $stepInv h
        public theorem $sn:ident ($(hyp x) : SN $Δ $x) ($(hyp y) : SN $Δ $y) : SN $Δ $t :=
          SN.of₂ $stepInv $(hyp x) $(hyp y))
    | #[x, y, z] =>
      `(theorem $stepInv:ident (h : $Δ ⊢ $t ⟶ $u) :
            (∃ $(prime x):ident, $Δ ⊢ $x ⟶ $(prime x) ∧ $u = $(primedAt 0)) ∨
              (∃ $(prime y):ident, $Δ ⊢ $y ⟶ $(prime y) ∧ $u = $(primedAt 1)) ∨
              (∃ $(prime z):ident, $Δ ⊢ $z ⟶ $(prime z) ∧ $u = $(primedAt 2)) := by
          cases h <;> simp_all
        public theorem $stepsInv:ident (h : $Δ ⊢ $t ⟶* $u) :
            ∃ $(prime x):ident $(prime y):ident $(prime z):ident, $u = $all ∧ $Δ ⊢ $x ⟶* $(prime x) ∧
              $Δ ⊢ $y ⟶* $(prime y) ∧ $Δ ⊢ $z ⟶* $(prime z) := Steps.inv₃ $stepInv h
        public theorem $sn:ident ($(hyp x) : SN $Δ $x) ($(hyp y) : SN $Δ $y) ($(hyp z) : SN $Δ $z) :
            SN $Δ $t := SN.of₃ $stepInv $(hyp x) $(hyp y) $(hyp z))
    | _ => Lean.Macro.throwUnsupported

intro_inversion lam [τ, b] ƛ τ b
intro_inversion pi [τ, υ] Π̶ τ υ
intro_inversion sigma [τ, υ] Σ̶ τ υ
intro_inversion pair [υ, a, b] ⸨ a , b ⸩[ υ ]
intro_inversion mu [a] μ c a
intro_inversion ctor [i, a] Tm.ctor c k i a
intro_inversion id [τ, a, b] Id τ a b
intro_inversion idRefl [τ, a] refl τ a

public theorem Steps.eq_of_stuck (ht : Δ ⊢ t ↛) (h : Δ ⊢ t ⟶* u) :
    u = t := by
  rcases Steps.head_cases h with rfl | ⟨_, hs, -⟩
  · rfl
  · exact absurd hs (ht _)

public theorem SN.of_stuck (ht : Δ ⊢ t ↛) : SN Δ t :=
  SN.intro fun u hs => absurd hs (ht u)

public theorem SN.weak_norm (h : SN Δ t) :
    ∃ u, Δ ⊢ t ⟶* u ∧ Δ ⊢ u ↛ := by
  induction h with
  | intro t _ ih =>
    by_cases ht : Δ ⊢ t ↛
    · exact ⟨t, Steps.refl t, ht⟩
    · obtain ⟨t', hs⟩ : ∃ t', Δ ⊢ t ⟶ t' := by simpa [Stuck] using ht
      obtain ⟨u, hu, hst⟩ := ih t' hs
      exact ⟨u, .head hs hu, hst⟩

public theorem SN.no_infinite {t : Tm s n} (h : SN Δ t) :
    ¬ ∃ f : ℕ → Tm s n, f 0 = t ∧ ∀ i, Δ ⊢ f i ⟶ f (i + 1) := by
  induction h with
  | intro t _ ih =>
    rintro ⟨f, rfl, hf⟩
    refine ih (f 1) (hf 0) ⟨fun i => f (i + 1), rfl, fun i => ?_⟩
    exact hf (i + 1)

public theorem SN.exists_normal (h : SN Δ t) :
    ∃ u, (Δ ⊢ t ⟶* u) ∧ ∀ v, ¬ Δ ⊢ u ⟶ v := by
  induction h with
  | intro t _ ih =>
    by_cases hs : ∃ v, Δ ⊢ t ⟶ v
    · obtain ⟨v, hv⟩ := hs
      obtain ⟨u, hu, hn⟩ := ih v hv
      exact ⟨u, Relation.ReflTransGen.head hv hu, hn⟩
    · exact ⟨t, Relation.ReflTransGen.refl, fun v hv => hs ⟨v, hv⟩⟩
