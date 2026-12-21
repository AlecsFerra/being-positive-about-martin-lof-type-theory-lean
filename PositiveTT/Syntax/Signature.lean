module

public import PositiveTT.Syntax.Syntax

public inductive Polarity where
  | pos
  | neg
  deriving DecidableEq

notation:max "⁺" => Polarity.pos
notation:max "⁻" => Polarity.neg

@[expose]
public def Polarity.flip : Polarity → Polarity
  | ⁺ => ⁻
  | ⁻ => ⁺

@[simp] public theorem Polarity.flip_pos : Polarity.flip ⁺ = ⁻ := rfl
@[simp] public theorem Polarity.flip_neg : Polarity.flip ⁻ = ⁺ := rfl

@[expose]
public def Polarity.select (p : Polarity) (x y : α) : α :=
  match p with
  | ⁺ => x
  | ⁻ => y

@[simp] public theorem Polarity.select_pos (x y : α) : Polarity.select ⁺ x y = x := rfl
@[simp] public theorem Polarity.select_neg (x y : α) : Polarity.select ⁻ x y = y := rfl

public inductive FamMap (s n : Nat) where
  | id
  | up (r : Tm s n)
  | down
  | comp (g f : FamMap s n)

@[simp, expose]
public def FamMap.apply : FamMap s n → Tm s n → Tm s n → Tm s n
  | .id,       _, u => u
  | .up r,     a, u => ⸨ u , r a u ⸩
  | .down,     _, u => pr₁ u
  | .comp g f, a, u => g.apply a (f.apply a u)

@[simp, expose]
public def FamMap.rename (r : Ren n m) : FamMap s n → FamMap s m
  | .id       => .id
  | .up t     => .up (t.rename r)
  | .down     => .down
  | .comp g f => .comp (g.rename r) (f.rename r)

@[simp, expose]
public def FamMap.weaken : FamMap s n → FamMap s (n + 1)
  | .id       => .id
  | .up t     => .up (⇡ t)
  | .down     => .down
  | .comp g f => .comp g.weaken f.weaken

@[simp, expose]
public def FamMap.subst (σ : Subst n m s) : FamMap s n → FamMap s m
  | .id       => .id
  | .up t     => .up (t.subst σ)
  | .down     => .down
  | .comp g f => .comp (g.subst σ) (f.subst σ)

@[simp, expose]
public def FamMap.embed (h : s ≤ s') : FamMap s n → FamMap s' n
  | .id       => .id
  | .up t     => .up (t.embed h)
  | .down     => .down
  | .comp g f => .comp (g.embed h) (f.embed h)

@[simp, expose]
public def Tm.var? : Tm s n → Option (Fin n)
  | .var x => some x
  | _      => none

@[expose]
public def Tm.actCore : {n : Nat} → Tm s n →
    match n with
    | 0 => Unit
    | m + 1 => {m' : Nat} → Polarity → Subst m m' s → FamMap s m' → Tm s m' → Tm s m'
  | 0, _ => ()
  | m + 1, .app g a => fun p θ f t =>
      match p with
      | ⁺ =>
        match g.var? with
        | some x =>
          if x == Fin.last m then
            match a.strengthenLast? with
            | some a₀ => f.apply (a₀.subst θ) t
            | none => t
          else t
        | none => t
      | ⁻ => t
  | m + 1, Π̶ τ υ => fun p θ f t =>
      if τ.strengthenLast?.isNone || υ.strengthenLast?.isNone then
        ƛ (υ.actCore p θ.lift f.weaken (⇡ t (τ.actCore p.flip θ.weaken f.weaken # 0)))
      else t
  | m + 1, Σ̶ τ υ => fun p θ f t =>
      if τ.strengthenLast?.isNone || υ.strengthenLast?.isNone then
        ⸨ τ.actCore p θ f (pr₁ t) , υ.actCore p (θ.extend (pr₁ t)) f (pr₂ t) ⸩
      else t
  | _ + 1, _ => fun _ _ _ t => t
termination_by structural _ t => t

@[expose]
public def Tm.act (p : Polarity) (B : Tm s (m + 1)) (θ : Subst m m' s)
    (f : FamMap s m') (t : Tm s m') : Tm s m' :=
  B.actCore p θ f t

@[simp]
public theorem Tm.act_app_var (x : Fin (m + 1)) (a : Tm s (m + 1)) (θ : Subst m m' s)
    (f : FamMap s m') (t : Tm s m') :
    ((# x) a).act ⁺ θ f t =
      if x == Fin.last m then
        match a.strengthenLast? with
        | some a₀ => f.apply (a₀.subst θ) t
        | none => t
      else t := by
  simp only [Tm.act, Tm.actCore, Tm.var?]
  cases a.strengthenLast? <;> rfl

@[simp]
public theorem Tm.act_pi (p : Polarity) (τ : Tm s (m + 1)) (υ : Tm s (m + 2)) (θ : Subst m m' s)
    (f : FamMap s m') (t : Tm s m') :
    (Π̶ τ υ).act p θ f t =
      if τ.strengthenLast?.isNone || υ.strengthenLast?.isNone then
        ƛ (υ.act p θ.lift f.weaken (⇡ t (τ.act p.flip θ.weaken f.weaken # 0)))
      else t := rfl

@[simp]
public theorem Tm.act_sigma (p : Polarity) (τ : Tm s (m + 1)) (υ : Tm s (m + 2)) (θ : Subst m m' s)
    (f : FamMap s m') (t : Tm s m') :
    (Σ̶ τ υ).act p θ f t =
      if τ.strengthenLast?.isNone || υ.strengthenLast?.isNone then
        ⸨ τ.act p θ f (pr₁ t) , υ.act p (θ.extend (pr₁ t)) f (pr₂ t) ⸩
      else t := rfl

@[simp, expose]
public def Tm.map (B : Tm s (m + 1)) (θ : Subst m m' s) (r t : Tm s m') : Tm s m' :=
  B.act ⁺ θ (.up r) t

@[simp, expose]
public def Tm.comap (B : Tm s (m + 1)) (θ : Subst m m' s) (t : Tm s m') : Tm s m' :=
  B.act ⁺ θ .down t

public structure Entry (s : Nat) where
  level : Nat
  index : Tm s 0
  arity : Nat
  body  : Fin arity → Tm s 2

@[expose]
public def Entry.actionTm (E : Entry s) (k : Fin E.arity) : Tm s 3 :=
  (E.body k).map (Subst.nil.extend (# 2)) (# 1) (# 0)

public abbrev Sig := Env Entry

@[simp, expose]
public def Sig.prefix (Δ : Sig s) (h : k ≤ s) : Sig k := fun i => Δ (Fin.castLE h i)

public structure Decl (s : Nat) where
  level : Nat
  index : Tm s 0
  arity : Nat
  body  : Fin arity → {n : Nat} → Tm s (n + 2)
  code  : Fin s

@[expose]
public def Sig.decl (Δ : Sig s) (c : Fin s) : Decl s :=
  ⟨(Δ c).level, (Δ c).index.embed (Nat.le_of_lt c.isLt), (Δ c).arity,
    fun k => (((Δ c).body k).embed (Nat.le_of_lt c.isLt)).rename Ren.elim0.lift.lift, c⟩

notation:max Δ:max "[" c "]" => Sig.decl Δ c

@[expose]
public def Decl.indexTy (D : Decl s) : Tm s n := D.index.ofClosed

@[expose]
public def Decl.total (D : Decl s) (P : Tm s (n + 2)) : Tm s n := ƛ (Σ̶ (μ D.code # 0) P)

@[expose]
public def Decl.recursor (D : Decl s) (e : Fin D.arity → Tm s (n + 2)) : Tm s n :=
  ƛ (ƛ (Tm.elim D.code D.arity (fun k => (e k).weakenUnder2) # 1 # 0))

@[expose]
public def Decl.up (D : Decl s) (k : Fin D.arity) (e : Fin D.arity → Tm s (n + 2))
    (j t : Tm s n) : Tm s n :=
  (D.body k).map (Subst.nil.extend j) (D.recursor e) t

@[expose]
public def Decl.down (D : Decl s) (k : Fin D.arity) (j t : Tm s n) : Tm s n :=
  (D.body k).comap (Subst.nil.extend j) t

@[expose]
public def Decl.etaMethods (D : Decl s) (k : Fin D.arity) : Tm s (n + 2) :=
  Tm.ctor D.code k (D.down k # 1 # 0)

@[expose]
public def Decl.methodTy (D : Decl s) (k : Fin D.arity) (P : Tm s (n + 2)) : Tm s (n + 2) :=
  P.weakenUnder2 [/ # 1 , D.etaMethods k ]
