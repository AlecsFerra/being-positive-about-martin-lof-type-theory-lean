module

public inductive Tm (s : Nat) : Nat → Type where
| var : Fin n → Tm s n
-- Pi
| pi  : Tm s n → Tm s (n + 1) → Tm s n
| lam : Tm s (n + 1) → Tm s n
| app : Tm s n → Tm s n → Tm s n
-- Sigma
| sigma : Tm s n → Tm s (n + 1) → Tm s n
| pair  : Tm s n → Tm s n → Tm s n
| fst   : Tm s n → Tm s n
| snd   : Tm s n → Tm s n
-- Identity
| id   : Tm s n → Tm s n → Tm s n → Tm s n
| refl : Tm s n
| j    : Tm s n → Tm s n → Tm s n
-- Unit
| top  : Tm s n
| star : Tm s n
| topElim : Tm s n → Tm s n → Tm s n
-- Universe
| u  : Nat → Tm s n
-- Inductive types
| mu   : Fin s → Tm s n → Tm s n
| ctor : Fin s → Nat → Tm s n → Tm s n
| elim : Fin s → (k : Nat) → (Fin k → Tm s (n + 2)) → Tm s n → Tm s n → Tm s n

prefix:max "#" => Tm.var

notation "Π̶" => Tm.pi
notation "ƛ" => Tm.lam
public instance : CoeFun (Tm s n) (fun _ => Tm s n → Tm s n) := ⟨Tm.app⟩

@[app_unexpander Tm.app, expose]
public meta def Tm.unexpandApp : Lean.PrettyPrinter.Unexpander
  | `($_ $f $a) => match f with
    | `($g $as*) => `($g $as* $a)
    | _ => `($f $a)
  | _ => throw ()

notation "Σ̶" => Tm.sigma
notation "⸨" a " , " b "⸩" => Tm.pair a b
notation "pr₁" => Tm.fst
notation "pr₂" => Tm.snd

notation "Id" => Tm.id
notation "refl" => Tm.refl
notation "J" => Tm.j

notation "⊤̶" => Tm.top
notation "⋆" => Tm.star

notation "μ" => Tm.mu

prefix:(max - 1) "𝓤" => Tm.u

@[expose]
public def Ren (n m : Nat) := Fin n → Fin m

@[expose]
public def Ren.id : Ren n n := fun i => i

@[expose]
public def Ren.succ : Ren n (n + 1) := Fin.succ

@[expose]
public def Ren.castSucc : Ren n (n + 1) := Fin.castSucc

@[expose]
public def Ren.elim0 : Ren 0 n := Fin.elim0

@[expose]
public def Ren.comp (r₁ : Ren n m) (r₂ : Ren m k) : Ren n k := fun i => r₂ (r₁ i)

@[expose]
public def Ren.lift (r : Ren n m) : Ren (n + 1) (m + 1) :=
  Fin.cases 0 (fun i => (r i).succ)

@[expose]
public def Ren.liftLast (r : Ren m n) : Ren (m + 1) (n + 1) :=
  Fin.lastCases (Fin.last n) (fun i => (r i).castSucc)

@[simp, expose]
public def Tm.rename (r : Ren n m) : Tm s n → Tm s m
| .top       => .top
| .star      => .star
| .var i     => .var (r i)
| .pi τ υ    => .pi (τ.rename r) (υ.rename r.lift)
| .lam t     => .lam (t.rename r.lift)
| .app t₁ t₂ => .app (t₁.rename r) (t₂.rename r)
| .sigma τ υ => .sigma (τ.rename r) (υ.rename r.lift)
| .pair a b  => .pair (a.rename r) (b.rename r)
| .fst p     => .fst (p.rename r)
| .snd p     => .snd (p.rename r)
| .topElim d t => .topElim (d.rename r) (t.rename r)
| .id τ a b  => .id (τ.rename r) (a.rename r) (b.rename r)
| .refl      => .refl
| .j d p     => .j (d.rename r) (p.rename r)
| .u ℓ       => .u ℓ
| .mu c a    => .mu c (a.rename r)
| .ctor c k t => .ctor c k (t.rename r)
| .elim c k e ix t => .elim c k (fun i => (e i).rename r.lift.lift)
    (ix.rename r) (t.rename r)

@[expose]
public def Tm.weaken : Tm s n → Tm s (n + 1) := Tm.rename Ren.succ
prefix:max "⇡" => Tm.weaken

@[expose]
public def Subst (n m s : Nat) := Fin n → Tm s m

@[expose]
public def Subst.id : Subst n n s := Tm.var

@[expose]
public def Subst.nil : Subst 0 n s := Fin.elim0

@[expose]
public def Subst.ren (r : Ren n m) : Subst n m s := fun i => Tm.var (r i)

@[expose]
public def Subst.extend (σ : Subst n m s) (u : Tm s m) : Subst (n + 1) m s := Fin.cases u σ

@[expose]
public def Subst.snoc (σ : Subst m n s) (F : Tm s n) : Subst (m + 1) n s := Fin.lastCases F σ

@[expose]
public def Subst.weaken (σ : Subst n m s) : Subst n (m + 1) s := fun i => (σ i).weaken

@[expose]
public def Subst.lift (σ : Subst n m s) : Subst (n + 1) (m + 1) s := σ.weaken.extend (Tm.var 0)

@[simp, expose]
public def Tm.subst (σ : Subst n m s) : Tm s n → Tm s m
| .top       => .top
| .star      => .star
| .var i     => σ i
| .pi τ υ    => .pi (τ.subst σ) (υ.subst σ.lift)
| .lam t     => .lam (t.subst σ.lift)
| .app t₁ t₂ => .app (t₁.subst σ) (t₂.subst σ)
| .sigma τ υ => .sigma (τ.subst σ) (υ.subst σ.lift)
| .pair a b  => .pair (a.subst σ) (b.subst σ)
| .fst p     => .fst (p.subst σ)
| .snd p     => .snd (p.subst σ)
| .topElim d t => .topElim (d.subst σ) (t.subst σ)
| .id τ a b  => .id (τ.subst σ) (a.subst σ) (b.subst σ)
| .refl      => .refl
| .j d p     => .j (d.subst σ) (p.subst σ)
| .u ℓ       => .u ℓ
| .mu c a    => .mu c (a.subst σ)
| .ctor c k t => .ctor c k (t.subst σ)
| .elim c k e ix t => .elim c k (fun i => (e i).subst σ.lift.lift)
    (ix.subst σ) (t.subst σ)

@[expose]
public def Subst.comp (σ : Subst n m s) (θ : Subst m k s) : Subst n k s := fun i => (σ i).subst θ

@[expose]
public def Subst.liftLast (σ : Subst m n s) : Subst (m + 1) (n + 1) s :=
  (σ.comp (Subst.ren Ren.castSucc)).snoc (# (Fin.last n))

@[simp, expose]
public def Tm.embed (h : s ≤ s') : Tm s n → Tm s' n
| .top       => .top
| .star      => .star
| .var i     => .var i
| .pi τ υ    => .pi (τ.embed h) (υ.embed h)
| .lam t     => .lam (t.embed h)
| .app t₁ t₂ => .app (t₁.embed h) (t₂.embed h)
| .sigma τ υ => .sigma (τ.embed h) (υ.embed h)
| .pair a b  => .pair (a.embed h) (b.embed h)
| .fst p     => .fst (p.embed h)
| .snd p     => .snd (p.embed h)
| .topElim d t => .topElim (d.embed h) (t.embed h)
| .id τ a b  => .id (τ.embed h) (a.embed h) (b.embed h)
| .refl      => .refl
| .j d p     => .j (d.embed h) (p.embed h)
| .u ℓ       => .u ℓ
| .mu c a    => .mu (Fin.castLE h c) (a.embed h)
| .ctor c k t => .ctor (Fin.castLE h c) k (t.embed h)
| .elim c k e ix t => .elim (Fin.castLE h c) k (fun i => (e i).embed h)
    (ix.embed h) (t.embed h)

@[simp, expose]
public def Subst.embed (h : s ≤ s') (σ : Subst n m s) : Subst n m s' := fun i => (σ i).embed h

@[expose]
public def Subst.single (u : Tm s n) : Subst (n + 1) n s := Subst.extend Subst.id u

@[expose]
public def Tm.subst1 (t : Tm s (n + 1)) (u : Tm s n) : Tm s n :=
  t.subst (Subst.single u)

notation:65 t " [/ " u " ]" => Tm.subst1 t u

@[expose]
public def Subst.head (u : Tm s (n + 1)) : Subst (n + 1) (n + 1) s := (Subst.ren Ren.succ).extend u

notation:65 t " [// " u " ]" => Tm.subst (Subst.head u) t

@[expose]
public def Subst.pair (X j : Tm s n) : Subst 2 n s := (Subst.nil.extend X).extend j

@[simp, expose]
public def Subst.double (j u : Tm s n) : Subst (n + 2) n s := (Subst.extend Subst.id j).extend u

@[expose]
public def Tm.subst2 (t : Tm s (n + 2)) (j u : Tm s n) : Tm s n :=
  t.subst (Subst.double j u)

notation:65 t " [/ " j " , " u " ]" => Tm.subst2 t j u

public abbrev Env (α : Nat → Type υ) (n : Nat) : Type υ :=
  (i : Fin n) → α i.val

public abbrev Env.nil : Env α 0 :=
  fun i => i.elim0

public abbrev Env.cons (ρ : Env α n) (v : α n) : Env α (n + 1) :=
  Fin.lastCases v ρ

public abbrev Env.get (ρ : Env α n) (i : Fin n) : α i.rev := ρ i.rev

notation "∅"  => Env.nil
infixl:67 "∷" => Env.cons

@[simp, expose]
public def Tm.ofClosed (t : Tm s 0) : Tm s n := t.rename Ren.elim0

@[expose]
public def Tm.weakenUnder2 (t : Tm s (n + 2)) : Tm s (n + 4) :=
  t.rename (Ren.succ.comp Ren.succ).lift.lift

@[simp, expose]
public def Fin.anyBool : (k : Nat) → (Fin k → Bool) → Bool
| 0,     _ => false
| k + 1, f => f 0 || Fin.anyBool k (fun c => f c.succ)

@[simp, expose]
public def Fin.sequenceOpt {α : Type u} : (k : Nat) → (Fin k → Option α) → Option (Fin k → α)
| 0,     _ => some Fin.elim0
| k + 1, f =>
    match f 0, Fin.sequenceOpt k (fun c => f c.succ) with
    | some x, some xs => some (Fin.cases x xs)
    | _,      _       => none

@[expose]
public def Ren.liftOpt (f : Fin n → Option (Fin m)) : Fin (n + 1) → Option (Fin (m + 1)) :=
  Fin.cases (some 0) (fun i => (f i).map Fin.succ)

@[expose]
public def Ren.strengthenLast? : Fin (m + 1) → Option (Fin m) :=
  Fin.lastCases none some

@[expose]
public def Ren.strengthenZero? : Fin (m + 1) → Option (Fin m) :=
  Fin.cases none some

@[simp, expose]
public def Tm.unrename? (f : Fin n → Option (Fin m)) : Tm s n → Option (Tm s m)
| .top             => some .top
| .star            => some .star
| .var i           => (f i).map Tm.var
| .pi τ υ          => (τ.unrename? f).bind fun τ' =>
                        (υ.unrename? (Ren.liftOpt f)).map (Tm.pi τ')
| .lam t           => (t.unrename? (Ren.liftOpt f)).map Tm.lam
| .app t₁ t₂       => (t₁.unrename? f).bind fun t₁' => (t₂.unrename? f).map (Tm.app t₁')
| .sigma τ υ       => (τ.unrename? f).bind fun τ' =>
                        (υ.unrename? (Ren.liftOpt f)).map (Tm.sigma τ')
| .pair a b        => (a.unrename? f).bind fun a' => (b.unrename? f).map (Tm.pair a')
| .fst p           => (p.unrename? f).map Tm.fst
| .snd p           => (p.unrename? f).map Tm.snd
| .topElim d t     => (d.unrename? f).bind fun d' => (t.unrename? f).map (Tm.topElim d')
| .id τ a b        => (τ.unrename? f).bind fun τ' => (a.unrename? f).bind fun a' =>
                        (b.unrename? f).map (Tm.id τ' a')
| .refl            => some .refl
| .j d p           => (d.unrename? f).bind fun d' => (p.unrename? f).map (Tm.j d')
| .u ℓ             => some (.u ℓ)
| .mu c a          => (a.unrename? f).map (Tm.mu c)
| .ctor c k t      => (t.unrename? f).map (Tm.ctor c k)
| .elim c k e ix t =>
    (Fin.sequenceOpt k fun j => (e j).unrename? (Ren.liftOpt (Ren.liftOpt f))).bind fun e' =>
      (ix.unrename? f).bind fun ix' => (t.unrename? f).map (Tm.elim c k e' ix')

@[expose]
public def Tm.strengthenLast? : Tm s (m + 1) → Option (Tm s m) :=
  Tm.unrename? Ren.strengthenLast?

@[expose]
public def Tm.strengthenZero? : Tm s (m + 1) → Option (Tm s m) :=
  Tm.unrename? Ren.strengthenZero?

@[simp, expose]
public def Tm.hasVar : Tm s n → Fin n → Bool
| .var x,           i => decide (x = i)
| .pi τ υ,          i => τ.hasVar i || υ.hasVar i.succ
| .lam t,           i => t.hasVar i.succ
| .app f a,         i => f.hasVar i || a.hasVar i
| .sigma τ υ,       i => τ.hasVar i || υ.hasVar i.succ
| .pair a b,        i => a.hasVar i || b.hasVar i
| .fst p,           i => p.hasVar i
| .snd p,           i => p.hasVar i
| .id τ a b,        i => τ.hasVar i || a.hasVar i || b.hasVar i
| .refl,            _ => false
| .j d p,           i => d.hasVar i || p.hasVar i
| .top,             _ => false
| .star,            _ => false
| .topElim d t,     i => d.hasVar i || t.hasVar i
| .u _,             _ => false
| .mu _ a,          i => a.hasVar i
| .ctor _ _ t,      i => t.hasVar i
| .elim _ k e ix t, i =>
    Fin.anyBool k (fun c => (e c).hasVar i.succ.succ) || ix.hasVar i || t.hasVar i
