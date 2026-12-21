module

public inductive Tm (s : Nat) : Nat → Type where
| var : Fin n → Tm s n
-- Pi
| pi  : Tm s n → Tm s (n + 1) → Tm s n
| lam : Tm s n → Tm s (n + 1) → Tm s n
| app : Tm s n → Tm s n → Tm s n
-- Sigma
| sigma : Tm s n → Tm s (n + 1) → Tm s n
| pair  : Tm s (n + 1) → Tm s n → Tm s n → Tm s n
| fst   : Tm s n → Tm s n
| snd   : Tm s n → Tm s n
-- Identity
| id   : Tm s n → Tm s n → Tm s n → Tm s n
| refl : Tm s n → Tm s n → Tm s n
| j    : Tm s (n + 2) → Tm s n → Tm s n → Tm s n
-- Unit
| top  : Tm s n
| star : Tm s n
| topElim : Tm s (n + 1) → Tm s n → Tm s n → Tm s n
-- Universe
| u  : Nat → Tm s n
-- Inductive types
| mu   : Fin s → Tm s n → Tm s n
| ctor : Fin s → Nat → Tm s n → Tm s n → Tm s n
| elim : Fin s → (k : Nat) → Tm s (n + 2) → (Fin k → Tm s (n + 2)) → Tm s n → Tm s n → Tm s n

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
notation "⸨" a " , " b "⸩[" υ "]" => Tm.pair υ a b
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
public def Ren.succ : Ren n (n + 1) := Fin.succ

@[expose]
public def Ren.elim0 : Ren 0 n := Fin.elim0

@[expose]
public def Ren.comp (r₁ : Ren n m) (r₂ : Ren m k) : Ren n k := fun i => r₂ (r₁ i)

@[expose]
public def Ren.lift (r : Ren n m) : Ren (n + 1) (m + 1) :=
  Fin.cases 0 (fun i => (r i).succ)

@[simp, expose]
public def Tm.rename (r : Ren n m) : Tm s n → Tm s m
| .top       => .top
| .star      => .star
| .var i     => .var (r i)
| .pi τ υ    => .pi (τ.rename r) (υ.rename r.lift)
| .lam τ t   => .lam (τ.rename r) (t.rename r.lift)
| .app t₁ t₂ => .app (t₁.rename r) (t₂.rename r)
| .sigma τ υ => .sigma (τ.rename r) (υ.rename r.lift)
| .pair υ a b => .pair (υ.rename r.lift) (a.rename r) (b.rename r)
| .fst p     => .fst (p.rename r)
| .snd p     => .snd (p.rename r)
| .topElim C d t => .topElim (C.rename r.lift) (d.rename r) (t.rename r)
| .id τ a b  => .id (τ.rename r) (a.rename r) (b.rename r)
| .refl τ a  => .refl (τ.rename r) (a.rename r)
| .j C d p   => .j (C.rename r.lift.lift) (d.rename r) (p.rename r)
| .u ℓ       => .u ℓ
| .mu c a    => .mu c (a.rename r)
| .ctor c k ix t => .ctor c k (ix.rename r) (t.rename r)
| .elim c k P e ix t => .elim c k (P.rename r.lift.lift) (fun i => (e i).rename r.lift.lift)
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
public def Subst.weaken (σ : Subst n m s) : Subst n (m + 1) s := fun i => (σ i).weaken

@[expose]
public def Subst.lift (σ : Subst n m s) : Subst (n + 1) (m + 1) s := σ.weaken.extend (Tm.var 0)

@[simp, expose]
public def Tm.subst (σ : Subst n m s) : Tm s n → Tm s m
| .top       => .top
| .star      => .star
| .var i     => σ i
| .pi τ υ    => .pi (τ.subst σ) (υ.subst σ.lift)
| .lam τ t   => .lam (τ.subst σ) (t.subst σ.lift)
| .app t₁ t₂ => .app (t₁.subst σ) (t₂.subst σ)
| .sigma τ υ => .sigma (τ.subst σ) (υ.subst σ.lift)
| .pair υ a b => .pair (υ.subst σ.lift) (a.subst σ) (b.subst σ)
| .fst p     => .fst (p.subst σ)
| .snd p     => .snd (p.subst σ)
| .topElim C d t => .topElim (C.subst σ.lift) (d.subst σ) (t.subst σ)
| .id τ a b  => .id (τ.subst σ) (a.subst σ) (b.subst σ)
| .refl τ a  => .refl (τ.subst σ) (a.subst σ)
| .j C d p   => .j (C.subst σ.lift.lift) (d.subst σ) (p.subst σ)
| .u ℓ       => .u ℓ
| .mu c a    => .mu c (a.subst σ)
| .ctor c k ix t => .ctor c k (ix.subst σ) (t.subst σ)
| .elim c k P e ix t => .elim c k (P.subst σ.lift.lift) (fun i => (e i).subst σ.lift.lift)
    (ix.subst σ) (t.subst σ)

@[expose]
public def Subst.comp (σ : Subst n m s) (θ : Subst m k s) : Subst n k s := fun i => (σ i).subst θ

@[simp, expose]
public def Tm.embed (h : s ≤ s') : Tm s n → Tm s' n
| .top       => .top
| .star      => .star
| .var i     => .var i
| .pi τ υ    => .pi (τ.embed h) (υ.embed h)
| .lam τ t   => .lam (τ.embed h) (t.embed h)
| .app t₁ t₂ => .app (t₁.embed h) (t₂.embed h)
| .sigma τ υ => .sigma (τ.embed h) (υ.embed h)
| .pair υ a b => .pair (υ.embed h) (a.embed h) (b.embed h)
| .fst p     => .fst (p.embed h)
| .snd p     => .snd (p.embed h)
| .topElim C d t => .topElim (C.embed h) (d.embed h) (t.embed h)
| .id τ a b  => .id (τ.embed h) (a.embed h) (b.embed h)
| .refl τ a  => .refl (τ.embed h) (a.embed h)
| .j C d p   => .j (C.embed h) (d.embed h) (p.embed h)
| .u ℓ       => .u ℓ
| .mu c a    => .mu (Fin.castLE h c) (a.embed h)
| .ctor c k ix t => .ctor (Fin.castLE h c) k (ix.embed h) (t.embed h)
| .elim c k P e ix t => .elim (Fin.castLE h c) k (P.embed h) (fun i => (e i).embed h)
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
