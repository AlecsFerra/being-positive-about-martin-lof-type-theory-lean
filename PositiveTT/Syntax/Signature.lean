module

public import PositiveTT.Syntax.Syntax

@[simp, expose]
public def Tm.occurs : Tm s n → Fin n → Bool
| # x,          i => x = i
| Π̶ τ υ,        i => τ.occurs i || υ.occurs i.succ
| ƛ t,          i => t.occurs i.succ
| .app f a,     i => f.occurs i || a.occurs i
| Σ̶ τ υ,        i => τ.occurs i || υ.occurs i.succ
| ⸨ a , b ⸩,    i => a.occurs i || b.occurs i
| pr₁ p,        i => p.occurs i
| pr₂ p,        i => p.occurs i
| Id τ a b,     i => τ.occurs i || a.occurs i || b.occurs i
| J d p,        i => d.occurs i || p.occurs i
| .topElim d t, i => d.occurs i || t.occurs i
| μ _ a,        i => a.occurs i
| .ctor _ _ t,  i => t.occurs i
| .elim _ _ e ix t, i => decide (∃ k, (e k).occurs i.succ.succ) || ix.occurs i || t.occurs i
| _,            _ => false

@[expose]
public def Subst.inst (ρ : Subst n m s) (F : Tm s m) : Subst (n + 1) m s :=
  fun x => Fin.lastCases (motive := fun _ => Tm s m) F ρ x

@[expose]
public def Tm.weakenMap (f : Tm s (n + 2)) : Tm s (n + 3) := f.rename Ren.succ.lift.lift

@[simp, expose]
public def Tm.act : Tm s m → Fin m → Subst m n s → Tm s (n + 2) → Tm s n → Tm s n
| .app # x a, i, θ, f, t => if x = i then f [/ a.subst θ , t ] else t
| Π̶ τ υ, i, θ, f, t =>
    if (Π̶ τ υ).occurs i then
      ƛ (υ.act i.succ θ.lift f.weakenMap (⇡ t (τ.act i θ.weaken f.weakenMap # 0)))
    else t
| Σ̶ τ υ, i, θ, f, t =>
    if (Σ̶ τ υ).occurs i then ⸨ τ.act i θ f (pr₁ t) , υ.act i.succ (θ.extend (pr₁ t)) f (pr₂ t) ⸩
    else t
| _, _, _, _, t => t

public structure Entry (s : Nat) where
  level : Nat
  index : Tm s 0
  arity : Nat
  body  : Fin arity → Tm s 2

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
public def Decl.map (D : Decl s) (k : Fin D.arity) (e : Fin D.arity → Tm s (n + 2))
    (j t : Tm s n) : Tm s n :=
  (D.body k).act (Fin.last 1) (Subst.pair (ƛ (μ D.code # 0)) j)
    ⸨ # 0 , ⇡ ⇡ (D.recursor e) # 1 # 0 ⸩ t

@[expose]
public def Decl.comap (D : Decl s) (k : Fin D.arity) (j t : Tm s n) : Tm s n :=
  (D.body k).act (Fin.last 1) (Subst.pair (ƛ (μ D.code # 0)) j) (pr₁ # 0) t

@[expose]
public def Decl.etaMethods (D : Decl s) : Fin D.arity → Tm s (n + 2) :=
  fun k => Tm.ctor D.code k (D.comap k # 1 # 0)

@[expose]
public def Decl.methodTy (D : Decl s) (k : Fin D.arity) (P : Tm s (n + 2)) : Tm s (n + 2) :=
  P.weakenUnder2 [/ # 1 , Tm.ctor D.code k (D.comap k # 1 # 0) ]
