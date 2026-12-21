module

public import PositiveTT.Syntax.Syntax

mutual

@[simp, expose]
public def Tm.map : Tm s m → Fin m → Subst m m' s → Tm s m' → Tm s m' → Tm s m'
  | .app # x a, i, θ, r, t => if x = i then ⸨ t , r (a.subst θ) t ⸩ else t
  | Π̶ τ υ, i, θ, r, t =>
      ƛ (υ.map i.succ (θ.weaken.extend (τ.comap i θ.weaken ⇡ r # 0)) ⇡ r
        (⇡ t (τ.comap i θ.weaken ⇡ r # 0)))
  | Σ̶ τ υ, i, θ, r, t =>
      ⸨ τ.map i θ r (pr₁ t) , υ.map i.succ (θ.extend (pr₁ t)) r (pr₂ t) ⸩
  | _, _, _, _, t => t

@[simp, expose]
public def Tm.comap : Tm s m → Fin m → Subst m m' s → Tm s m' → Tm s m' → Tm s m'
  | .app # x _, i, _, _, t => if x = i then pr₁ t else t
  | Π̶ τ υ, i, θ, r, t =>
      ƛ (υ.comap i.succ θ.lift ⇡ r (⇡ t (τ.map i θ.weaken ⇡ r # 0)))
  | Σ̶ τ υ, i, θ, r, t =>
      ⸨ τ.comap i θ r (pr₁ t) , υ.comap i.succ (θ.extend (τ.comap i θ r (pr₁ t))) r (pr₂ t) ⸩
  | _, _, _, _, t => t

end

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
public def Decl.recursor (D : Decl s) (P : Tm s (n + 2)) (e : Fin D.arity → Tm s (n + 2)) :
    Tm s n :=
  ƛ (ƛ (Tm.elim D.code D.arity P.weakenUnder2 (fun k => (e k).weakenUnder2) # 1 # 0))

@[expose]
public def Decl.up (D : Decl s) (k : Fin D.arity) (P : Tm s (n + 2))
    (e : Fin D.arity → Tm s (n + 2)) (j t : Tm s n) : Tm s n :=
  (D.body k).map 1 (Subst.pair (ƛ (μ D.code # 0)) j) (D.recursor P e) t

@[expose]
public def Decl.down (D : Decl s) (k : Fin D.arity) (j t : Tm s n) : Tm s n :=
  (D.body k).comap 1 (Subst.pair (ƛ (μ D.code # 0)) j) ⋆ t

@[expose]
public def Decl.methodTy (D : Decl s) (k : Fin D.arity) (P : Tm s (n + 2)) : Tm s (n + 2) :=
  P.weakenUnder2 [/ # 1 , Tm.ctor D.code k (D.down k # 1 # 0) ]
