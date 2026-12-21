module

public import PositiveTT.Syntax.Signature
public import Mathlib.Logic.Relation
public import Mathlib.Logic.Function.Basic

@[expose]
public def Sig.elimArg (Δ : Sig s) (c : Fin s) (a : Nat) (k : Fin a) (P : Tm s (n + 2))
    (e : Fin a → Tm s (n + 2)) (j u : Tm s n) : Tm s n :=
  if h : a = Δ[c].arity then Δ[c].up (Fin.cast h k) P (fun i => e (Fin.cast h.symm i)) j u else u

section

set_option hygiene false

notation:40 Δ:41 "⊢" t:41 "⟶" u:41 => Step Δ t u

public inductive Step (Δ : Sig s) : Tm s n → Tm s n → Prop where
  | appLam (b : Tm s (n + 1)) (a : Tm s n) : Δ ⊢ Tm.app (ƛ b) a ⟶ b [/ a ]
  | fstPair (a b : Tm s n) : Δ ⊢ pr₁ ⸨ a , b ⸩ ⟶ a
  | sndPair (a b : Tm s n) : Δ ⊢ pr₂ ⸨ a , b ⸩ ⟶ b
  | jRefl (C : Tm s (n + 2)) (d : Tm s n) : Δ ⊢ J C d refl ⟶ d
  | topElimStar (C : Tm s (n + 1)) (d : Tm s n) : Δ ⊢ Tm.topElim C d ⋆ ⟶ d
  | elimCtor (k : Fin a) (P : Tm s (n + 2)) (e : Fin a → Tm s (n + 2)) (j u : Tm s n) :
      Δ ⊢ Tm.elim c a P e j (Tm.ctor c₂ k u) ⟶ e k [/ j , Δ.elimArg c a k P e j u ]
  | piDom : Δ ⊢ τ ⟶ τ' → Δ ⊢ Π̶ τ υ ⟶ Π̶ τ' υ
  | piCod : Δ ⊢ υ ⟶ υ' → Δ ⊢ Π̶ τ υ ⟶ Π̶ τ υ'
  | lamBody : Δ ⊢ b ⟶ b' → Δ ⊢ ƛ b ⟶ ƛ b'
  | appFun : Δ ⊢ f ⟶ f' → Δ ⊢ Tm.app f a ⟶ Tm.app f' a
  | appArg : Δ ⊢ a ⟶ a' → Δ ⊢ Tm.app f a ⟶ Tm.app f a'
  | sigmaDom : Δ ⊢ τ ⟶ τ' → Δ ⊢ Σ̶ τ υ ⟶ Σ̶ τ' υ
  | sigmaCod : Δ ⊢ υ ⟶ υ' → Δ ⊢ Σ̶ τ υ ⟶ Σ̶ τ υ'
  | pairFst : Δ ⊢ a ⟶ a' → Δ ⊢ ⸨ a , b ⸩ ⟶ ⸨ a' , b ⸩
  | pairSnd : Δ ⊢ b ⟶ b' → Δ ⊢ ⸨ a , b ⸩ ⟶ ⸨ a , b' ⸩
  | fst : Δ ⊢ p ⟶ p' → Δ ⊢ pr₁ p ⟶ pr₁ p'
  | snd : Δ ⊢ p ⟶ p' → Δ ⊢ pr₂ p ⟶ pr₂ p'
  | idType : Δ ⊢ τ ⟶ τ' → Δ ⊢ Id τ a b ⟶ Id τ' a b
  | idLeft : Δ ⊢ a ⟶ a' → Δ ⊢ Id τ a b ⟶ Id τ a' b
  | idRight : Δ ⊢ b ⟶ b' → Δ ⊢ Id τ a b ⟶ Id τ a b'
  | jMotive : Δ ⊢ C ⟶ C' → Δ ⊢ J C d p ⟶ J C' d p
  | jBase : Δ ⊢ d ⟶ d' → Δ ⊢ J C d p ⟶ J C d' p
  | jPath : Δ ⊢ p ⟶ p' → Δ ⊢ J C d p ⟶ J C d p'
  | topElimMotive : Δ ⊢ C ⟶ C' → Δ ⊢ Tm.topElim C d t ⟶ Tm.topElim C' d t
  | topElimBase : Δ ⊢ d ⟶ d' → Δ ⊢ Tm.topElim C d t ⟶ Tm.topElim C d' t
  | topElimTarget : Δ ⊢ t ⟶ t' → Δ ⊢ Tm.topElim C d t ⟶ Tm.topElim C d t'
  | mu : Δ ⊢ a ⟶ a' → Δ ⊢ μ c a ⟶ μ c a'
  | ctor : Δ ⊢ u ⟶ u' → Δ ⊢ Tm.ctor c k u ⟶ Tm.ctor c k u'
  | elimMotive : Δ ⊢ P ⟶ P' → Δ ⊢ Tm.elim c a P e j t ⟶ Tm.elim c a P' e j t
  | elimMethod (κ : Fin a) : Δ ⊢ e κ ⟶ u →
      Δ ⊢ Tm.elim c a P e j t ⟶ Tm.elim c a P (Function.update e κ u) j t
  | elimIndex : Δ ⊢ j ⟶ j' → Δ ⊢ Tm.elim c a P e j t ⟶ Tm.elim c a P e j' t
  | elimTarget : Δ ⊢ t ⟶ t' → Δ ⊢ Tm.elim c a P e j t ⟶ Tm.elim c a P e j t'
end

public abbrev Steps (Δ : Sig s) : Tm s n → Tm s n → Prop
  := Relation.ReflTransGen (Step Δ)

notation:40 Δ:41 "⊢" t:41 "⟶*" u:41 => Steps Δ t u

@[expose]
public def Stuck (Δ : Sig s) (t : Tm s n) : Prop := ∀ u, ¬ Δ ⊢ t ⟶ u

notation:40 Δ:41 "⊢" t:41 "↛" => Stuck Δ t


@[expose]
public def SN (Δ : Sig s) (t : Tm s n) : Prop := Acc (fun u v => Δ ⊢ v ⟶ u) t

@[expose]
public def FamilyStep (Δ : Sig s) (e' e : Fin a → Tm s n) : Prop :=
  ∃ κ u, Δ ⊢ e κ ⟶ u ∧ e' = Function.update e κ u

public inductive Tm.IsIntro : Tm s n → Prop where
  | univ (ℓ : Nat) : Tm.IsIntro (𝓤 ℓ)
  | pi (τ : Tm s n) (υ : Tm s (n + 1)) : Tm.IsIntro (Π̶ τ υ)
  | lam (b : Tm s (n + 1)) : Tm.IsIntro (ƛ b)
  | sigma (τ : Tm s n) (υ : Tm s (n + 1)) : Tm.IsIntro (Σ̶ τ υ)
  | pair (a b : Tm s n) : Tm.IsIntro ⸨ a , b ⸩
  | id (τ a b : Tm s n) : Tm.IsIntro (Id τ a b)
  | refl : Tm.IsIntro (refl : Tm s n)
  | top : Tm.IsIntro (⊤̶ : Tm s n)
  | star : Tm.IsIntro (⋆ : Tm s n)
  | mu (c : Fin s) (a : Tm s n) : Tm.IsIntro (μ c a)
  | ctor (c : Fin s) (k : Nat) (u : Tm s n) : Tm.IsIntro (Tm.ctor c k u)
