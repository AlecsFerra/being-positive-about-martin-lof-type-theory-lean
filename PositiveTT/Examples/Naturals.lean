module

public import PositiveTT.Typing.Typing
import PositiveTT.Examples.Util
import PositiveTT.Tactic.TypeChecker
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

namespace Naturals

@[expose]
public def natBody : Fin 2 → Tm 0 2
  | 0 => ⊤̶
  | 1 => # 1 # 0

@[expose]
public def Δ : Sig 1 := ∅ ∷ ⟨0, ⊤̶, 2, natBody⟩

public theorem Δ_wf : ⊢ Δ := by tc

@[expose]
public def N : Tm 1 n := μ 0 ⋆

@[expose]
public def zero : Tm 1 n := Tm.ctor 0 0 ⋆

@[expose]
public def succ (x : Tm 1 n) : Tm 1 n := Tm.ctor 0 1 x

@[expose]
public def NFam : Tm 1 n := ƛ (μ 0 # 0) ⋆

public term_lemmas N : N in 1
public term_lemmas zero : zero in 1
public term_lemmas succ : succ x in 1

public theorem N_typed : Δ ∣ Γ ⊢ N ∶ 𝓤 0 := by tc

public theorem zero_typed : Δ ∣ Γ ⊢ zero ∶ N := by tc

public theorem succ_congr (h : Δ ∣ Γ ⊢ x ≡ y ∶ N) : Δ ∣ Γ ⊢ succ x ≡ succ y ∶ N := by tc

public theorem succ_typed (hx : Δ ∣ Γ ⊢ x ∶ N) : Δ ∣ Γ ⊢ succ x ∶ N := by tc

@[expose]
public def AddTy : Tm 1 n := Π̶ N N

@[expose]
public def addMethod : Fin 2 → Tm 1 (n + 2)
  | 0 => ƛ # 0
  | 1 => ƛ (succ (pr₂ # 1 # 0))

@[expose]
public def add : Tm 1 n := Δ[0].recursor addMethod ⋆

public term_lemmas addTy : AddTy in 1
public recursor_lemmas add : (Δ[0]) addMethod in 1
public term_lemmas add : add in 1

public theorem addTy_typed : Δ ∣ Γ ⊢ AddTy ∶ 𝓤 0 := by tc

public theorem addMethod_typed (k : Fin 2) :
    Δ ∣ Γ ∷ ⊤̶ ∷ (Δ[0].body k [/ ⇡ (Δ[0].total AddTy) , # 0 ])
      ⊢ addMethod k ∶ Δ[0].methodTy k AddTy := by
  tc

public theorem add_typed : Δ ∣ Γ ⊢ add ∶ Π̶ N AddTy := by
  apply TC.recursor (P := AddTy)
  tc

public theorem add_app_typed (hx : Δ ∣ Γ ⊢ x ∶ N) (hy : Δ ∣ Γ ⊢ y ∶ N) :
    Δ ∣ Γ ⊢ add x y ∶ N := by
  tc [add_typed]

public theorem add_zero_app : Δ ∣ Γ ⊢ add zero ≡ ƛ # 0 ∶ AddTy := by
  apply TC.iota (P := AddTy)
  tc

public theorem add_succ_app (hx : Δ ∣ Γ ⊢ x ∶ N) :
    Δ ∣ Γ ⊢ add (succ x) ≡ ƛ (succ (pr₂ ⇡ ⸨ x , add x ⸩ # 0)) ∶ AddTy := by
  apply TC.iota (P := AddTy)
  tc [add_typed]

public theorem add_on_zero (hy : Δ ∣ Γ ⊢ y ∶ N) : Δ ∣ Γ ⊢ add zero y ≡ y ∶ N := by
  refine (DefEq.app add_zero_app hy).trans ?_
  tc

public theorem add_on_base (hi : Δ ∣ Γ ⊢ i ∶ ⊤̶) (hy : Δ ∣ Γ ⊢ y ∶ N) :
    Δ ∣ Γ ⊢ add (Tm.ctor 0 0 i) y ≡ y ∶ N := by
  refine (DefEq.app (?_ : Δ ∣ Γ ⊢ add (Tm.ctor 0 0 i) ≡ ƛ # 0 ∶ AddTy) hy).trans ?_
  apply TC.iota (P := AddTy)
  tc

public theorem add_on_succ (hx : Δ ∣ Γ ⊢ x ∶ N) (hy : Δ ∣ Γ ⊢ y ∶ N) :
    Δ ∣ Γ ⊢ add (succ x) y ≡ succ (add x y) ∶ N := by
  refine (DefEq.app (add_succ_app hx) hy).trans ?_
  tc [add_typed]

@[expose]
public def plusZero (x : Tm 1 n) : Tm 1 n := add x zero

@[expose]
public def addZeroStep (p : Tm 1 n) : Tm 1 n :=
  J refl (pr₂ p)

@[expose]
public def addZeroMethod : Fin 2 → Tm 1 (n + 2)
  | 0 => refl
  | 1 => addZeroStep # 0

public term_lemmas plusZero : plusZero x in 1

public theorem addZeroStep_typed (hp : Δ ∣ Γ ⊢ p ∶ Σ̶ N (Id N (plusZero # 0) # 0)) :
    Δ ∣ Γ ⊢ addZeroStep p ∶ Id N (plusZero (succ (pr₁ p))) (succ (pr₁ p)) := by
  apply DefEq.conv (DefEq.j (C := Id N (succ ⇡ ⇡ (plusZero (pr₁ p))) (succ # 1)) ?_ ?_ ?_)
  tc [plusZero, add_typed, add_on_succ]

public theorem addZeroRight_typed : Δ ∣ Γ ⊢ (Δ[0].recursor addZeroMethod ⋆) ∶ Π̶ N (Id N (plusZero # 0) # 0) := by
  apply TC.recursor (P := Id N (plusZero # 0) # 0)
  tc [plusZero, add_typed, add_on_base, addZeroStep_typed]

public theorem addZeroLeft_typed : Δ ∣ Γ ⊢ (ƛ refl) ∶ Π̶ N (Id N (add zero # 0) # 0) := by
  tc [add_on_zero]

@[expose]
public def Bot : Tm 1 n := Π̶ (𝓤 0) # 0

@[expose]
public def isZeroMethod : Fin 2 → Tm 1 (n + 2)
  | 0 => 𝓤 0
  | 1 => Bot

@[expose]
public def IsZero (x : Tm 1 n) : Tm 1 n := Δ[0].recursor isZeroMethod ⋆ x

public recursor_lemmas isZero : (Δ[0]) isZeroMethod in 1
public term_lemmas isZero : IsZero x in 1

public theorem isZero_typed (hx : Δ ∣ Γ ⊢ x ∶ N) : Δ ∣ Γ ⊢ IsZero x ∶ 𝓤 1 := by
  apply DefEq.conv (DefEq.app (TC.recursor (P := 𝓤 1) ?_ ?_ ?_ ?_ ?_) hx)
  tc

public theorem isZero_zero : Δ ∣ Γ ⊢ IsZero zero ≡ 𝓤 0 ∶ 𝓤 1 := by
  apply TC.iota (P := 𝓤 1)
  tc

public theorem isZero_succ (hx : Δ ∣ Γ ⊢ x ∶ N) : Δ ∣ Γ ⊢ IsZero (succ x) ≡ Bot ∶ 𝓤 1 := by
  apply TC.iota (P := 𝓤 1)
  tc

public theorem zeroNeOne_typed : Δ ∣ Γ ⊢ (ƛ (J ⊤̶ # 0)) ∶ Π̶ (Id N zero (succ zero)) Bot := by
  tc
  apply DefEq.conv (DefEq.j (C := IsZero # 1) ?_ ?_ ?_)
  tc [isZero_typed, isZero_zero, isZero_succ]

end Naturals
