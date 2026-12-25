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
  | 1 => # 1 ⋆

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

term_lemmas N : N in 1
term_lemmas zero : zero in 1
term_lemmas succ : succ x in 1

theorem N_typed : Δ ∣ Γ ⊢ N ∶ 𝓤 0 := by tc

theorem zero_typed : Δ ∣ Γ ⊢ zero ∶ N := by tc

theorem succ_congr (h : Δ ∣ Γ ⊢ x ≡ y ∶ N) : Δ ∣ Γ ⊢ succ x ≡ succ y ∶ N := by tc

theorem succ_typed (hx : Δ ∣ Γ ⊢ x ∶ N) : Δ ∣ Γ ⊢ succ x ∶ N := by tc

@[expose]
public def AddTy : Tm 1 n := Π̶ N N

@[expose]
public def addMethod : Fin 2 → Tm 1 (n + 2)
  | 0 => ƛ # 0
  | 1 => ƛ (succ (pr₂ # 1 # 0))

@[expose]
public def add : Tm 1 n := Δ[0].recursor addMethod ⋆

term_lemmas addTy : AddTy in 1
recursor_lemmas add : Δ[0] addMethod in 1
term_lemmas add : add in 1

theorem addTy_typed : Δ ∣ Γ ⊢ AddTy ∶ 𝓤 0 := by tc

theorem addMethod_typed (k : Fin 2) :
    Δ ∣ Γ ∷ ⊤̶ ∷ (Δ[0].body k [/ ⇡ (Δ[0].total AddTy) , # 0 ])
      ⊢ addMethod k ∶ Δ[0].methodTy k AddTy := by
  tc

public theorem add_typed : Δ ∣ Γ ⊢ add ∶ Π̶ N AddTy := by
  apply TC.recursor (P := AddTy)
  tc

theorem add_app_typed (hx : Δ ∣ Γ ⊢ x ∶ N) (hy : Δ ∣ Γ ⊢ y ∶ N) :
    Δ ∣ Γ ⊢ add x y ∶ N := by
  tc [add_typed]

theorem add_zero_app : Δ ∣ Γ ⊢ add zero ≡ ƛ # 0 ∶ AddTy := by
  apply TC.iota (P := AddTy)
  tc

theorem add_base_app (hi : Δ ∣ Γ ⊢ i ∶ ⊤̶) : Δ ∣ Γ ⊢ add (Tm.ctor 0 0 i) ≡ ƛ # 0 ∶ AddTy := by
  apply TC.iota (P := AddTy)
  tc

theorem add_succ_app (hx : Δ ∣ Γ ⊢ x ∶ N) :
    Δ ∣ Γ ⊢ add (succ x) ≡ ƛ (succ (pr₂ ⇡ ⸨ x , add x ⸩ # 0)) ∶ AddTy := by
  apply TC.iota (P := AddTy)
  tc [add_typed]

public theorem add_on_zero (hy : Δ ∣ Γ ⊢ y ∶ N) : Δ ∣ Γ ⊢ add zero y ≡ y ∶ N := by
  tc [add_zero_app]

theorem add_on_base (hi : Δ ∣ Γ ⊢ i ∶ ⊤̶) (hy : Δ ∣ Γ ⊢ y ∶ N) :
    Δ ∣ Γ ⊢ add (Tm.ctor 0 0 i) y ≡ y ∶ N := by
  tc [add_base_app]

public theorem add_on_succ (hx : Δ ∣ Γ ⊢ x ∶ N) (hy : Δ ∣ Γ ⊢ y ∶ N) :
    Δ ∣ Γ ⊢ add (succ x) y ≡ succ (add x y) ∶ N := by
  tc [add_typed, add_succ_app]

@[expose]
public def plusZero (x : Tm 1 n) : Tm 1 n := add x zero

@[expose]
public def addZeroStep (p : Tm 1 n) : Tm 1 n :=
  J refl (pr₂ p)

@[expose]
public def addZeroBase (a : Tm 1 n) : Tm 1 n := Tm.topElim refl a

@[expose]
public def addZeroMethod : Fin 2 → Tm 1 (n + 2)
  | 0 => Tm.topElim (addZeroBase # 0) # 1
  | 1 => Tm.topElim (addZeroStep # 0) # 1

term_lemmas plusZero : plusZero x in 1

theorem addZeroStep_typed (hp : Δ ∣ Γ ⊢ p ∶ Σ̶ N (Id N (plusZero # 0) # 0)) :
    Δ ∣ Γ ⊢ addZeroStep p ∶ Id N (plusZero (succ (pr₁ p))) (succ (pr₁ p)) := by
  tc [add_typed, add_on_succ, DefEq.j (C := Id N (succ ⇡ ⇡ (plusZero (pr₁ p))) (succ # 1))]

theorem addZeroBase_typed (ha : Δ ∣ Γ ⊢ a ∶ ⊤̶) :
    Δ ∣ Γ ⊢ addZeroBase a ∶ Id N (plusZero (Tm.ctor 0 0 a)) (Tm.ctor 0 0 a) := by
  refine TC.cast (DefEq.topElim (ℓ := 0) (C := Id N (plusZero (Tm.ctor 0 0 # 0)) (Tm.ctor 0 0 # 0))
    ?_ ?_ ha) ?_
  tc [add_on_base]

public theorem addZeroRight_typed :
    Δ ∣ Γ ⊢ (Δ[0].recursor addZeroMethod ⋆) ∶ Π̶ N (Id N (plusZero # 0) # 0) := by
  apply TC.recursor (P := Tm.unitMotive (Id N (plusZero # 0) # 0))
  tc [add_typed, addZeroBase_typed, addZeroStep_typed, DefEq.unitMotive_star,
    DefEq.unitMotive_typed, DefEq.unitElim]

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

recursor_lemmas isZero : Δ[0] isZeroMethod in 1
term_lemmas isZero : IsZero x in 1

theorem isZeroRec_typed : Δ ∣ Γ ⊢ Δ[0].recursor isZeroMethod ⋆ ∶ Π̶ N (𝓤 1) := by
  apply TC.recursor (P := 𝓤 1)
  tc

public theorem isZero_typed (hx : Δ ∣ Γ ⊢ x ∶ N) : Δ ∣ Γ ⊢ IsZero x ∶ 𝓤 1 := by
  tc [isZeroRec_typed]

public theorem isZero_zero : Δ ∣ Γ ⊢ IsZero zero ≡ 𝓤 0 ∶ 𝓤 1 := by
  apply TC.iota (P := 𝓤 1)
  tc

public theorem isZero_succ (hx : Δ ∣ Γ ⊢ x ∶ N) : Δ ∣ Γ ⊢ IsZero (succ x) ≡ Bot ∶ 𝓤 1 := by
  apply TC.iota (P := 𝓤 1)
  tc

public theorem zeroNeOne_typed : Δ ∣ Γ ⊢ (ƛ (J ⊤̶ # 0)) ∶ Π̶ (Id N zero (succ zero)) Bot := by
  tc [isZero_typed, isZero_zero, isZero_succ, DefEq.j (C := IsZero # 1)]

end Naturals
