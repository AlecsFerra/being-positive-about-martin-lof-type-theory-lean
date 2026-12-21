module

public import PositiveTT.Typing.Typing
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
public def zero : Tm 1 n := Tm.ctor 0 0 ⋆ ⋆

@[expose]
public def succ (x : Tm 1 n) : Tm 1 n := Tm.ctor 0 1 ⋆ x

term_lemmas N : N in 1
term_lemmas zero : zero in 1
term_lemmas succ : succ x in 1

@[tc_lemma]
theorem N_typed : Δ ∣ Γ ⊢ N ∶ 𝓤 0 := by tc

@[tc_lemma]
theorem zero_typed : Δ ∣ Γ ⊢ zero ∶ N := by tc

@[tc_lemma]
theorem succ_congr (h : Δ ∣ Γ ⊢ x ≡ y ∶ N) : Δ ∣ Γ ⊢ succ x ≡ succ y ∶ N := by tc

@[tc_lemma]
theorem succ_typed (hx : Δ ∣ Γ ⊢ x ∶ N) : Δ ∣ Γ ⊢ succ x ∶ N := by tc

@[expose]
public def AddTy : Tm 1 n := Π̶ N N

@[expose]
public def addMethod : Fin 2 → Tm 1 (n + 2)
  | 0 => ƛ N (# 0)
  | 1 => ƛ N (succ (pr₂ # 1 # 0))

@[expose]
public def add : Tm 1 n := Δ[0].recursor AddTy addMethod ⋆

term_lemmas addTy : AddTy in 1
recursor_lemmas add : Δ[0] AddTy addMethod in 1
term_lemmas add : add in 1

@[tc_lemma]
theorem addTy_typed : Δ ∣ Γ ⊢ AddTy ∶ 𝓤 0 := by tc

@[tc_lemma]
theorem addMethod_typed (k : Fin 2) :
    Δ ∣ Γ ∷ ⊤̶ ∷ (Δ[0].body k [/ ⇡ (Δ[0].total AddTy) , # 0 ])
      ⊢ addMethod k ∶ Δ[0].methodTy k AddTy := by
  tc

@[tc_lemma]
public theorem add_typed : Δ ∣ Γ ⊢ add ∶ Π̶ N AddTy := by
  tc

@[tc_lemma]
theorem add_app_typed (hx : Δ ∣ Γ ⊢ x ∶ N) (hy : Δ ∣ Γ ⊢ y ∶ N) :
    Δ ∣ Γ ⊢ add x y ∶ N := by
  tc

@[tc_lemma]
public theorem add_on_zero (hy : Δ ∣ Γ ⊢ y ∶ N) : Δ ∣ Γ ⊢ add zero y ≡ y ∶ N := by
  tc

@[tc_lemma]
theorem add_on_base (hj : Δ ∣ Γ ⊢ j ∶ ⊤̶) (hi : Δ ∣ Γ ⊢ i ∶ ⊤̶) (hy : Δ ∣ Γ ⊢ y ∶ N) :
    Δ ∣ Γ ⊢ add (Tm.ctor 0 0 j i) y ≡ y ∶ N := by
  tc

@[tc_lemma]
public theorem add_on_succ (hx : Δ ∣ Γ ⊢ x ∶ N) (hy : Δ ∣ Γ ⊢ y ∶ N) :
    Δ ∣ Γ ⊢ add (succ x) y ≡ succ (add x y) ∶ N := by
  tc

@[expose]
public def plusZero (x : Tm 1 n) : Tm 1 n := add x zero

@[expose]
public def addZeroStep (p : Tm 1 n) : Tm 1 n :=
  J (Id N (succ ⇡ ⇡ (plusZero (pr₁ p))) (succ # 1)) (refl N (succ (plusZero (pr₁ p)))) (pr₂ p)

@[expose]
public def addZeroMethod : Fin 2 → Tm 1 (n + 2)
  | 0 => refl N (Tm.ctor 0 0 (# 1) (# 0))
  | 1 => addZeroStep # 0

term_lemmas plusZero : plusZero x in 1

@[tc_lemma]
theorem addZeroStep_typed (hp : Δ ∣ Γ ⊢ p ∶ Σ̶ N (Id N (plusZero # 0) # 0)) :
    Δ ∣ Γ ⊢ addZeroStep p ∶ Id N (plusZero (succ (pr₁ p))) (succ (pr₁ p)) := by
  tc

@[tc_lemma]
public theorem addZeroRight_typed : Δ ∣ Γ ⊢ (Δ[0].recursor (Id N (plusZero # 0) # 0) addZeroMethod ⋆) ∶ Π̶ N (Id N (plusZero # 0) # 0) := by
  tc

@[tc_lemma]
public theorem addZeroLeft_typed : Δ ∣ Γ ⊢ (ƛ N (refl N # 0)) ∶ Π̶ N (Id N (add zero # 0) # 0) := by
  tc

@[expose]
public def Bot : Tm 1 n := Π̶ (𝓤 0) # 0

@[expose]
public def isZeroMethod : Fin 2 → Tm 1 (n + 2)
  | 0 => 𝓤 0
  | 1 => Bot

@[expose]
public def IsZero (x : Tm 1 n) : Tm 1 n := Δ[0].recursor (𝓤 1) isZeroMethod ⋆ x

recursor_lemmas isZero : Δ[0] (𝓤 1) isZeroMethod in 1
term_lemmas isZero : IsZero x in 1

@[tc_lemma]
theorem isZeroRec_typed : Δ ∣ Γ ⊢ Δ[0].recursor (𝓤 1) isZeroMethod ⋆ ∶ Π̶ N (𝓤 1) := by
  tc

@[tc_lemma]
public theorem isZero_typed (hx : Δ ∣ Γ ⊢ x ∶ N) : Δ ∣ Γ ⊢ IsZero x ∶ 𝓤 1 := by
  tc

@[tc_lemma]
public theorem isZero_zero : Δ ∣ Γ ⊢ IsZero zero ≡ 𝓤 0 ∶ 𝓤 1 := by
  tc

@[tc_lemma]
public theorem isZero_succ (hx : Δ ∣ Γ ⊢ x ∶ N) : Δ ∣ Γ ⊢ IsZero (succ x) ≡ Bot ∶ 𝓤 1 := by
  tc

@[tc_lemma]
public theorem zeroNeOne_typed : Δ ∣ Γ ⊢ (ƛ (Id N zero (succ zero)) (J (IsZero # 1) ⊤̶ # 0)) ∶ Π̶ (Id N zero (succ zero)) Bot := by
  tc

end Naturals
