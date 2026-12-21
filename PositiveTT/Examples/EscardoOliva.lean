module

public import PositiveTT.Typing.Typing
import PositiveTT.Tactic.TypeChecker
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

-- M. Escardó and P. Oliva, Selection functions, bar recursion and backward induction,
-- Mathematical Structures in Computer Science 20(2), 127–168, 2010.
-- https://doi.org/10.1017/S0960129509990351

namespace EscardoOliva

@[expose]
public def natBody : Fin 2 → Tm 0 2
  | 0 => ⊤̶
  | 1 => # 1 # 0

@[expose]
public def N : Tm (s + 1) n := μ 0 ⋆

@[expose]
public def zero : Tm (s + 1) n := Tm.ctor 0 0 ⋆ ⋆

@[expose]
public def succ (x : Tm (s + 1) n) : Tm (s + 1) n := Tm.ctor 0 1 ⋆ x

@[expose]
public def kBody : Fin 2 → Tm 1 2
  | 0 => Σ̶ N (Id N # 1 zero)
  | 1 => Σ̶ N (Σ̶ (Π̶ (Π̶ (# 2 # 0) N) N) (Id N # 2 (succ # 1)))

@[expose]
public def Δ : Sig 2 := (∅ ∷ ⟨0, ⊤̶, 2, natBody⟩) ∷ ⟨0, N, 2, kBody⟩

term_lemmas N : N in (s + 1)
term_lemmas zero : zero in (s + 1)
term_lemmas succ : succ x in (s + 1)

public theorem Δ_wf : ⊢ Δ := by tc

-- §2: KX := (X → R) → R, with R = ℕ
@[expose]
public def K (X : Tm 2 n) : Tm 2 n := Π̶ (Π̶ X N) N

@[expose]
public def KIter (j : Tm 2 n) : Tm 2 n := μ 1 j

@[expose]
public def KTotal (j : Tm 2 n) : Tm 2 n := Δ[1].total N j

@[expose]
public def ret (r : Tm 2 n) : Tm 2 n := Tm.ctor 1 0 zero ⸨ r , refl N zero ⸩[ Id N ⇡ zero zero ]

@[expose]
public def quant (m φ : Tm 2 n) : Tm 2 n :=
  Tm.ctor 1 1 (succ m) ⸨ m , ⸨ φ , refl N (succ m) ⸩[ Id N ⇡ (succ m) (succ ⇡ m) ] ⸩[
    Σ̶ (K (KIter # 0)) (Id N ⇡ ⇡ (succ m) (succ # 1)) ]

@[expose]
public def takeResult (j : Tm 2 n) : Tm 2 n := ƛ (KTotal j) (pr₂ # 0)

@[expose]
public def evalMethod : Fin 2 → Tm 2 (n + 2)
  | 0 => pr₁ # 0
  | 1 => pr₁ (pr₂ # 0) (takeResult (pr₁ # 0))

@[expose]
public def eval : Tm 2 n := Δ[1].recursor N evalMethod

-- §6.2: the unit η(x)(p) = p(x)
@[expose]
public def η (m t : Tm 2 n) : Tm 2 n := ƛ (Π̶ (KIter m) N) (# 0 ⇡ t)

term_lemmas k : K X in 2
term_lemmas kIter : KIter j in 2
term_lemmas kTotal : KTotal j in 2
term_lemmas takeResult : takeResult j in 2
recursor_lemmas eval : Δ[1] N evalMethod in 2
term_lemmas eval : eval in 2

@[tc_lemma]
public theorem k_typed (hX : Δ ∣ Γ ⊢ X ∶ 𝓤 0) : Δ ∣ Γ ⊢ K X ∶ 𝓤 0 := by
  tc

@[tc_lemma]
public theorem ret_typed (hr : Δ ∣ Γ ⊢ r ∶ N) : Δ ∣ Γ ⊢ ret r ∶ KIter zero := by
  tc

@[tc_lemma]
public theorem quant_typed (hm : Δ ∣ Γ ⊢ m ∶ N) (hφ : Δ ∣ Γ ⊢ φ ∶ K (KIter m)) :
    Δ ∣ Γ ⊢ quant m φ ∶ KIter (succ m) := by
  tc

@[tc_lemma]
public theorem eval_typed : Δ ∣ Γ ⊢ eval ∶ Π̶ N (Π̶ (KIter # 0) N) := by
  tc

@[tc_lemma]
public theorem eval_ret (hr : Δ ∣ Γ ⊢ r ∶ N) : Δ ∣ Γ ⊢ eval zero (ret r) ≡ r ∶ N := by
  tc

@[tc_lemma]
public theorem eval_quant (hm : Δ ∣ Γ ⊢ m ∶ N) (hφ : Δ ∣ Γ ⊢ φ ∶ K (KIter m)) :
    Δ ∣ Γ ⊢ eval (succ m) (quant m φ) ≡ φ (eval m) ∶ N := by
  tc

@[tc_lemma]
public theorem η_typed (hm : Δ ∣ Γ ⊢ m ∶ N) (ht : Δ ∣ Γ ⊢ t ∶ KIter m) :
    Δ ∣ Γ ⊢ η m t ∶ K (KIter m) := by
  tc

@[tc_lemma]
public theorem eval_η (hm : Δ ∣ Γ ⊢ m ∶ N) (ht : Δ ∣ Γ ⊢ t ∶ KIter m) :
    Δ ∣ Γ ⊢ eval (succ m) (quant m (η m t)) ≡ eval m t ∶ N := by
  tc

@[expose]
public def depthOne : Tm 2 n := quant zero (η zero (ret zero))

@[tc_lemma]
public theorem depthOne_typed : Δ ∣ Γ ⊢ depthOne ∶ KIter (succ zero) := by
  tc

@[tc_lemma]
public theorem eval_depthOne : Δ ∣ Γ ⊢ eval (succ zero) depthOne ≡ zero ∶ N := by
  tc

end EscardoOliva
