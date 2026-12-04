module

public import PositiveTT.Typing.Typing
import PositiveTT.Examples.Util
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
public def zero : Tm (s + 1) n := Tm.ctor 0 0 ⋆

@[expose]
public def succ (x : Tm (s + 1) n) : Tm (s + 1) n := Tm.ctor 0 1 x

@[expose]
public def kBody : Fin 2 → Tm 1 2
  | 0 => Σ̶ N (Id N # 1 zero)
  | 1 => Σ̶ N (Σ̶ (Π̶ (Π̶ (# 2 # 0) N) N) (Id N # 2 (succ # 1)))

@[expose]
public def Δ : Sig 2 := (∅ ∷ ⟨0, ⊤̶, 2, natBody⟩) ∷ ⟨0, N, 2, kBody⟩

public term_lemmas N : N in (s + 1)
public term_lemmas zero : zero in (s + 1)
public term_lemmas succ : succ x in (s + 1)

public theorem N_typed : Δ ∣ Γ ⊢ N ∶ 𝓤 0 := by
  tc

public theorem succ_congr (h : Δ ∣ Γ ⊢ x ≡ y ∶ N) : Δ ∣ Γ ⊢ succ x ≡ succ y ∶ N := by
  tc

public theorem succ_typed (hx : Δ ∣ Γ ⊢ x ∶ N) : Δ ∣ Γ ⊢ succ x ∶ N := by
  tc [succ_congr]

public theorem Δ_wf : ⊢ Δ := by tc

-- §2: KX := (X → R) → R, with R = ℕ
@[expose]
public def K (X : Tm 2 n) : Tm 2 n := Π̶ (Π̶ X N) N

@[expose]
public def KIter (j : Tm 2 n) : Tm 2 n := μ 1 j

@[expose]
public def retArg (r : Tm 2 n) : Tm 2 n := ⸨ r , refl ⸩

@[expose]
public def ret (r : Tm 2 n) : Tm 2 n := Tm.ctor 1 0 (retArg r)

@[expose]
public def quantArg (m φ : Tm 2 n) : Tm 2 n := ⸨ m , ⸨ φ , refl ⸩ ⸩

@[expose]
public def quant (m φ : Tm 2 n) : Tm 2 n := Tm.ctor 1 1 (quantArg m φ)

@[expose]
public def KFam (j : Tm 2 n) : Tm 2 n := ƛ (μ 1 # 0) j

@[expose]
public def KTotal (j : Tm 2 n) : Tm 2 n := Δ[1].total N j

@[expose]
public def takeResult : Tm 2 n := ƛ (pr₂ # 0)

@[expose]
public def evalMethod : Fin 2 → Tm 2 (n + 2)
  | 0 => pr₁ # 0
  | 1 => pr₁ (pr₂ # 0) takeResult

@[expose]
public def eval : Tm 2 n := Δ[1].recursor evalMethod

@[expose]
public def evalPair (j c : Tm 2 n) : Tm 2 n := ⸨ c , eval j c ⸩

@[expose]
public def precompEvalPair (j k : Tm 2 n) : Tm 2 n := ƛ (⇡ k (evalPair ⇡ j # 0))

@[expose]
public def kmap (m φ : Tm 2 n) : Tm 2 n :=
  ƛ (⇡ φ (precompEvalPair ⇡ m # 0))

-- §6.2: the unit η(x)(p) = p(x)
@[expose]
public def η (t : Tm 2 n) : Tm 2 n := ƛ (# 0 ⇡ t)

public term_lemmas k : K X in 2
public term_lemmas kIter : KIter j in 2
public term_lemmas kFam : KFam j in 2
public term_lemmas kTotal : KTotal j in 2
public term_lemmas takeResult : takeResult in 2
public recursor_lemmas eval : (Δ[1]) evalMethod in 2
public term_lemmas eval : eval in 2
public term_lemmas evalPair : evalPair j c in 2
public term_lemmas precompEvalPair : precompEvalPair j k in 2
public term_lemmas kmap : kmap j φ in 2

@[simp]
public theorem N_map (i : Fin m) (σ : Subst m n (s + 1)) (f t : Tm (s + 1) n) :
    (N : Tm (s + 1) m).map i σ f t = t := rfl

@[simp]
public theorem N_comap (i : Fin m) (σ : Subst m n (s + 1)) (f t : Tm (s + 1) n) :
    (N : Tm (s + 1) m).comap i σ f t = t := rfl

public theorem kIter_typed (hj : Δ ∣ Γ ⊢ j ∶ N) : Δ ∣ Γ ⊢ KIter j ∶ 𝓤 0 := by
  tc

public theorem k_typed (hX : Δ ∣ Γ ⊢ X ∶ 𝓤 0) : Δ ∣ Γ ⊢ K X ∶ 𝓤 0 := by
  tc [N_typed]

public theorem kFam_defEq (hj : Δ ∣ Γ ⊢ j ∶ N) : Δ ∣ Γ ⊢ KFam j ≡ KIter j ∶ 𝓤 0 := by
  tc

public theorem kTotal_defEq (hj : Δ ∣ Γ ⊢ j ≡ j' ∶ N) :
    Δ ∣ Γ ⊢ KTotal j ≡ Σ̶ (KIter j') N ∶ 𝓤 0 := by
  tc

public theorem retArg_typed (hr : Δ ∣ Γ ⊢ r ∶ N) : Δ ∣ Γ ⊢ retArg r ∶ Σ̶ N (Id N ⇡ zero zero) := by
  tc

public theorem retArg_fst (hr : Δ ∣ Γ ⊢ r ∶ N) : Δ ∣ Γ ⊢ pr₁ (retArg r) ≡ r ∶ N :=
  DefEq.fst_pair hr (by tc : Δ ∣ Γ ⊢ refl ∶ Id N zero zero)

public theorem quantArg_fst (hm : Δ ∣ Γ ⊢ m ∶ N) (hφ : Δ ∣ Γ ⊢ φ ∶ K (KIter m)) :
    Δ ∣ Γ ⊢ pr₁ (quantArg m φ) ≡ m ∶ N :=
  DefEq.fst_pair hm (by tc : Δ ∣ Γ ⊢ ⸨ φ , refl ⸩ ∶ Σ̶ (K (KIter m)) (Id N ⇡ (succ m) (succ ⇡ m)))

public theorem quantArg_snd_fst (hm : Δ ∣ Γ ⊢ m ∶ N) (hφ : Δ ∣ Γ ⊢ φ ∶ K (KIter m)) :
    Δ ∣ Γ ⊢ pr₁ (pr₂ (quantArg m φ)) ≡ φ ∶ K (KIter m) :=
  (DefEq.fst (DefEq.snd_pair hm (by tc : Δ ∣ Γ ⊢ ⸨ φ , refl ⸩
    ∶ Σ̶ (K (KIter m)) (Id N ⇡ (succ m) (succ ⇡ m))))).trans
    (DefEq.fst_pair hφ (by tc : Δ ∣ Γ ⊢ refl ∶ Id N (succ m) (succ m)))

public theorem ret_typed (hr : Δ ∣ Γ ⊢ r ∶ N) : Δ ∣ Γ ⊢ ret r ∶ KIter zero := by
  tc

public theorem quantArg_typed (hm : Δ ∣ Γ ⊢ m ∶ N) (hφ : Δ ∣ Γ ⊢ φ ∶ K (KIter m)) :
    Δ ∣ Γ ⊢ quantArg m φ
      ∶ Σ̶ N (Σ̶ (K (KFam # 0)) (Id N ⇡ ⇡ (succ m) (succ # 1))) := by
  tc [kFam_defEq, N_typed, k_typed, succ_typed]

public theorem quant_typed (hm : Δ ∣ Γ ⊢ m ∶ N) (hφ : Δ ∣ Γ ⊢ φ ∶ K (KIter m)) :
    Δ ∣ Γ ⊢ quant m φ ∶ KIter (succ m) := by
  tc

public theorem eval_typed : Δ ∣ Γ ⊢ eval ∶ Π̶ N (Π̶ (μ 1 # 0) N) := by
  apply TC.recursor_fn (P := N)
  tc

public theorem eval_app_typed (hj : Δ ∣ Γ ⊢ j ∶ N) (ht : Δ ∣ Γ ⊢ t ∶ KIter j) :
    Δ ∣ Γ ⊢ eval j t ∶ N := by
  tc [eval_typed]

public theorem eval_ret (hr : Δ ∣ Γ ⊢ r ∶ N) : Δ ∣ Γ ⊢ eval zero (ret r) ≡ r ∶ N := by
  apply TC.iota (P := N)
  tc [retArg_typed, retArg_fst]

public theorem evalPair_typed (hj : Δ ∣ Γ ⊢ j ∶ N) (hc : Δ ∣ Γ ⊢ c ∶ KIter j) :
    Δ ∣ Γ ⊢ evalPair j c ∶ KTotal j := by
  tc [kIter_typed, N_typed, eval_app_typed, kTotal_defEq]

public theorem precompEvalPair_typed (hj : Δ ∣ Γ ⊢ j ∶ N) (hk : Δ ∣ Γ ⊢ k ∶ Π̶ (KTotal j) N) :
    Δ ∣ Γ ⊢ precompEvalPair j k ∶ Π̶ (KIter j) N := by
  tc [kTotal_defEq, evalPair_typed]

public theorem takeResult_evalPair (hj : Δ ∣ Γ ⊢ j ∶ N) (hc : Δ ∣ Γ ⊢ c ∶ KIter j) :
    Δ ∣ Γ ⊢ takeResult (evalPair j c) ≡ eval j c ∶ N := by
  tc [eval_typed, evalPair_typed]

public theorem precompEvalPair_takeResult (hj : Δ ∣ Γ ⊢ j ∶ N) :
    Δ ∣ Γ ⊢ precompEvalPair j takeResult ≡ eval j ∶ Π̶ (KIter j) N := by
  tc [precompEvalPair, KIter, eval_typed, eval_app_typed, takeResult_evalPair]

public theorem kmap_typed (hm : Δ ∣ Γ ⊢ m ∶ N) (hφ : Δ ∣ Γ ⊢ φ ∶ K (KIter m)) :
    Δ ∣ Γ ⊢ kmap m φ ∶ K (KTotal m) := by
  tc [kTotal_defEq, precompEvalPair_typed]

public theorem kmap_takeResult (hm : Δ ∣ Γ ⊢ m ∶ N) (hφ : Δ ∣ Γ ⊢ φ ∶ K (KIter m)) :
    Δ ∣ Γ ⊢ kmap m φ (takeResult) ≡ φ (eval m) ∶ N := by
  apply TC.lamβ (τ := Π̶ (KTotal m) N)
  tc [eval_typed, precompEvalPair_typed, precompEvalPair_takeResult]

public theorem up_quant (h : 1 < Δ[1].arity) (j u : Tm 2 n) :
    Δ[1].up ⟨1, h⟩ evalMethod j u
      = ⸨ pr₁ u , ⸨ kmap (pr₁ u) (pr₁ (pr₂ u)) , pr₂ (pr₂ u) ⸩ ⸩ := by
  show (Σ̶ N (Σ̶ (Π̶ (Π̶ (# 2 # 0) N) N) (Id N # 2 (succ # 1))) : Tm 2 2).map 1
    (Subst.pair (ƛ (μ 1 # 0)) j) (Δ[1].recursor evalMethod) u = _
  simp [Tm.weaken, kmap, precompEvalPair, evalPair]
  rfl

public theorem eval_quant (hm : Δ ∣ Γ ⊢ m ∶ N) (hφ : Δ ∣ Γ ⊢ φ ∶ K (KIter m)) :
    Δ ∣ Γ ⊢ eval (succ m) (quant m φ) ≡ φ (eval m) ∶ N := by
  apply TC.iota (P := N)
  tc [up_quant, eval_typed, quantArg_typed, quantArg_fst, quantArg_snd_fst, kmap_typed, kmap_takeResult]

public theorem η_typed (hm : Δ ∣ Γ ⊢ m ∶ N) (ht : Δ ∣ Γ ⊢ t ∶ KIter m) : Δ ∣ Γ ⊢ η t ∶ K
    (KIter m) := by
  tc

public theorem eval_η (hm : Δ ∣ Γ ⊢ m ∶ N) (ht : Δ ∣ Γ ⊢ t ∶ KIter m) :
    Δ ∣ Γ ⊢ eval (succ m) (quant m (η t)) ≡ eval m t ∶ N := by
  tc [eval_typed, eval_quant]

@[expose]
public def depthOne : Tm 2 n := quant zero (η (ret zero))

public theorem depthOne_typed : Δ ∣ Γ ⊢ depthOne ∶ KIter (succ zero) := by
  tc

public theorem eval_depthOne : Δ ∣ Γ ⊢ eval (succ zero) depthOne ≡ zero ∶ N := by
  tc [depthOne, eval_η, eval_ret]

end EscardoOliva
