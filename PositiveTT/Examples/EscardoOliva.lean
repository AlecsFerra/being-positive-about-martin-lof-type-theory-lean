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
public def zero : Tm (s + 1) n := Tm.ctor 0 0 ⋆

@[expose]
public def succ (x : Tm (s + 1) n) : Tm (s + 1) n := Tm.ctor 0 1 x

@[expose]
public def kBody : Fin 2 → Tm 1 2
  | 0 => Σ̶ N (Id N # 1 zero)
  | 1 => Σ̶ N (Σ̶ (Π̶ (Π̶ (# 2 # 0) N) N) (Id N # 2 (succ # 1)))

@[expose]
public def Δ : Sig 2 := (∅ ∷ ⟨0, ⊤̶, 2, natBody⟩) ∷ ⟨0, N, 2, kBody⟩

term_lemmas N : N in (s + 1)
term_lemmas zero : zero in (s + 1)
term_lemmas succ : succ x in (s + 1)

theorem N_typed : Δ ∣ Γ ⊢ N ∶ 𝓤 0 := by
  tc

theorem succ_congr (h : Δ ∣ Γ ⊢ x ≡ y ∶ N) : Δ ∣ Γ ⊢ succ x ≡ succ y ∶ N := by
  tc

theorem succ_typed (hx : Δ ∣ Γ ⊢ x ∶ N) : Δ ∣ Γ ⊢ succ x ∶ N := by
  tc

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

term_lemmas k : K X in 2
term_lemmas kIter : KIter j in 2
term_lemmas kFam : KFam j in 2
term_lemmas kTotal : KTotal j in 2
term_lemmas takeResult : takeResult in 2
recursor_lemmas eval : Δ[1] evalMethod in 2
term_lemmas eval : eval in 2
term_lemmas evalPair : evalPair j c in 2
term_lemmas precompEvalPair : precompEvalPair j k in 2
term_lemmas kmap : kmap j φ in 2

@[simp]
theorem N_map (i : Fin m) (σ : Subst m n (s + 1)) (f t : Tm (s + 1) n) :
    (N : Tm (s + 1) m).map i σ f t = t := rfl

@[simp]
theorem N_comap (i : Fin m) (σ : Subst m n (s + 1)) (f t : Tm (s + 1) n) :
    (N : Tm (s + 1) m).comap i σ f t = t := rfl

theorem kIter_typed (hj : Δ ∣ Γ ⊢ j ∶ N) : Δ ∣ Γ ⊢ KIter j ∶ 𝓤 0 := by
  tc

public theorem k_typed (hX : Δ ∣ Γ ⊢ X ∶ 𝓤 0) : Δ ∣ Γ ⊢ K X ∶ 𝓤 0 := by
  tc

theorem kFam_defEq (hj : Δ ∣ Γ ⊢ j ∶ N) : Δ ∣ Γ ⊢ KFam j ≡ KIter j ∶ 𝓤 0 := by
  tc

theorem kTotal_defEq (hj : Δ ∣ Γ ⊢ j ≡ j' ∶ N) :
    Δ ∣ Γ ⊢ KTotal j ≡ Σ̶ (KIter j') N ∶ 𝓤 0 := by
  tc

theorem retArg_typed (hr : Δ ∣ Γ ⊢ r ∶ N) : Δ ∣ Γ ⊢ retArg r ∶ Σ̶ N (Id N ⇡ zero zero) := by
  tc

theorem retArg_fst (hr : Δ ∣ Γ ⊢ r ∶ N) : Δ ∣ Γ ⊢ pr₁ (retArg r) ≡ r ∶ N := by
  apply TC.fstβ (B := Id N zero zero)
  tc

theorem quantArg_fst (hm : Δ ∣ Γ ⊢ m ∶ N) (hφ : Δ ∣ Γ ⊢ φ ∶ K (KIter m)) :
    Δ ∣ Γ ⊢ pr₁ (quantArg m φ) ≡ m ∶ N := by
  apply TC.fstβ (B := Σ̶ (K (KIter m)) (Id N ⇡ (succ m) (succ ⇡ m)))
  tc

theorem quantArg_snd_fst (hm : Δ ∣ Γ ⊢ m ∶ N) (hφ : Δ ∣ Γ ⊢ φ ∶ K (KIter m)) :
    Δ ∣ Γ ⊢ pr₁ (pr₂ (quantArg m φ)) ≡ φ ∶ K (KIter m) := by
  apply TC.fst_step (p' := ⸨ φ , refl ⸩)
  · apply TC.sndβ (T := Σ̶ (K (KIter m)) (Id N ⇡ (succ m) (succ ⇡ m)))
    tc
  · tc
  · apply TC.fstβ (B := Id N (succ m) (succ m))
    tc

public theorem ret_typed (hr : Δ ∣ Γ ⊢ r ∶ N) : Δ ∣ Γ ⊢ ret r ∶ KIter zero := by
  tc

theorem quantArg_typed (hm : Δ ∣ Γ ⊢ m ∶ N) (hφ : Δ ∣ Γ ⊢ φ ∶ K (KIter m)) :
    Δ ∣ Γ ⊢ quantArg m φ
      ∶ Σ̶ N (Σ̶ (K (KFam # 0)) (Id N ⇡ ⇡ (succ m) (succ # 1))) := by
  tc

public theorem quant_typed (hm : Δ ∣ Γ ⊢ m ∶ N) (hφ : Δ ∣ Γ ⊢ φ ∶ K (KIter m)) :
    Δ ∣ Γ ⊢ quant m φ ∶ KIter (succ m) := by
  tc

public theorem eval_typed : Δ ∣ Γ ⊢ eval ∶ Π̶ N (Π̶ (μ 1 # 0) N) := by
  apply TC.recursor_fn (P := N)
  tc

theorem eval_app_typed (hj : Δ ∣ Γ ⊢ j ∶ N) (ht : Δ ∣ Γ ⊢ t ∶ KIter j) :
    Δ ∣ Γ ⊢ eval j t ∶ N := by
  tc [eval_typed]

public theorem eval_ret (hr : Δ ∣ Γ ⊢ r ∶ N) : Δ ∣ Γ ⊢ eval zero (ret r) ≡ r ∶ N := by
  apply TC.iota (P := N)
  tc [retArg_typed, retArg_fst]

theorem evalPair_typed (hj : Δ ∣ Γ ⊢ j ∶ N) (hc : Δ ∣ Γ ⊢ c ∶ KIter j) :
    Δ ∣ Γ ⊢ evalPair j c ∶ KTotal j := by
  tc [eval_app_typed]

theorem precompEvalPair_typed (hj : Δ ∣ Γ ⊢ j ∶ N) (hk : Δ ∣ Γ ⊢ k ∶ Π̶ (KTotal j) N) :
    Δ ∣ Γ ⊢ precompEvalPair j k ∶ Π̶ (KIter j) N := by
  tc [evalPair_typed]

theorem takeResult_evalPair (hj : Δ ∣ Γ ⊢ j ∶ N) (hc : Δ ∣ Γ ⊢ c ∶ KIter j) :
    Δ ∣ Γ ⊢ takeResult (evalPair j c) ≡ eval j c ∶ N := by
  tc [eval_typed]

theorem precompEvalPair_takeResult (hj : Δ ∣ Γ ⊢ j ∶ N) :
    Δ ∣ Γ ⊢ precompEvalPair j takeResult ≡ eval j ∶ Π̶ (KIter j) N := by
  tc [eval_typed]

public theorem kmap_typed (hm : Δ ∣ Γ ⊢ m ∶ N) (hφ : Δ ∣ Γ ⊢ φ ∶ K (KIter m)) :
    Δ ∣ Γ ⊢ kmap m φ ∶ K (KTotal m) := by
  tc [precompEvalPair_typed]

theorem kmap_takeResult (hm : Δ ∣ Γ ⊢ m ∶ N) (hφ : Δ ∣ Γ ⊢ φ ∶ K (KIter m)) :
    Δ ∣ Γ ⊢ kmap m φ (takeResult) ≡ φ (eval m) ∶ N := by
  apply TC.lamβ (τ := Π̶ (KTotal m) N)
  tc [eval_typed]

theorem up_quant (h : 1 < Δ[1].arity) (j u : Tm 2 n) :
    Δ[1].up ⟨1, h⟩ evalMethod j u
      = ⸨ pr₁ u , ⸨ kmap (pr₁ u) (pr₁ (pr₂ u)) , pr₂ (pr₂ u) ⸩ ⸩ := by
  tc [kmap, precompEvalPair, evalPair, eval]

public theorem eval_quant (hm : Δ ∣ Γ ⊢ m ∶ N) (hφ : Δ ∣ Γ ⊢ φ ∶ K (KIter m)) :
    Δ ∣ Γ ⊢ eval (succ m) (quant m φ) ≡ φ (eval m) ∶ N := by
  apply TC.iota (P := N)
  tc [up_quant, eval_typed, quantArg_typed, quantArg_fst, quantArg_snd_fst, kmap_typed,
    kmap_takeResult]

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
  tc [eval_η, eval_ret]

end EscardoOliva
