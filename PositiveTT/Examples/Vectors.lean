module

public import PositiveTT.Examples.Util
import PositiveTT.Tactic.TypeChecker
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

namespace Vectors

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
public def vecBody : Fin 2 → Tm 1 2
  | 0 => Id N # 0 zero
  | 1 => Σ̶ N (Σ̶ N (Σ̶ (# 3 # 1) (Id N # 3 (succ # 2))))

@[expose]
public def Δ : Sig 2 := (∅ ∷ ⟨0, ⊤̶, 2, natBody⟩) ∷ ⟨0, N, 2, vecBody⟩

term_lemmas N : N in (s + 1)
term_lemmas zero : zero in (s + 1)
term_lemmas succ : succ x in (s + 1)

public theorem Δ_wf : ⊢ Δ := by
  tc

@[expose]
public def AddTy : Tm 2 n := Π̶ N N

@[expose]
public def addMethod : Fin 2 → Tm 2 (n + 2)
  | 0 => ƛ N (# 0)
  | 1 => ƛ N (succ (pr₂ # 1 # 0))

@[expose]
public def add : Tm 2 n := Δ[0].recursor AddTy addMethod ⋆

term_lemmas addTy : AddTy in 2
recursor_lemmas add : Δ[0] AddTy addMethod in 2
term_lemmas add : add in 2

@[tc_lemma]
public theorem add_typed : Δ ∣ Γ ⊢ add ∶ Π̶ N AddTy := by
  tc

@[tc_lemma]
public theorem add_on_zero (hy : Δ ∣ Γ ⊢ y ∶ N) : Δ ∣ Γ ⊢ add zero y ≡ y ∶ N := by
  tc

@[tc_lemma]
public theorem add_on_succ (hx : Δ ∣ Γ ⊢ x ∶ N) (hy : Δ ∣ Γ ⊢ y ∶ N) :
    Δ ∣ Γ ⊢ add (succ x) y ≡ succ (add x y) ∶ N := by
  tc

@[expose]
public def Vec (j : Tm 2 n) : Tm 2 n := μ 1 j

@[expose]
public def nil : Tm 2 n := Tm.ctor 1 0 zero (refl N zero)

@[expose]
public def consArg (m a v : Tm 2 n) : Tm 2 n :=
  ⸨ m , ⸨ a , ⸨ v , refl N (succ m) ⸩[ Id N ⇡ (succ m) (succ ⇡ m) ] ⸩[
    Σ̶ (Vec ⇡ m) (Id N ⇡ ⇡ (succ m) (succ ⇡ ⇡ m)) ] ⸩[
    Σ̶ N (Σ̶ (Vec # 1) (Id N ⇡ ⇡ ⇡ (succ m) (succ # 2))) ]

@[expose]
public def cons (m a v : Tm 2 n) : Tm 2 n := Tm.ctor 1 1 (succ m) (consArg m a v)

term_lemmas vec : Vec j in 2
term_lemmas consArg : consArg x a v in 2
term_lemmas cons : cons x a v in 2

@[tc_lemma]
theorem consArg_typed (hm : Δ ∣ Γ ⊢ m ∶ N) (ha : Δ ∣ Γ ⊢ a ∶ N) (hv : Δ ∣ Γ ⊢ v ∶ Vec m) :
    Δ ∣ Γ ⊢ consArg m a v ∶ Σ̶ N (Σ̶ N (Σ̶ (Vec # 1) (Id N ⇡ ⇡ ⇡ (succ m) (succ # 2)))) := by
  tc

@[tc_lemma]
public theorem vec_typed (hj : Δ ∣ Γ ⊢ j ∶ N) : Δ ∣ Γ ⊢ Vec j ∶ 𝓤 0 := by
  tc

@[tc_lemma]
public theorem nil_typed : Δ ∣ Γ ⊢ nil ∶ Vec zero := by
  tc

@[tc_lemma]
public theorem cons_congr (hm : Δ ∣ Γ ⊢ m ≡ m' ∶ N) (ha : Δ ∣ Γ ⊢ a ≡ a' ∶ N)
    (hv : Δ ∣ Γ ⊢ v ≡ v' ∶ Vec m) :
    Δ ∣ Γ ⊢ cons m a v ≡ cons m' a' v' ∶ Vec (succ m) := by
  tc

@[expose]
public def lenMethod : Fin 2 → Tm 2 (n + 2)
  | 0 => zero
  | 1 => succ (pr₂ (pr₁ (pr₂ (pr₂ # 0))))

@[expose]
public def len : Tm 2 n := Δ[1].recursor N lenMethod

@[tc_lemma]
public theorem len_typed : Δ ∣ Γ ⊢ len ∶ Π̶ N (Π̶ (Vec # 0) N) := by
  tc

@[tc_lemma]
public theorem len_nil : Δ ∣ Γ ⊢ len zero nil ≡ zero ∶ N := by
  tc

@[tc_lemma]
public theorem len_cons (hm : Δ ∣ Γ ⊢ m ∶ N) (ha : Δ ∣ Γ ⊢ a ∶ N) (hv : Δ ∣ Γ ⊢ v ∶ Vec m) :
    Δ ∣ Γ ⊢ len (succ m) (cons m a v) ≡ succ (len m v) ∶ N := by
  tc

@[expose]
public def headTyMethod : Fin 2 → Tm 2 (n + 2)
  | 0 => ⊤̶
  | 1 => N

@[expose]
public def HeadTy : Tm 2 n := Δ[0].recursor (𝓤 0) headTyMethod ⋆

recursor_lemmas headTy : Δ[0] (𝓤 0) headTyMethod in 2
term_lemmas headTy : HeadTy in 2

@[expose]
public def headMethod : Fin 2 → Tm 2 (n + 2)
  | 0 => Tm.transport HeadTy (# 1) (# 0) ⋆
  | 1 => Tm.transport HeadTy (# 1) (pr₂ (pr₂ (pr₂ # 0))) (pr₁ (pr₂ # 0))

@[expose]
public def head : Tm 2 n := ƛ N (Δ[1].recursor (HeadTy # 1) headMethod (succ # 0))

recursor_lemmas head : Δ[1] (HeadTy # 1) headMethod in 2

@[tc_lemma]
public theorem head_typed : Δ ∣ Γ ⊢ head ∶ Π̶ N (Π̶ (Vec (succ # 0)) N) := by
  tc

@[tc_lemma]
public theorem head_cons (hm : Δ ∣ Γ ⊢ m ∶ N) (ha : Δ ∣ Γ ⊢ a ∶ N) (hv : Δ ∣ Γ ⊢ v ∶ Vec m) :
    Δ ∣ Γ ⊢ head m (cons m a v) ≡ a ∶ N := by
  tc

@[expose]
public def tailTyMethod : Fin 2 → Tm 2 (n + 2)
  | 0 => ⊤̶
  | 1 => Vec (pr₁ # 0)

@[expose]
public def TailTy : Tm 2 n := Δ[0].recursor (𝓤 0) tailTyMethod ⋆

recursor_lemmas tailTy : Δ[0] (𝓤 0) tailTyMethod in 2
term_lemmas tailTy : TailTy in 2

@[expose]
public def tailMethod : Fin 2 → Tm 2 (n + 2)
  | 0 => Tm.transport TailTy (# 1) (# 0) ⋆
  | 1 => Tm.transport TailTy (# 1) (pr₂ (pr₂ (pr₂ # 0))) (pr₁ (pr₁ (pr₂ (pr₂ # 0))))

@[expose]
public def tail : Tm 2 n := ƛ N (Δ[1].recursor (TailTy # 1) tailMethod (succ # 0))

recursor_lemmas tail : Δ[1] (TailTy # 1) tailMethod in 2

@[tc_lemma]
public theorem tail_typed : Δ ∣ Γ ⊢ tail ∶ Π̶ N (Π̶ (Vec (succ # 0)) (Vec # 1)) := by
  tc

@[tc_lemma]
public theorem tail_cons (hm : Δ ∣ Γ ⊢ m ∶ N) (ha : Δ ∣ Γ ⊢ a ∶ N) (hv : Δ ∣ Γ ⊢ v ∶ Vec m) :
    Δ ∣ Γ ⊢ tail m (cons m a v) ≡ v ∶ Vec m := by
  tc

@[expose]
public def AppTy (j : Tm 2 n) : Tm 2 n := Π̶ N (Π̶ (Vec # 0) (Vec (add ⇡ ⇡ j # 1)))

@[expose]
public def AppFam : Tm 2 n := ƛ N (AppTy # 0)

@[expose]
public def appendNil : Tm 2 n := ƛ N (ƛ (Vec # 0) (# 0))

@[expose]
public def appendCons (m a ih k : Tm 2 n) : Tm 2 n :=
  ƛ (Vec k) (cons (add ⇡ m ⇡ k) ⇡ a (⇡ ih ⇡ k # 0))

@[expose]
public def appendStep (m a ih : Tm 2 n) : Tm 2 n := ƛ N (appendCons ⇡ m ⇡ a ⇡ ih # 0)

@[expose]
public def appendMethod : Fin 2 → Tm 2 (n + 2)
  | 0 => Tm.transport AppFam (# 1) (# 0) appendNil
  | 1 => Tm.transport AppFam (# 1) (pr₂ (pr₂ (pr₂ # 0)))
      (appendStep (pr₁ # 0) (pr₁ (pr₂ # 0)) (pr₂ (pr₁ (pr₂ (pr₂ # 0)))))

@[expose]
public def append : Tm 2 n := Δ[1].recursor (AppTy # 1) appendMethod

term_lemmas appTy : AppTy j in 2
term_lemmas appFam : AppFam in 2
term_lemmas appendNil : appendNil in 2
term_lemmas appendCons : appendCons x a ih k in 2
term_lemmas appendStep : appendStep x a ih in 2
recursor_lemmas append : Δ[1] (AppTy # 1) appendMethod in 2
term_lemmas append : append in 2

@[tc_lemma]
theorem appFam_app (hj : Δ ∣ Γ ⊢ j ∶ N) : Δ ∣ Γ ⊢ AppFam j ≡ AppTy j ∶ 𝓤 0 := by
  tc

@[tc_lemma]
theorem appendMethod_typed (k : Fin 2) :
    Δ ∣ Γ ∷ N ∷ (Δ[1].body k [/ ⇡ (Δ[1].total (AppTy # 1)) , # 0 ])
      ⊢ appendMethod k ∶ Δ[1].methodTy k (AppTy # 1) := by
  tc

@[tc_lemma]
public theorem append_typed : Δ ∣ Γ ⊢ append ∶ Π̶ N (Π̶ (Vec # 0) (AppTy # 1)) := by
  tc

@[tc_lemma]
theorem append_zero_nil : Δ ∣ Γ ⊢ append zero nil ≡ appendNil ∶ AppTy zero := by
  tc

@[tc_lemma]
theorem append_succ_cons (hm : Δ ∣ Γ ⊢ m ∶ N) (ha : Δ ∣ Γ ⊢ a ∶ N) (hv : Δ ∣ Γ ⊢ v ∶ Vec m) :
    Δ ∣ Γ ⊢ append (succ m) (cons m a v) ≡ appendStep m a (append m v) ∶ AppTy (succ m) := by
  tc

@[tc_lemma]
public theorem append_nil (hk : Δ ∣ Γ ⊢ k ∶ N) (hw : Δ ∣ Γ ⊢ w ∶ Vec k) :
    Δ ∣ Γ ⊢ append zero nil k w ≡ w ∶ Vec k := by
  tc

@[tc_lemma]
public theorem append_cons (hm : Δ ∣ Γ ⊢ m ∶ N) (ha : Δ ∣ Γ ⊢ a ∶ N) (hv : Δ ∣ Γ ⊢ v ∶ Vec m)
    (hk : Δ ∣ Γ ⊢ k ∶ N) (hw : Δ ∣ Γ ⊢ w ∶ Vec k) :
    Δ ∣ Γ ⊢ append (succ m) (cons m a v) k w ≡ cons (add m k) a (append m v k w)
      ∶ Vec (add (succ m) k) := by
  tc

end Vectors
