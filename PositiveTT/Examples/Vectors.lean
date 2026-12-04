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
public def zero : Tm (s + 1) n := Tm.ctor 0 0 ⋆

@[expose]
public def succ (x : Tm (s + 1) n) : Tm (s + 1) n := Tm.ctor 0 1 x

@[expose]
public def vecBody : Fin 2 → Tm 1 2
  | 0 => Id N # 0 zero
  | 1 => Σ̶ N (Σ̶ N (Σ̶ (# 3 # 1) (Id N # 3 (succ # 2))))

@[expose]
public def Δ : Sig 2 := (∅ ∷ ⟨0, ⊤̶, 2, natBody⟩) ∷ ⟨0, N, 2, vecBody⟩

public term_lemmas N : N in (s + 1)
public term_lemmas zero : zero in (s + 1)
public term_lemmas succ : succ x in (s + 1)

public theorem succ_congr (h : Δ ∣ Γ ⊢ x ≡ y ∶ N) : Δ ∣ Γ ⊢ succ x ≡ succ y ∶ N := by
  tc

public theorem Δ_wf : ⊢ Δ := by
  tc

@[expose]
public def AddTy : Tm 2 n := Π̶ N N

@[expose]
public def addMethod : Fin 2 → Tm 2 (n + 2)
  | 0 => ƛ # 0
  | 1 => ƛ (succ (pr₂ # 1 # 0))

@[expose]
public def add : Tm 2 n := Δ[0].recursor addMethod ⋆

public term_lemmas addTy : AddTy in 2
public recursor_lemmas add : (Δ[0]) addMethod in 2
public term_lemmas add : add in 2

public theorem add_typed : Δ ∣ Γ ⊢ add ∶ Π̶ N AddTy := by
  apply TC.recursor (P := AddTy)
  tc

public theorem add_congr (hx : Δ ∣ Γ ⊢ x ≡ x' ∶ N) (hy : Δ ∣ Γ ⊢ y ≡ y' ∶ N) :
    Δ ∣ Γ ⊢ add x y ≡ add x' y' ∶ N := by
  tc [add_typed]

public theorem add_zero_app : Δ ∣ Γ ⊢ add zero ≡ ƛ # 0 ∶ AddTy := by
  apply TC.iota (P := AddTy)
  tc

public theorem add_succ_app (hx : Δ ∣ Γ ⊢ x ∶ N) :
    Δ ∣ Γ ⊢ add (succ x) ≡ ƛ (succ (pr₂ ⇡ ⸨ x , add x ⸩ # 0)) ∶ AddTy := by
  apply TC.iota (P := AddTy)
  tc [add_typed]

public theorem add_on_zero (hy : Δ ∣ Γ ⊢ y ∶ N) : Δ ∣ Γ ⊢ add zero y ≡ y ∶ N := by
  tc [add_zero_app]

public theorem add_on_succ (hx : Δ ∣ Γ ⊢ x ∶ N) (hy : Δ ∣ Γ ⊢ y ∶ N) :
    Δ ∣ Γ ⊢ add (succ x) y ≡ succ (add x y) ∶ N := by
  tc [add_typed, add_succ_app]

@[expose]
public def Vec (j : Tm 2 n) : Tm 2 n := μ 1 j

@[expose]
public def VecFam (j : Tm 2 n) : Tm 2 n := ƛ (μ 1 # 0) j

@[expose]
public def nil : Tm 2 n := Tm.ctor 1 0 refl

@[expose]
public def consArg (m a v : Tm 2 n) : Tm 2 n := ⸨ m , ⸨ a , ⸨ v , refl ⸩ ⸩ ⸩

@[expose]
public def cons (m a v : Tm 2 n) : Tm 2 n := Tm.ctor 1 1 (consArg m a v)

public term_lemmas vec : Vec j in 2
public term_lemmas vecFam : VecFam j in 2
public term_lemmas consArg : consArg x a v in 2
public term_lemmas cons : cons x a v in 2

public theorem vec_typed (hj : Δ ∣ Γ ⊢ j ∶ N) : Δ ∣ Γ ⊢ Vec j ∶ 𝓤 0 := by
  tc

public theorem vecFam_defEq (hj : Δ ∣ Γ ⊢ j ∶ N) : Δ ∣ Γ ⊢ VecFam j ≡ Vec j ∶ 𝓤 0 := by
  tc

public theorem nil_typed : Δ ∣ Γ ⊢ nil ∶ Vec zero := by
  tc

public theorem consTail_congr (hm : Δ ∣ Γ ⊢ m ≡ m' ∶ N) (hv : Δ ∣ Γ ⊢ v ≡ v' ∶ Vec m) :
    Δ ∣ Γ ⊢ ⸨ v , refl ⸩ ≡ ⸨ v' , refl ⸩
      ∶ Σ̶ (VecFam m) (Id N ⇡ (succ m) (succ ⇡ m)) := by
  tc [succ_congr, vecFam_defEq]

public theorem consRest_congr (hm : Δ ∣ Γ ⊢ m ≡ m' ∶ N) (ha : Δ ∣ Γ ⊢ a ≡ a' ∶ N)
    (hv : Δ ∣ Γ ⊢ v ≡ v' ∶ Vec m) :
    Δ ∣ Γ ⊢ ⸨ a , ⸨ v , refl ⸩ ⸩ ≡ ⸨ a' , ⸨ v' , refl ⸩ ⸩
      ∶ Σ̶ N (Σ̶ (VecFam ⇡ m) (Id N ⇡ ⇡ (succ m) (succ ⇡ ⇡ m))) := by
  tc [succ_congr, vecFam_defEq]

public theorem cons_congr (hm : Δ ∣ Γ ⊢ m ≡ m' ∶ N) (ha : Δ ∣ Γ ⊢ a ≡ a' ∶ N)
    (hv : Δ ∣ Γ ⊢ v ≡ v' ∶ Vec m) :
    Δ ∣ Γ ⊢ cons m a v ≡ cons m' a' v' ∶ Vec (succ m) := by
  tc

public theorem consArg_typed (hm : Δ ∣ Γ ⊢ m ∶ N) (ha : Δ ∣ Γ ⊢ a ∶ N) (hv : Δ ∣ Γ ⊢ v ∶ Vec m) :
    Δ ∣ Γ ⊢ consArg m a v ∶ Σ̶ N (Σ̶ N (Σ̶ (Vec # 1) (Id N ⇡ ⇡ ⇡ (succ m) (succ # 2)))) := by
  tc

public theorem consArg_fst (hm : Δ ∣ Γ ⊢ m ∶ N) (ha : Δ ∣ Γ ⊢ a ∶ N) (hv : Δ ∣ Γ ⊢ v ∶ Vec m) :
    Δ ∣ Γ ⊢ pr₁ (consArg m a v) ≡ m ∶ N := by
  tc [TC.refl_any]

public theorem consArg_rest (hm : Δ ∣ Γ ⊢ m ∶ N) (ha : Δ ∣ Γ ⊢ a ∶ N) (hv : Δ ∣ Γ ⊢ v ∶ Vec m) :
    Δ ∣ Γ ⊢ pr₂ (consArg m a v) ≡ ⸨ a , ⸨ v , refl ⸩ ⸩
      ∶ Σ̶ N (Σ̶ (VecFam ⇡ m) (Id N ⇡ ⇡ (succ m) (succ ⇡ ⇡ m))) := by
  tc [vecFam_defEq]

public theorem consArg_head (hm : Δ ∣ Γ ⊢ m ∶ N) (ha : Δ ∣ Γ ⊢ a ∶ N) (hv : Δ ∣ Γ ⊢ v ∶ Vec m) :
    Δ ∣ Γ ⊢ pr₁ (pr₂ (consArg m a v)) ≡ a ∶ N := by
  tc [TC.refl_any]

public theorem consArg_tail (hm : Δ ∣ Γ ⊢ m ∶ N) (ha : Δ ∣ Γ ⊢ a ∶ N) (hv : Δ ∣ Γ ⊢ v ∶ Vec m) :
    Δ ∣ Γ ⊢ pr₂ (pr₂ (consArg m a v)) ≡ ⸨ v , refl ⸩
      ∶ Σ̶ (VecFam m) (Id N ⇡ (succ m) (succ ⇡ m)) := by
  tc [succ_congr, vecFam_defEq, consRest_congr, consArg_rest]

public theorem consArg_vec (hm : Δ ∣ Γ ⊢ m ∶ N) (ha : Δ ∣ Γ ⊢ a ∶ N) (hv : Δ ∣ Γ ⊢ v ∶ Vec m) :
    Δ ∣ Γ ⊢ pr₁ (pr₂ (pr₂ (consArg m a v))) ≡ v ∶ Vec m := by
  tc [TC.refl_any]

public theorem consArg_eq (hm : Δ ∣ Γ ⊢ m ∶ N) (ha : Δ ∣ Γ ⊢ a ∶ N) (hv : Δ ∣ Γ ⊢ v ∶ Vec m) :
    Δ ∣ Γ ⊢ pr₂ (pr₂ (pr₂ (consArg m a v))) ≡ refl ∶ Id N (succ m) (succ m) := by
  tc [succ_congr, consArg_tail]

@[expose]
public def consUp (e : Fin Δ[1].arity → Tm 2 (n + 2)) (t : Tm 2 n) : Tm 2 n :=
  ⸨ pr₁ t , ⸨ pr₁ (pr₂ t) , ⸨ ⸨ pr₁ (pr₂ (pr₂ t)) ,
    Δ[1].recursor e (pr₁ t) (pr₁ (pr₂ (pr₂ t))) ⸩ , pr₂ (pr₂ (pr₂ t)) ⸩ ⸩ ⸩

@[expose]
public def lenMethod : Fin 2 → Tm 2 (n + 2)
  | 0 => zero
  | 1 => succ (pr₂ (pr₁ (pr₂ (pr₂ # 0))))

@[expose]
public def len : Tm 2 n := Δ[1].recursor lenMethod

public theorem len_typed : Δ ∣ Γ ⊢ len ∶ Π̶ N (Π̶ (μ 1 # 0) N) := by
  apply TC.recursor_fn (P := N)
  tc

public theorem len_nil : Δ ∣ Γ ⊢ len zero nil ≡ zero ∶ N := by
  apply TC.iota (P := N)
  tc

public theorem len_cons (hm : Δ ∣ Γ ⊢ m ∶ N) (ha : Δ ∣ Γ ⊢ a ∶ N) (hv : Δ ∣ Γ ⊢ v ∶ Vec m) :
    Δ ∣ Γ ⊢ len (succ m) (cons m a v) ≡ succ (len m v) ∶ N := by
  apply TC.iota (P := N)
  tc [len_typed, consArg_fst, consArg_head, consArg_vec, TC.refl_any]

@[expose]
public def headTyMethod : Fin 2 → Tm 2 (n + 2)
  | 0 => ⊤̶
  | 1 => N

@[expose]
public def HeadTy : Tm 2 n := Δ[0].recursor headTyMethod ⋆

public recursor_lemmas headTy : (Δ[0]) headTyMethod in 2
public term_lemmas headTy : HeadTy in 2

public theorem headTy_typed : Δ ∣ Γ ⊢ HeadTy ∶ Π̶ N (𝓤 0) := by
  apply TC.recursor (P := 𝓤 0)
  tc

public theorem headTy_zero : Δ ∣ Γ ⊢ HeadTy zero ≡ ⊤̶ ∶ 𝓤 0 := by
  apply TC.iota (P := 𝓤 0)
  tc

public theorem headTy_succ (hx : Δ ∣ Γ ⊢ x ∶ N) : Δ ∣ Γ ⊢ HeadTy (succ x) ≡ N ∶ 𝓤 0 := by
  apply TC.iota (P := 𝓤 0)
  tc

@[expose]
public def headMethod : Fin 2 → Tm 2 (n + 2)
  | 0 => Tm.transport # 0 ⋆
  | 1 => Tm.transport (pr₂ (pr₂ (pr₂ # 0))) (pr₁ (pr₂ # 0))

@[expose]
public def head : Tm 2 n := ƛ (Δ[1].recursor headMethod (succ # 0))

public recursor_lemmas head : (Δ[1]) headMethod in 2

public theorem headRecAny_typed (hm : Δ ∣ Γ ⊢ m ∶ N) :
    Δ ∣ Γ ⊢ Δ[1].recursor headMethod m ∶ Π̶ (Vec m) (HeadTy ⇡ m) := by
  apply TC.recursor (P := HeadTy # 1)
  tc [headTy_typed, headTy_zero, headTy_succ, DefEq.transport_typed (f := HeadTy)]

public theorem headRec_typed (hm : Δ ∣ Γ ⊢ m ∶ N) :
    Δ ∣ Γ ⊢ Δ[1].recursor headMethod (succ m) ∶ Π̶ (Vec (succ m)) N := by
  apply TC.recursor (P := HeadTy # 1)
  tc [headTy_typed, headTy_zero, headTy_succ, DefEq.transport_typed (f := HeadTy)]

public theorem head_typed : Δ ∣ Γ ⊢ head ∶ Π̶ N (Π̶ (Vec (succ # 0)) N) := by
  tc [headRec_typed]

public theorem head_cons (hm : Δ ∣ Γ ⊢ m ∶ N) (ha : Δ ∣ Γ ⊢ a ∶ N) (hv : Δ ∣ Γ ⊢ v ∶ Vec m) :
    Δ ∣ Γ ⊢ head m (cons m a v) ≡ a ∶ N := by
  tc [headRec_typed]
  apply TC.iota (P := HeadTy # 1)
  tc [headTy_typed, headTy_zero, headTy_succ, headRecAny_typed, DefEq.transport_typed (f := HeadTy),
    DefEq.transport_of_refl (f := HeadTy) (a := succ m), consArg_typed,
    consArg_fst, consArg_head, consArg_vec, consArg_eq]

@[expose]
public def tailTyMethod : Fin 2 → Tm 2 (n + 2)
  | 0 => ⊤̶
  | 1 => Vec (pr₁ # 0)

@[expose]
public def TailTy : Tm 2 n := Δ[0].recursor tailTyMethod ⋆

public recursor_lemmas tailTy : (Δ[0]) tailTyMethod in 2
public term_lemmas tailTy : TailTy in 2

public theorem tailTy_typed : Δ ∣ Γ ⊢ TailTy ∶ Π̶ N (𝓤 0) := by
  apply TC.recursor (P := 𝓤 0)
  tc

public theorem tailTy_zero : Δ ∣ Γ ⊢ TailTy zero ≡ ⊤̶ ∶ 𝓤 0 := by
  apply TC.iota (P := 𝓤 0)
  tc

public theorem tailTy_succ (hx : Δ ∣ Γ ⊢ x ∶ N) : Δ ∣ Γ ⊢ TailTy (succ x) ≡ Vec x ∶ 𝓤 0 := by
  apply TC.iota (P := 𝓤 0)
  tc [tailTy_typed]

@[expose]
public def tailMethod : Fin 2 → Tm 2 (n + 2)
  | 0 => Tm.transport # 0 ⋆
  | 1 => Tm.transport (pr₂ (pr₂ (pr₂ # 0))) (pr₁ (pr₁ (pr₂ (pr₂ # 0))))

@[expose]
public def tail : Tm 2 n := ƛ (Δ[1].recursor tailMethod (succ # 0))

public recursor_lemmas tail : (Δ[1]) tailMethod in 2

public theorem tailRecAny_typed (hm : Δ ∣ Γ ⊢ m ∶ N) :
    Δ ∣ Γ ⊢ Δ[1].recursor tailMethod m ∶ Π̶ (Vec m) (TailTy ⇡ m) := by
  apply TC.recursor (P := TailTy # 1)
  tc [tailTy_typed, tailTy_zero, tailTy_succ, DefEq.transport_typed (f := TailTy)]

public theorem tailRec_typed (hm : Δ ∣ Γ ⊢ m ∶ N) :
    Δ ∣ Γ ⊢ Δ[1].recursor tailMethod (succ m) ∶ Π̶ (Vec (succ m)) (Vec ⇡ m) := by
  apply TC.recursor (P := TailTy # 1)
  tc [tailTy_typed, tailTy_zero, tailTy_succ, DefEq.transport_typed (f := TailTy)]

public theorem tail_typed : Δ ∣ Γ ⊢ tail ∶ Π̶ N (Π̶ (Vec (succ # 0)) (Vec # 1)) := by
  tc [tailRec_typed]

public theorem tail_cons (hm : Δ ∣ Γ ⊢ m ∶ N) (ha : Δ ∣ Γ ⊢ a ∶ N) (hv : Δ ∣ Γ ⊢ v ∶ Vec m) :
    Δ ∣ Γ ⊢ tail m (cons m a v) ≡ v ∶ Vec m := by
  tc [tailRec_typed]
  apply TC.iota (P := TailTy # 1)
  tc [tailTy_typed, tailTy_zero, tailTy_succ, tailRecAny_typed, DefEq.transport_typed (f := TailTy),
    DefEq.transport_of_refl (f := TailTy) (a := succ m), consArg_typed,
    consArg_fst, consArg_head, consArg_vec, consArg_eq]

@[expose]
public def AppTy (j : Tm 2 n) : Tm 2 n := Π̶ N (Π̶ (Vec # 0) (Vec (add ⇡ ⇡ j # 1)))

@[expose]
public def AppFam : Tm 2 n := ƛ (AppTy # 0)

@[expose]
public def appendNil : Tm 2 n := ƛ (ƛ # 0)

@[expose]
public def appendCons (m a ih k : Tm 2 n) : Tm 2 n :=
  ƛ (cons (add ⇡ m ⇡ k) ⇡ a (⇡ ih ⇡ k # 0))

@[expose]
public def appendStep (m a ih : Tm 2 n) : Tm 2 n := ƛ (appendCons ⇡ m ⇡ a ⇡ ih # 0)

@[expose]
public def appendMethod : Fin 2 → Tm 2 (n + 2)
  | 0 => Tm.transport # 0 appendNil
  | 1 => Tm.transport (pr₂ (pr₂ (pr₂ # 0)))
      (appendStep (pr₁ # 0) (pr₁ (pr₂ # 0)) (pr₂ (pr₁ (pr₂ (pr₂ # 0)))))

@[expose]
public def append : Tm 2 n := Δ[1].recursor appendMethod

public term_lemmas appTy : AppTy j in 2
public term_lemmas appFam : AppFam in 2
public term_lemmas appendNil : appendNil in 2
public term_lemmas appendCons : appendCons x a ih k in 2
public term_lemmas appendStep : appendStep x a ih in 2
public recursor_lemmas append : (Δ[1]) appendMethod in 2
public term_lemmas append : append in 2

public theorem appTy_typed (hj : Δ ∣ Γ ⊢ j ∶ N) : Δ ∣ Γ ⊢ AppTy j ∶ 𝓤 0 := by
  tc [add_congr]

public theorem appFam_typed : Δ ∣ Γ ⊢ AppFam ∶ Π̶ N (𝓤 0) := by
  tc [add_congr]

public theorem appFam_app (hj : Δ ∣ Γ ⊢ j ∶ N) : Δ ∣ Γ ⊢ AppFam j ≡ AppTy j ∶ 𝓤 0 := by
  tc [add_congr, appTy_typed]

public theorem appendNil_typed : Δ ∣ Γ ⊢ appendNil ∶ AppTy zero := by
  tc [add_congr, add_on_zero]

public theorem appendCons_congr (hm : Δ ∣ Γ ⊢ m ≡ m' ∶ N) (ha : Δ ∣ Γ ⊢ a ≡ a' ∶ N)
    (hih : Δ ∣ Γ ⊢ ih ≡ ih' ∶ AppTy m) (hk : Δ ∣ Γ ⊢ k ≡ k' ∶ N) :
    Δ ∣ Γ ⊢ appendCons m a ih k ≡ appendCons m' a' ih' k' ∶ Π̶ (Vec k) (Vec (succ (add ⇡ m ⇡ k))) := by
  tc [add_typed]

public theorem appendStep_congr (hm : Δ ∣ Γ ⊢ m ≡ m' ∶ N) (ha : Δ ∣ Γ ⊢ a ≡ a' ∶ N)
    (hih : Δ ∣ Γ ⊢ ih ≡ ih' ∶ AppTy m) :
    Δ ∣ Γ ⊢ appendStep m a ih ≡ appendStep m' a' ih' ∶ AppTy (succ m) := by
  tc [add_typed, add_on_succ, appendCons_congr]

public theorem appendMethod_typed (k : Fin 2) :
    Δ ∣ Γ ∷ N ∷ (Δ[1].body k [/ ⇡ (Δ[1].total (AppTy # 1)) , # 0 ])
      ⊢ appendMethod k ∶ Δ[1].methodTy k (AppTy # 1) := by
  tc [add_typed, add_on_zero, add_on_succ, appendStep_congr, appFam_app, DefEq.transport_typed (f := AppFam)]

public theorem append_typed : Δ ∣ Γ ⊢ append ∶ Π̶ N (Π̶ (μ 1 # 0) (AppTy # 1)) := by
  apply TC.recursor_fn (Δ := Δ) (c := 1) (P := AppTy # 1) (he := appendMethod_typed)
  tc [add_typed]

public theorem append_zero_nil : Δ ∣ Γ ⊢ append zero nil ≡ appendNil ∶ AppTy zero := by
  apply TC.iota (Δ := Δ) (c := 1) (P := AppTy # 1) (he := appendMethod_typed)
  tc [add_typed, add_on_zero, appendNil_typed, appFam_typed, appFam_app,
    DefEq.transport_of_refl (f := AppFam) (a := zero)]

public theorem append_nil (hk : Δ ∣ Γ ⊢ k ∶ N) (hw : Δ ∣ Γ ⊢ w ∶ Vec k) :
    Δ ∣ Γ ⊢ append zero nil k w ≡ w ∶ Vec k := by
  tc [append_zero_nil, add_on_zero]

public theorem append_succ_cons (hm : Δ ∣ Γ ⊢ m ∶ N) (ha : Δ ∣ Γ ⊢ a ∶ N) (hv : Δ ∣ Γ ⊢ v ∶ Vec m) :
    Δ ∣ Γ ⊢ append (succ m) (cons m a v) ≡ appendStep m a (append m v) ∶ AppTy (succ m) := by
  apply TC.iota (Δ := Δ) (c := 1) (i := succ m) (a := consArg m a v) (P := AppTy # 1)
    (he := appendMethod_typed)
  tc [add_typed, add_on_succ, appFam_typed, appFam_app, append_typed, appendStep_congr,
    DefEq.transport_of_refl (f := AppFam) (a := succ m), consArg_typed, consArg_fst, consArg_head,
    consArg_vec, consArg_eq]

public theorem append_cons (hm : Δ ∣ Γ ⊢ m ∶ N) (ha : Δ ∣ Γ ⊢ a ∶ N) (hv : Δ ∣ Γ ⊢ v ∶ Vec m)
    (hk : Δ ∣ Γ ⊢ k ∶ N) (hw : Δ ∣ Γ ⊢ w ∶ Vec k) :
    Δ ∣ Γ ⊢ append (succ m) (cons m a v) k w ≡ cons (add m k) a (append m v k w)
      ∶ Vec (add (succ m) k) := by
  tc [append_typed, append_succ_cons, add_typed, add_on_succ, appendStep_congr, appendCons_congr]

end Vectors
