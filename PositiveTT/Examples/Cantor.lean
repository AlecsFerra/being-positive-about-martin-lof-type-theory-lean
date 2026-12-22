module

public import PositiveTT.Typing.Typing
import PositiveTT.Examples.Util
import PositiveTT.Tactic.TypeChecker
import PositiveTT.Model.Realizability.Consistency
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties
import PositiveTT.Typing.Substitution

open Realizability

namespace Cantor

@[expose]
public def decBody : Fin 2 → Tm 2 2
  | 0 => # 0
  | 1 => Π̶ (# 0) (μ 0 ⋆)

@[expose]
public def tBody : Fin 1 → Tm 3 2
  | 0 => Π̶ (Π̶ (# 1 ⋆) (μ 1 ⋆)) (μ 1 ⋆)

@[expose]
public def Δ : Sig 4 :=
  ∅ ∷ ⟨0, ⊤̶, 0, (Fin.elim0)⟩ ∷ ⟨0, ⊤̶, 2, (fun _ => ⊤̶)⟩ ∷ ⟨1, 𝓤 0, 2, decBody⟩ ∷ ⟨0, ⊤̶, 1, tBody⟩

public theorem Δ_wf : ⊢ Δ := by
  tc

@[expose]
public def Emp : Tm 4 n := μ 0 ⋆

def Two : Tm 4 n := μ 1 ⋆

def tt : Tm 4 n := Tm.ctor 1 0 ⋆

def ff : Tm 4 n := Tm.ctor 1 1 ⋆

@[expose]
public def Dec (A : Tm 4 n) : Tm 4 n := μ 2 A

def T : Tm 4 n := μ 3 ⋆

def Pred : Tm 4 n := Π̶ T Two

term_lemmas emp : Emp in 4
term_lemmas two : Two in 4
term_lemmas tt : tt in 4
term_lemmas ff : ff in 4
term_lemmas dec : Dec A in 4
term_lemmas T : T in 4
term_lemmas pred : Pred in 4

theorem emp_typed : Δ ∣ Γ ⊢ Emp ∶ 𝓤 0 := by
  tc

theorem two_typed : Δ ∣ Γ ⊢ Two ∶ 𝓤 0 := by
  tc

theorem T_typed : Δ ∣ Γ ⊢ T ∶ 𝓤 0 := by
  tc

theorem pred_typed : Δ ∣ Γ ⊢ Pred ∶ 𝓤 0 := by
  tc

theorem dec_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) : Δ ∣ Γ ⊢ Dec A ∶ 𝓤 1 := by
  tc

theorem tt_typed : Δ ∣ Γ ⊢ tt ∶ Two := by
  tc

theorem ff_typed : Δ ∣ Γ ⊢ ff ∶ Two := by
  tc

def absurd (e : Tm 4 n) : Tm 4 n := Tm.elim 0 0 Fin.elim0 ⋆ e

def codeMethod : Fin 2 → Tm 4 (n + 2)
  | 0 => ⊤̶
  | 1 => Emp

def code (b : Tm 4 n) : Tm 4 n := Tm.elim 1 2 codeMethod ⋆ b

def neqFT (e : Tm 4 n) : Tm 4 n := Tm.transport e ⋆

def testMethod : Fin 2 → Tm 4 (n + 2)
  | 0 => tt
  | 1 => ff

def test (j o : Tm 4 n) : Tm 4 n := Tm.elim 2 2 testMethod j o

@[simp] theorem absurd_subst (σ : Subst n m 4) (e : Tm 4 n) :
    (absurd e).subst σ = absurd (e.subst σ) := by
  simp [absurd]
  funext k
  exact k.elim0

method_lemmas codeMethod in 4
method_lemmas testMethod in 4
term_lemmas code : code b in 4
term_lemmas neqFT : neqFT e in 4
term_lemmas test : test j o in 4

theorem absurd_typed (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 ℓ) (he : Δ ∣ Γ ⊢ e ∶ Emp) :
    Δ ∣ Γ ⊢ absurd e ∶ C := by
  apply TC.elim (Δ := Δ) (c := 0) (P := ⇡ ⇡ C)
  tc

theorem codeMethod_typed (k : Fin 2) :
    Δ ∣ Γ ∷ ⊤̶ ∷ (Δ[1].body k [/ ⇡ (Δ[1].total (𝓤 0)) , # 0 ])
      ⊢ codeMethod k ∶ Δ[1].methodTy k (𝓤 0) := by
  tc

theorem code_congr (hb : Δ ∣ Γ ⊢ b ≡ b' ∶ Two) : Δ ∣ Γ ⊢ code b ≡ code b' ∶ 𝓤 0 := by
  apply TC.elim (Δ := Δ) (c := 1) (P := 𝓤 0) (he := codeMethod_typed)
  tc

theorem code_tt : Δ ∣ Γ ⊢ code tt ≡ ⊤̶ ∶ 𝓤 0 := by
  apply TC.elimβ (Δ := Δ) (c := 1) (P := 𝓤 0) (he := codeMethod_typed)
  tc

theorem code_ff : Δ ∣ Γ ⊢ code ff ≡ Emp ∶ 𝓤 0 := by
  apply TC.elimβ (Δ := Δ) (c := 1) (P := 𝓤 0) (he := codeMethod_typed)
  tc

theorem codeFam_typed : Δ ∣ Γ ⊢ ƛ (code # 0) ∶ Π̶ Two (𝓤 0) := by
  tc [code_congr]

theorem codeFam_app (hb : Δ ∣ Γ ⊢ b ∶ Two) : Δ ∣ Γ ⊢ (ƛ (code # 0)) b ≡ code b ∶ 𝓤 0 := by
  tc [code_congr]

theorem neqFT_typed (he : Δ ∣ Γ ⊢ e ∶ Id Two ff tt) : Δ ∣ Γ ⊢ neqFT e ∶ Emp := by
  tc [DefEq.transport_typed (f := ƛ (code # 0)), codeFam_app, code_congr, code_tt, code_ff]

def yes (u : Tm 4 n) : Tm 4 n := Tm.ctor 2 0 u

def no (u : Tm 4 n) : Tm 4 n := Tm.ctor 2 1 u

term_lemmas yes : yes u in 4
term_lemmas no : no u in 4

theorem yes_typed (hj : Δ ∣ Γ ⊢ j ∶ 𝓤 0) (hu : Δ ∣ Γ ⊢ u ∶ j) : Δ ∣ Γ ⊢ yes u ∶ Dec j := by
  tc

theorem testMethod_typed (k : Fin 2) :
    Δ ∣ Γ ∷ Δ[2].indexTy ∷ (Δ[2].body k [/ ⇡ (Δ[2].total Two) , # 0 ])
      ⊢ testMethod k ∶ Δ[2].methodTy k Two := by
  tc

theorem test_congr (hj : Δ ∣ Γ ⊢ j ≡ j' ∶ 𝓤 0) (ho : Δ ∣ Γ ⊢ o ≡ o' ∶ Dec j) :
    Δ ∣ Γ ⊢ test j o ≡ test j' o' ∶ Two := by
  apply TC.elim (Δ := Δ) (c := 2) (P := Two) (he := testMethod_typed)
  tc

theorem test_typed (hj : Δ ∣ Γ ⊢ j ∶ 𝓤 0) (ho : Δ ∣ Γ ⊢ o ∶ Dec j) :
    Δ ∣ Γ ⊢ test j o ∶ Two := by
  tc [test_congr]

theorem test_yes (hj : Δ ∣ Γ ⊢ j ∶ 𝓤 0) (hu : Δ ∣ Γ ⊢ u ∶ j) :
    Δ ∣ Γ ⊢ test j (yes u) ≡ tt ∶ Two := by
  apply TC.elimβ (Δ := Δ) (c := 2) (P := Two) (he := testMethod_typed)
  tc

theorem test_no (hj : Δ ∣ Γ ⊢ j ∶ 𝓤 0) (hn : Δ ∣ Γ ⊢ u ∶ Π̶ j Emp) :
    Δ ∣ Γ ⊢ test j (no u) ≡ ff ∶ Two := by
  apply TC.elimβ (Δ := Δ) (c := 2) (P := Two) (he := testMethod_typed)
  tc

theorem idTwo_congr (ha : Δ ∣ Γ ⊢ a ≡ a' ∶ Two) (hb : Δ ∣ Γ ⊢ b ≡ b' ∶ Two) :
    Δ ∣ Γ ⊢ Id Two a b ≡ Id Two a' b' ∶ 𝓤 0 := by
  tc

def PredB : Tm 4 n := Π̶ Pred Two

def fold (z : Tm 4 n) : Tm 4 n := Tm.ctor 3 0 z

def TFam : Tm 4 n := ƛ (μ 3 # 0) ⋆

def TTotal : Tm 4 n := Δ[3].total PredB ⋆

def precompFst (y : Tm 4 n) : Tm 4 n := ƛ (⇡ y (pr₁ # 0))

def unfoldMethod : Fin 1 → Tm 4 (n + 2)
  | 0 => ƛ (# 1 (precompFst # 0))

def unfold : Tm 4 n := Δ[3].recursor unfoldMethod ⋆

def pairUnfold (c : Tm 4 n) : Tm 4 n := ⸨ c , unfold c ⸩

def precompPairUnfold (k : Tm 4 n) : Tm 4 n := ƛ (⇡ k (pairUnfold # 0))

term_lemmas predB : PredB in 4
term_lemmas fold : fold z in 4
term_lemmas tFam : TFam in 4
term_lemmas tTotal : TTotal in 4
term_lemmas precompFst : precompFst y in 4
recursor_lemmas unfold : Δ[3] unfoldMethod in 4
term_lemmas unfold : unfold in 4
term_lemmas pairUnfold : pairUnfold c in 4
term_lemmas precompPairUnfold : precompPairUnfold k in 4

theorem predB_typed : Δ ∣ Γ ⊢ PredB ∶ 𝓤 0 := by
  tc

theorem tFam_defEq : Δ ∣ Γ ⊢ TFam ≡ T ∶ 𝓤 0 := by
  tc

theorem predB_defEq : Δ ∣ Γ ⊢ PredB ≡ Π̶ (Π̶ TFam Two) Two ∶ 𝓤 0 := by
  tc

theorem fold_congr (hz : Δ ∣ Γ ⊢ z ≡ z' ∶ PredB) : Δ ∣ Γ ⊢ fold z ≡ fold z' ∶ T := by
  tc

theorem fold_typed (hz : Δ ∣ Γ ⊢ z ∶ PredB) : Δ ∣ Γ ⊢ fold z ∶ T := by
  tc

theorem tTotal_defEq : Δ ∣ Γ ⊢ TTotal ≡ Σ̶ T PredB ∶ 𝓤 0 := by
  tc

theorem precompFst_typed (hy : Δ ∣ Γ ⊢ y ∶ Pred) :
    Δ ∣ Γ ⊢ precompFst y ∶ Π̶ TTotal Two := by
  tc

theorem unfoldMethod_typed (k : Fin 1) :
    Δ ∣ Γ ∷ ⊤̶ ∷ (Δ[3].body k [/ ⇡ (Δ[3].total PredB) , # 0 ])
      ⊢ unfoldMethod k ∶ Δ[3].methodTy k PredB := by
  tc

theorem unfold_typed : Δ ∣ Γ ⊢ unfold ∶ Π̶ T PredB := by
  apply TC.recursor (P := PredB)
  tc

theorem pairUnfold_typed (hc : Δ ∣ Γ ⊢ c ∶ T) : Δ ∣ Γ ⊢ pairUnfold c ∶ TTotal := by
  tc [unfold_typed]

theorem precompPairUnfold_typed (hk : Δ ∣ Γ ⊢ k ∶ Π̶ TTotal Two) :
    Δ ∣ Γ ⊢ precompPairUnfold k ∶ Pred := by
  tc [pairUnfold_typed]

theorem precompFst_pairUnfold (hy : Δ ∣ Γ ⊢ y ∶ Pred) (hc : Δ ∣ Γ ⊢ c ∶ T) :
    Δ ∣ Γ ⊢ precompFst y (pairUnfold c) ≡ y c ∶ Two := by
  tc [unfold_typed]

theorem precompPairUnfold_precompFst (hy : Δ ∣ Γ ⊢ y ∶ Pred) :
    Δ ∣ Γ ⊢ precompPairUnfold (precompFst y) ≡ y ∶ Pred := by
  tc [precompFst_pairUnfold]

theorem up_fold (h : 0 < Δ[3].arity) (z : Tm 4 n) :
    Δ[3].map ⟨0, h⟩ unfoldMethod ⋆ z = ƛ (⇡ z (precompPairUnfold # 0)) := by
  tc [precompPairUnfold, pairUnfold, unfold]

theorem unfold_fold (hz : Δ ∣ Γ ⊢ z ∶ PredB) : Δ ∣ Γ ⊢ unfold (fold z) ≡ z ∶ PredB := by
  apply TC.iota (Δ := Δ) (c := 3) (P := PredB) (he := unfoldMethod_typed)
  tc [up_fold, precompFst_typed, precompPairUnfold_typed, precompPairUnfold_precompFst]

def selfMotive : Tm 4 (n + 2) := Π̶ (# 1) (Id Two (test (# 2) (# 1)) tt)

def selfMethod : Fin 2 → Tm 4 (n + 2)
  | 0 => ƛ refl
  | 1 => ƛ (absurd (# 1 # 0))

def fromMotive : Tm 4 (n + 2) := Π̶ (Id Two (test (# 1) (# 0)) tt) (# 2)

def fromMethod : Fin 2 → Tm 4 (n + 2)
  | 0 => ƛ (# 1)
  | 1 => ƛ (absurd (neqFT (# 0)))

theorem selfMethod_typed (k : Fin 2) :
    Δ ∣ Γ ∷ Δ[2].indexTy ∷ (Δ[2].body k [/ ⇡ (Δ[2].total selfMotive) , # 0 ])
      ⊢ selfMethod k ∶ Δ[2].methodTy k selfMotive := by
  tc [absurd_typed, test_congr, test_yes]

theorem fromMethod_typed (k : Fin 2) :
    Δ ∣ Γ ∷ Δ[2].indexTy ∷ (Δ[2].body k [/ ⇡ (Δ[2].total fromMotive) , # 0 ])
      ⊢ fromMethod k ∶ Δ[2].methodTy k fromMotive := by
  tc [absurd_typed, neqFT_typed, test_congr, test_no]

theorem selfElim_typed (hj : Δ ∣ Γ ⊢ j ∶ 𝓤 0) (ho : Δ ∣ Γ ⊢ o ∶ Dec j) :
    Δ ∣ Γ ⊢ Tm.elim 2 Δ[2].arity selfMethod j o ∶ selfMotive [/ j , o ] := by
  apply TC.elim (Δ := Δ) (c := 2) (P := selfMotive) (he := selfMethod_typed)
  tc [test_congr]

theorem fromElim_typed (hj : Δ ∣ Γ ⊢ j ∶ 𝓤 0) (ho : Δ ∣ Γ ⊢ o ∶ Dec j) :
    Δ ∣ Γ ⊢ Tm.elim 2 Δ[2].arity fromMethod j o ∶ fromMotive [/ j , o ] := by
  apply TC.elim (Δ := Δ) (c := 2) (P := fromMotive) (he := fromMethod_typed)
  tc [test_congr]

theorem fiber_typed (hq : Δ ∣ Γ ⊢ q ∶ Pred) :
    Δ ∣ Γ ⊢ ƛ (Id Two (unfold # 0 (⇡ q)) tt) ∶ Π̶ T (𝓤 0) := by
  tc [unfold_typed]

theorem fiber_app (hq : Δ ∣ Γ ⊢ q ∶ Pred) (hc : Δ ∣ Γ ⊢ c ∶ T) :
    Δ ∣ Γ ⊢ (ƛ (Id Two (unfold # 0 (⇡ q)) tt)) c ≡ Id Two (unfold c q) tt ∶ 𝓤 0 := by
  tc [unfold_typed]

def mainMotive : Tm 4 (n + 2) :=
  Π̶ Two (Π̶ (Π̶ (# 2) (Π̶ (Id Two tt (# 1)) Emp))
    (Π̶ (Π̶ (Id Two ff (# 1)) (# 4)) (Π̶ (Id Two (test (# 4) (# 3)) (# 2)) Emp)))

def mainMethod : Fin 2 → Tm 4 (n + 2)
  | 0 => ƛ (ƛ (ƛ (ƛ (# 2 # 4 # 0))))
  | 1 => ƛ (ƛ (ƛ (ƛ (# 4 (# 1 # 0)))))

theorem mainMethod_typed (k : Fin 2) :
    Δ ∣ Γ ∷ Δ[2].indexTy ∷ (Δ[2].body k [/ ⇡ (Δ[2].total mainMotive) , # 0 ])
      ⊢ mainMethod k ∶ Δ[2].methodTy k mainMotive := by
  tc [test_yes, test_no]

theorem mainElim_typed (hj : Δ ∣ Γ ⊢ j ∶ 𝓤 0) (ho : Δ ∣ Γ ⊢ o ∶ Dec j) :
    Δ ∣ Γ ⊢ Tm.elim 2 Δ[2].arity mainMethod j o ∶ mainMotive [/ j , o ] := by
  apply TC.elim (Δ := Δ) (c := 2) (P := mainMotive) (he := mainMethod_typed)
  tc [test_congr]

theorem predFiber_typed (hc : Δ ∣ Γ ⊢ c ∶ T) :
    Δ ∣ Γ ⊢ ƛ (Id Two ff (# 0 (⇡ c))) ∶ Π̶ Pred (𝓤 0) := by
  tc

theorem predFiber_app (hc : Δ ∣ Γ ⊢ c ∶ T) (hp : Δ ∣ Γ ⊢ p ∶ Pred) :
    Δ ∣ Γ ⊢ (ƛ (Id Two ff (# 0 (⇡ c)))) p ≡ Id Two ff (p c) ∶ 𝓤 0 := by
  tc

theorem twoFiber_typed : Δ ∣ Γ ⊢ ƛ (Id Two ff (# 0)) ∶ Π̶ Two (𝓤 0) := by
  tc

theorem twoFiber_app (hb : Δ ∣ Γ ⊢ b ∶ Two) :
    Δ ∣ Γ ⊢ (ƛ (Id Two ff (# 0))) b ≡ Id Two ff b ∶ 𝓤 0 := by
  tc

@[expose]
public def Neg (A : Tm 4 n) : Tm 4 n := Π̶ A Emp

@[expose]
public def WeakLem : Tm 4 n := Π̶ (𝓤 0) (Dec (Neg # 0))

term_lemmas neg : Neg A in 4
term_lemmas weakLem : WeakLem in 4

theorem neg_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) : Δ ∣ Γ ⊢ Neg A ∶ 𝓤 0 := by
  tc

theorem weakLem_typed : Δ ∣ Γ ⊢ WeakLem ∶ 𝓤 1 := by
  tc

theorem decide_typed (hw : Δ ∣ Γ ⊢ w ∶ WeakLem) (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) :
    Δ ∣ Γ ⊢ test (Neg A) (w A) ∶ Two := by
  tc [test_typed]

def chi (w p : Tm 4 n) : Tm 4 n :=
  ƛ (test (Neg (Neg (Id Pred # 0 (⇡ p)))) (⇡ w (Neg (Id Pred # 0 (⇡ p)))))

def inj (w p : Tm 4 n) : Tm 4 n := fold (chi w p)

term_lemmas chi : chi w p in 4
term_lemmas inj : inj w p in 4

theorem chi_typed (hw : Δ ∣ Γ ⊢ w ∶ WeakLem) (hp : Δ ∣ Γ ⊢ p ∶ Pred) :
    Δ ∣ Γ ⊢ chi w p ∶ PredB := by
  tc [decide_typed]

theorem chi_app (hw : Δ ∣ Γ ⊢ w ∶ WeakLem) (hp : Δ ∣ Γ ⊢ p ∶ Pred) (hq : Δ ∣ Γ ⊢ q ∶ Pred) :
    Δ ∣ Γ ⊢ chi w p q ≡ test (Neg (Neg (Id Pred q p))) (w (Neg (Id Pred q p))) ∶ Two := by
  tc [decide_typed]

theorem inj_typed (hw : Δ ∣ Γ ⊢ w ∶ WeakLem) (hp : Δ ∣ Γ ⊢ p ∶ Pred) : Δ ∣ Γ ⊢ inj w p ∶ T := by
  tc [chi_typed]

def selfTm (w q : Tm 4 n) : Tm 4 n :=
  Tm.elim 2 Δ[2].arity selfMethod (Neg (Neg (Id Pred q q))) (w (Neg (Id Pred q q))) (ƛ (# 0 refl))

def fromTm (w q p h : Tm 4 n) : Tm 4 n :=
  Tm.elim 2 Δ[2].arity fromMethod (Neg (Neg (Id Pred q p))) (w (Neg (Id Pred q p))) h

def injEq (w p q h : Tm 4 n) : Tm 4 n :=
  fromTm w q p (Tm.transport h (selfTm w q))

theorem selfTm_typed (hw : Δ ∣ Γ ⊢ w ∶ WeakLem) (hq : Δ ∣ Γ ⊢ q ∶ Pred) :
    Δ ∣ Γ ⊢ selfTm w q ∶ Id Two (chi w q q) tt := by
  tc [test_congr, selfElim_typed]

theorem fromTm_typed (hw : Δ ∣ Γ ⊢ w ∶ WeakLem) (hp : Δ ∣ Γ ⊢ p ∶ Pred) (hq : Δ ∣ Γ ⊢ q ∶ Pred)
    (hh : Δ ∣ Γ ⊢ h ∶ Id Two (chi w p q) tt) :
    Δ ∣ Γ ⊢ fromTm w q p h ∶ Neg (Neg (Id Pred q p)) := by
  tc [test_congr, fromElim_typed]

theorem unfold_inj (hw : Δ ∣ Γ ⊢ w ∶ WeakLem) (hp : Δ ∣ Γ ⊢ p ∶ Pred) (hq : Δ ∣ Γ ⊢ q ∶ Pred) :
    Δ ∣ Γ ⊢ unfold (inj w p) q ≡ chi w p q ∶ Two := by
  tc [test_congr, unfold_fold]

theorem injEq_typed (hw : Δ ∣ Γ ⊢ w ∶ WeakLem) (hp : Δ ∣ Γ ⊢ p ∶ Pred) (hq : Δ ∣ Γ ⊢ q ∶ Pred)
    (hh : Δ ∣ Γ ⊢ h ∶ Id T (inj w p) (inj w q)) :
    Δ ∣ Γ ⊢ injEq w p q h ∶ Neg (Neg (Id Pred q p)) := by
  tc [test_congr, fromTm_typed, selfTm_typed,
    DefEq.transport_typed (f := ƛ (Id Two (unfold # 0 (⇡ q)) tt)), fiber_typed, fiber_app,
    unfold_inj]

def S (w t : Tm 4 n) : Tm 4 n :=
  Σ̶ Pred (Σ̶ (Id T (inj (⇡ w) (# 0)) (⇡ t)) (Id Two ff (# 1 (⇡ ⇡ t))))

def d (w : Tm 4 n) : Tm 4 n :=
  ƛ (test (Neg (Neg (S (⇡ w) (# 0)))) (⇡ w (Neg (S (⇡ w) (# 0)))))

term_lemmas S : S w t in 4
term_lemmas d : d w in 4

theorem S_inner_typed (hw : Δ ∣ Γ ⊢ w ∶ WeakLem) (ht : Δ ∣ Γ ⊢ t ∶ T) :
    Δ ∣ Γ ∷ Pred ⊢ Id T (inj (⇡ w) (# 0)) (⇡ t) ∶ 𝓤 0 := by
  tc [inj_typed]

theorem S_typed (hw : Δ ∣ Γ ⊢ w ∶ WeakLem) (ht : Δ ∣ Γ ⊢ t ∶ T) : Δ ∣ Γ ⊢ S w t ∶ 𝓤 0 := by
  tc [S_inner_typed]

theorem d_typed (hw : Δ ∣ Γ ⊢ w ∶ WeakLem) : Δ ∣ Γ ⊢ d w ∶ Pred := by
  tc [decide_typed, S_typed]

def yesBody (w s e : Tm 4 n) : Tm 4 n :=
  injEq w (pr₁ s) (d w) (pr₁ (pr₂ s))
    (ƛ (neqFT (Tm.transport (⇡ e) (Tm.transport (# 0) (pr₂ (pr₂ (⇡ s)))))))

def yesFn (w : Tm 4 n) : Tm 4 n := ƛ (ƛ (# 1 (ƛ (yesBody (⇡ ⇡ ⇡ w) (# 0) (# 1)))))

def mk (w : Tm 4 n) : Tm 4 n := ƛ (ƛ (# 0 ⸨ d (⇡ ⇡ w) , ⸨ refl , # 1 ⸩ ⸩))

def refute (w : Tm 4 n) : Tm 4 n :=
  Tm.elim 2 Δ[2].arity mainMethod (Neg (Neg (S w (inj w (d w)))))
    (w (Neg (S w (inj w (d w))))) (d w (inj w (d w))) (yesFn w) (mk w) refl

theorem yesBody_typed (hw : Δ ∣ Γ ⊢ w ∶ WeakLem) (hs : Δ ∣ Γ ⊢ s ∶ S w (inj w (d w)))
    (he : Δ ∣ Γ ⊢ e ∶ Id Two tt (d w (inj w (d w)))) : Δ ∣ Γ ⊢ yesBody w s e ∶ Emp := by
  tc [test_congr, neqFT_typed, injEq_typed, d_typed,
    DefEq.transport_typed (f := ƛ (Id Two ff (# 0 (⇡ ⇡ (inj w (d w)))))) (p := # 0),
    DefEq.transport_typed (f := ƛ (Id Two ff (# 0))) (a := tt), twoFiber_app]

theorem yesFn_typed (hw : Δ ∣ Γ ⊢ w ∶ WeakLem) :
    Δ ∣ Γ ⊢ yesFn w ∶ Π̶ (Neg (Neg (S w (inj w (d w)))))
      (Π̶ (Id Two tt (d (⇡ w) (inj (⇡ w) (d (⇡ w))))) Emp) := by
  tc [test_congr, yesBody_typed, inj_typed, S_typed, d_typed]

theorem mk_typed (hw : Δ ∣ Γ ⊢ w ∶ WeakLem) :
    Δ ∣ Γ ⊢ mk w ∶ Π̶ (Id Two ff (d w (inj w (d w))))
      (Neg (Neg (S (⇡ w) (inj (⇡ w) (d (⇡ w)))))) := by
  tc [test_congr, inj_typed, S_typed, d_typed]

theorem refute_typed (hw : Δ ∣ Γ ⊢ w ∶ WeakLem) : Δ ∣ Γ ⊢ refute w ∶ Emp := by
  tc [test_congr, mainElim_typed, yesFn_typed, mk_typed, inj_typed, S_typed, d_typed]

public def noWeakLem : Tm 4 n := ƛ (refute (# 0))

public theorem not_weakLem : Δ ∣ ∅ ⊢ noWeakLem ∶ Π̶ WeakLem Emp := by
  tc [refute_typed]

public theorem weakLem_not_derivable : ¬ ∃ t, Δ ∣ ∅ ⊢ t ∶ WeakLem :=
  fun ⟨_, ht⟩ => consistency_empty Δ_wf 0 rfl ⟨_, _, refute_typed ht⟩

namespace Choice

@[expose]
public def GlobalChoice : Tm 4 n := Π̶ (𝓤 0) (Dec # 0)

term_lemmas globalChoice : GlobalChoice in 4

theorem globalChoice_typed : Δ ∣ Γ ⊢ GlobalChoice ∶ 𝓤 1 := by
  tc

def choice (l : Tm 4 n) : Tm 4 n := ƛ (⇡ l (Neg # 0))

term_lemmas choice : choice l in 4

theorem choice_typed (hl : Δ ∣ Γ ⊢ l ∶ GlobalChoice) : Δ ∣ Γ ⊢ choice l ∶ WeakLem := by
  tc [neg_typed]

public def noGlobalChoice : Tm 4 n := ƛ (refute (choice (# 0)))

public theorem not_globalChoice : Δ ∣ ∅ ⊢ noGlobalChoice ∶ Π̶ GlobalChoice Emp := by
  tc [refute_typed, choice_typed, globalChoice_typed]

public theorem globalChoice_not_derivable : ¬ ∃ t, Δ ∣ ∅ ⊢ t ∶ GlobalChoice :=
  fun ⟨_, ht⟩ => consistency_empty Δ_wf 0 rfl ⟨_, _, refute_typed (choice_typed ht)⟩

def epsilonMotive : Tm 4 (n + 2) := Π̶ (Neg (Neg # 1)) # 2

def epsilonMethod : Fin 2 → Tm 4 (n + 2)
  | 0 => ƛ # 1
  | 1 => ƛ (absurd (# 0 # 1))

public def epsilon : Tm 4 n := ƛ (ƛ (ƛ (Tm.elim 2 Δ[2].arity epsilonMethod # 1 (# 2 # 1) # 0)))

theorem epsilonMethod_typed (k : Fin 2) :
    Δ ∣ Γ ∷ Δ[2].indexTy ∷ (Δ[2].body k [/ ⇡ (Δ[2].total epsilonMotive) , # 0 ])
      ⊢ epsilonMethod k ∶ Δ[2].methodTy k epsilonMotive := by
  tc [absurd_typed]

theorem epsilonElim_typed (hj : Δ ∣ Γ ⊢ j ∶ 𝓤 0) (ho : Δ ∣ Γ ⊢ o ∶ Dec j) :
    Δ ∣ Γ ⊢ Tm.elim 2 Δ[2].arity epsilonMethod j o ∶ epsilonMotive [/ j , o ] := by
  apply TC.elim (Δ := Δ) (c := 2) (P := epsilonMotive) (he := epsilonMethod_typed)
  tc

public theorem epsilon_typed :
    Δ ∣ ∅ ⊢ epsilon ∶ Π̶ GlobalChoice (Π̶ (𝓤 0) (Π̶ (Neg (Neg # 0)) # 1)) := by
  tc [epsilonElim_typed]

end Choice

namespace ExcludedMiddle

@[expose]
public def IsProp (A : Tm 4 n) : Tm 4 n := Π̶ A (Π̶ (⇡ A) (Id (⇡ ⇡ A) (# 1) (# 0)))

@[expose]
public def FunExt : Tm 4 n :=
  Π̶ (𝓤 0) (Π̶ (Π̶ (# 0) (𝓤 0)) (Π̶ (Π̶ (# 1) (# 1 # 0)) (Π̶ (Π̶ (# 2) (# 2 # 0))
    (Π̶ (Π̶ (# 3) (Id (# 3 # 0) (# 2 # 0) (# 1 # 0))) (Id (Π̶ (# 4) (# 4 # 0)) (# 2) (# 1))))))

@[expose]
public def Lem : Tm 4 n := Π̶ (𝓤 0) (Π̶ (IsProp (# 0)) (Dec (# 1)))

term_lemmas isProp : IsProp A in 4
term_lemmas funExt : FunExt in 4
term_lemmas lem : Lem in 4

theorem isProp_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) : Δ ∣ Γ ⊢ IsProp A ∶ 𝓤 0 := by
  tc

theorem funExt_typed : Δ ∣ Γ ⊢ FunExt ∶ 𝓤 1 := by
  tc

theorem lem_typed : Δ ∣ Γ ⊢ Lem ∶ 𝓤 1 := by
  tc [isProp_typed]

def isPropNeg (e A : Tm 4 n) : Tm 4 n :=
  ƛ (ƛ (⇡ ⇡ e (⇡ ⇡ A) (ƛ Emp) (# 1) (# 0) (ƛ (absurd (# 2 # 0)))))

def toWeakLem (e l : Tm 4 n) : Tm 4 n := ƛ (⇡ l (Neg (# 0)) (isPropNeg (⇡ e) (# 0)))

term_lemmas isPropNeg : isPropNeg e A in 4
term_lemmas toWeakLem : toWeakLem e l in 4

theorem isPropNeg_typed (he : Δ ∣ Γ ⊢ e ∶ FunExt) (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) :
    Δ ∣ Γ ⊢ isPropNeg e A ∶ IsProp (Neg A) := by
  tc [absurd_typed, neg_typed]

theorem toWeakLem_typed (he : Δ ∣ Γ ⊢ e ∶ FunExt) (hl : Δ ∣ Γ ⊢ l ∶ Lem) :
    Δ ∣ Γ ⊢ toWeakLem e l ∶ WeakLem := by
  tc [isPropNeg_typed, neg_typed, isProp_typed]

public def noLem : Tm 4 n := ƛ (ƛ (refute (toWeakLem (# 1) (# 0))))

public theorem not_lem : Δ ∣ ∅ ⊢ noLem ∶ Π̶ FunExt (Π̶ Lem Emp) := by
  tc [refute_typed, toWeakLem_typed, funExt_typed, lem_typed]

theorem funext_realized
    (d : ⊨[W] ⟦ Δ ∣ (FunExt : Tm 4 0) ⟧ᵈ ∅ ∼ ⟦ Δ ∣ (FunExt : Tm 4 0) ⟧ᵈ ∅ ∈[ℓ] τ) :
    ⟦ Δ ∣ (ƛ (ƛ (ƛ (ƛ (ƛ refl)))) : Tm 4 0) ⟧ᵈ ∅
      ~ ⟦ Δ ∣ (ƛ (ƛ (ƛ (ƛ (ƛ refl)))) : Tm 4 0) ⟧ᵈ ∅ ∈ₚ τ := by
  obtain ⟨_, _, -, c₀, rfl⟩ := Decode.pi_inv (by simpa [FunExt] using d)
  intro a₁ a₂ ra
  obtain ⟨_, _, -, c₁, e₁⟩ := Decode.pi_inv (by simpa using c₀ a₁ a₂ ra)
  rw [e₁]
  intro b₁ b₂ rb
  obtain ⟨_, _, -, c₂, e₂⟩ := Decode.pi_inv (by simpa using c₁ b₁ b₂ rb)
  rw [e₂]
  intro f₁ f₂ rf
  obtain ⟨_, _, -, c₃, e₃⟩ := Decode.pi_inv (by simpa using c₂ f₁ f₂ rf)
  rw [e₃]
  intro g₁ g₂ rg
  obtain ⟨_, _, d₄, c₄, e₄⟩ := Decode.pi_inv (by simpa using c₃ g₁ g₂ rg)
  rw [e₄]
  intro h₁ h₂ rh
  obtain ⟨_, _, d₅, c₅, rfl⟩ := Decode.pi_inv d₄
  obtain ⟨_, _, _, _, e, d₆, -, -, e₆⟩ := Decode.id_left (by simpa using c₄ h₁ h₂ rh)
  obtain ⟨rfl, rfl, rfl⟩ := Dinf.id_inj.mp e
  rw [e₆]
  refine ⟨by simp, by simp, ?_⟩
  obtain ⟨_, _, d₇, c₇, rfl⟩ := Decode.pi_inv d₆
  obtain rfl := Decode.left_eq d₇ d₅
  intro x₁ x₂ rx
  obtain ⟨_, _, _, _, eₓ, dₓ, -, -, hₓ⟩ := Decode.id_left (by simpa using c₅ x₁ x₂ rx)
  obtain ⟨rfl, rfl, rfl⟩ := Dinf.id_inj.mp eₓ
  obtain rfl := Decode.left_eq dₓ (c₇ x₁ x₂ rx)
  exact (hₓ ▸ rh x₁ x₂ rx).2.2

public theorem funext_consistent : ¬ ∃ t, Δ ∣ ∅ ∷ FunExt ⊢ t ∶ Emp := by
  rintro ⟨t, ht⟩
  obtain ⟨W, hW⟩ := Δ.admissible
  obtain ⟨_, _, hU, hF⟩ := (funExt_typed (Γ := ∅)).sound Δ_wf hW (Models.nil _ W ∅ ∅)
  obtain rfl := Decode.univ_eq (by simpa using hU)
  obtain ⟨τ, d⟩ := univRel_iff.mp hF
  obtain ⟨_, R, hR, x⟩ := ht.sound Δ_wf hW ((Models.nil _ W ∅ ∅).cons d (funext_realized d))
  obtain ⟨_, _, _, _, entry, -, -, -, rfl⟩ :=
    DecodeAt.mu_left (by simpa [Emp] using hR : ⊨[W] Dinf.mu 0 _ ∼ _ ∈[_] R)
  cases (hW.fixed 0 (by decide)).symm.trans entry
  exact x ⟨fun _ => ⟨fun _ _ => False, ⟨fun _ _ h => h⟩, ⟨fun _ _ _ h _ => h⟩⟩,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    fun _ _ _ ⟨_, κ, _⟩ => (Nat.not_lt_zero _ κ.isLt).elim

public theorem lem_not_derivable : ¬ ∃ t, Δ ∣ ∅ ⊢ t ∶ Lem :=
  fun ⟨_, ht⟩ => funext_consistent
    ⟨_, refute_typed (toWeakLem_typed
      (by simpa using DefEq.var (Δ := Δ) (LookupCtx.here (Γ := ∅) (τ := FunExt)))
      (by simpa using ht.weaken (υ := FunExt)))⟩

end ExcludedMiddle

end Cantor
