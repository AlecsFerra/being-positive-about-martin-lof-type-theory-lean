module

public import PositiveTT.Typing.Typing
import PositiveTT.Examples.Util
import PositiveTT.Tactic.TypeChecker
import PositiveTT.Model.Realizability.Consistency
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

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

@[expose]
public def Lem : Tm 4 n := Π̶ (𝓤 0) (Dec # 0)

term_lemmas emp : Emp in 4
term_lemmas two : Two in 4
term_lemmas tt : tt in 4
term_lemmas ff : ff in 4
term_lemmas dec : Dec A in 4
term_lemmas T : T in 4
term_lemmas pred : Pred in 4
term_lemmas lem : Lem in 4

theorem emp_typed : Δ ∣ Γ ⊢ Emp ∶ 𝓤 0 := by
  tc

theorem two_typed : Δ ∣ Γ ⊢ Two ∶ 𝓤 0 := by
  tc

theorem T_typed : Δ ∣ Γ ⊢ T ∶ 𝓤 0 := by
  tc

theorem pred_typed : Δ ∣ Γ ⊢ Pred ∶ 𝓤 0 := by
  tc [T_typed, two_typed]

theorem dec_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) : Δ ∣ Γ ⊢ Dec A ∶ 𝓤 1 := by
  tc

theorem lem_typed : Δ ∣ Γ ⊢ Lem ∶ 𝓤 1 := by
  tc [dec_typed]

theorem tt_typed : Δ ∣ Γ ⊢ tt ∶ Two := by
  tc

theorem ff_typed : Δ ∣ Γ ⊢ ff ∶ Two := by
  tc

theorem lem_app (hl : Δ ∣ Γ ⊢ l ∶ Lem) (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) : Δ ∣ Γ ⊢ l A ∶ Dec A := by
  tc [Dec]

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
  tc [emp_typed]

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
  tc [two_typed, code_congr]

theorem codeFam_app (hb : Δ ∣ Γ ⊢ b ∶ Two) : Δ ∣ Γ ⊢ (ƛ (code # 0)) b ≡ code b ∶ 𝓤 0 := by
  tc [code_congr]

theorem neqFT_typed (he : Δ ∣ Γ ⊢ e ∶ Id Two ff tt) : Δ ∣ Γ ⊢ neqFT e ∶ Emp := by
  tc [DefEq.transport_typed (f := ƛ (code # 0)) (a := ff), codeFam_typed, codeFam_app, code_congr, code_tt,
    code_ff]

def yes (u : Tm 4 n) : Tm 4 n := Tm.ctor 2 0 u

def no (u : Tm 4 n) : Tm 4 n := Tm.ctor 2 1 u

term_lemmas yes : yes u in 4
term_lemmas no : no u in 4

theorem yes_typed (hj : Δ ∣ Γ ⊢ j ∶ 𝓤 0) (hu : Δ ∣ Γ ⊢ u ∶ j) : Δ ∣ Γ ⊢ yes u ∶ Dec j := by
  tc

theorem testMethod_typed (k : Fin 2) :
    Δ ∣ Γ ∷ Δ[2].indexTy ∷ (Δ[2].body k [/ ⇡ (Δ[2].total Two) , # 0 ])
      ⊢ testMethod k ∶ Δ[2].methodTy k Two := by
  tc [tt_typed, ff_typed]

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
  tc [two_typed]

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
recursor_lemmas unfold : (Δ[3]) unfoldMethod in 4
term_lemmas unfold : unfold in 4
term_lemmas pairUnfold : pairUnfold c in 4
term_lemmas precompPairUnfold : precompPairUnfold k in 4

theorem predB_typed : Δ ∣ Γ ⊢ PredB ∶ 𝓤 0 := by
  tc [pred_typed, two_typed]

theorem tFam_defEq : Δ ∣ Γ ⊢ TFam ≡ T ∶ 𝓤 0 := by
  tc

theorem predB_defEq : Δ ∣ Γ ⊢ PredB ≡ Π̶ (Π̶ TFam Two) Two ∶ 𝓤 0 := by
  tc [tFam_defEq, two_typed]

theorem fold_congr (hz : Δ ∣ Γ ⊢ z ≡ z' ∶ PredB) : Δ ∣ Γ ⊢ fold z ≡ fold z' ∶ T := by
  tc [predB_defEq]

theorem fold_typed (hz : Δ ∣ Γ ⊢ z ∶ PredB) : Δ ∣ Γ ⊢ fold z ∶ T := by
  tc [fold_congr]

theorem tTotal_defEq : Δ ∣ Γ ⊢ TTotal ≡ Σ̶ T PredB ∶ 𝓤 0 := by
  tc [predB_typed]

theorem precompFst_typed (hy : Δ ∣ Γ ⊢ y ∶ Pred) :
    Δ ∣ Γ ⊢ precompFst y ∶ Π̶ TTotal Two := by
  tc [Pred, two_typed, tTotal_defEq]

theorem unfoldMethod_typed (k : Fin 1) :
    Δ ∣ Γ ∷ ⊤̶ ∷ (Δ[3].body k [/ ⇡ (Δ[3].total PredB) , # 0 ])
      ⊢ unfoldMethod k ∶ Δ[3].methodTy k PredB := by
  tc [two_typed, pred_typed, precompFst_typed]

theorem unfold_typed : Δ ∣ Γ ⊢ unfold ∶ Π̶ T PredB := by
  apply TC.recursor (P := PredB)
  tc [predB_typed]

theorem pairUnfold_typed (hc : Δ ∣ Γ ⊢ c ∶ T) : Δ ∣ Γ ⊢ pairUnfold c ∶ TTotal := by
  tc [T_typed, predB_typed, unfold_typed, tTotal_defEq]

theorem precompPairUnfold_typed (hk : Δ ∣ Γ ⊢ k ∶ Π̶ TTotal Two) :
    Δ ∣ Γ ⊢ precompPairUnfold k ∶ Pred := by
  tc [tFam_defEq, predB_defEq, tTotal_defEq, pairUnfold_typed]

theorem precompFst_pairUnfold (hy : Δ ∣ Γ ⊢ y ∶ Pred) (hc : Δ ∣ Γ ⊢ c ∶ T) :
    Δ ∣ Γ ⊢ precompFst y (pairUnfold c) ≡ y c ∶ Two := by
  tc [Pred, precompFst, tTotal_defEq, pairUnfold_typed, unfold_typed]

theorem precompPairUnfold_precompFst (hy : Δ ∣ Γ ⊢ y ∶ Pred) :
    Δ ∣ Γ ⊢ precompPairUnfold (precompFst y) ≡ y ∶ Pred := by
  tc [precompPairUnfold, precompFst_pairUnfold]

theorem up_fold (h : 0 < Δ[3].arity) (z : Tm 4 n) :
    Δ[3].up ⟨0, h⟩ unfoldMethod ⋆ z = ƛ (⇡ z (precompPairUnfold # 0)) := by
  show (Π̶ (Π̶ (# 1 ⋆) Two) Two : Tm 4 2).map 1
    (Subst.pair (ƛ (μ 3 # 0)) ⋆) (Δ[3].recursor unfoldMethod) z = _
  simp [Two, Tm.weaken, precompPairUnfold, pairUnfold, unfold]

theorem unfold_fold (hz : Δ ∣ Γ ⊢ z ∶ PredB) : Δ ∣ Γ ⊢ unfold (fold z) ≡ z ∶ PredB := by
  apply TC.iota (Δ := Δ) (c := 3) (P := PredB) (he := unfoldMethod_typed)
  tc [up_fold, precompFst_typed, precompPairUnfold_typed, precompPairUnfold_precompFst]

def chi (l p : Tm 4 n) : Tm 4 n := ƛ (test (Id Pred # 0 (⇡ p)) (⇡ l (Id Pred # 0 (⇡ p))))

def inj (l p : Tm 4 n) : Tm 4 n := fold (chi l p)

term_lemmas chi : chi l p in 4
term_lemmas inj : inj l p in 4

theorem decide_typed (hl : Δ ∣ Γ ⊢ l ∶ Lem) (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) :
    Δ ∣ Γ ⊢ test A (l A) ∶ Two := by
  tc [test_typed, lem_app]

theorem chi_typed (hl : Δ ∣ Γ ⊢ l ∶ Lem) (hp : Δ ∣ Γ ⊢ p ∶ Pred) :
    Δ ∣ Γ ⊢ chi l p ∶ PredB := by
  tc [two_typed, pred_typed, decide_typed]

theorem chi_app (hl : Δ ∣ Γ ⊢ l ∶ Lem) (hp : Δ ∣ Γ ⊢ p ∶ Pred) (hq : Δ ∣ Γ ⊢ q ∶ Pred) :
    Δ ∣ Γ ⊢ chi l p q ≡ test (Id Pred q p) (l (Id Pred q p)) ∶ Two := by
  tc [chi, decide_typed, pred_typed]

theorem inj_typed (hl : Δ ∣ Γ ⊢ l ∶ Lem) (hp : Δ ∣ Γ ⊢ p ∶ Pred) : Δ ∣ Γ ⊢ inj l p ∶ T := by
  tc [fold_typed, chi_typed]

def selfMotive : Tm 4 (n + 2) := Π̶ (# 1) (Id Two (test (# 2) (# 1)) tt)

def selfMethod : Fin 2 → Tm 4 (n + 2)
  | 0 => ƛ refl
  | 1 => ƛ (absurd (# 1 # 0))

def fromMotive : Tm 4 (n + 2) := Π̶ (Id Two (test (# 1) (# 0)) tt) (# 2)

def fromMethod : Fin 2 → Tm 4 (n + 2)
  | 0 => ƛ (# 1)
  | 1 => ƛ (absurd (neqFT (# 0)))

theorem selfMotive_typed :
    Δ ∣ Γ ∷ Δ[2].indexTy ∷ μ 2 # 0 ⊢ selfMotive ∶ 𝓤 0 := by
  tc [two_typed, test_typed, tt_typed]

theorem fromMotive_typed :
    Δ ∣ Γ ∷ Δ[2].indexTy ∷ μ 2 # 0 ⊢ fromMotive ∶ 𝓤 0 := by
  tc [two_typed, test_typed, tt_typed]

theorem methodTy_from_yes :
    (Δ[2].methodTy (0 : Fin 2) fromMotive : Tm 4 (n + 2))
      = Π̶ (Id Two (test (# 1) (yes (# 0))) tt) (# 2) := by
  simp [Decl.methodTy, fromMotive, Tm.weakenUnder2, Tm.subst2, yes]
  constructor <;> rfl

theorem methodTy_from_no :
    (Δ[2].methodTy (1 : Fin 2) fromMotive : Tm 4 (n + 2))
      = Π̶ (Id Two (test (# 1) (no (ƛ (# 1 # 0)))) tt) (# 2) := by
  simp [Decl.methodTy, fromMotive, Tm.weakenUnder2, Tm.subst2, no]
  constructor <;> rfl

theorem var_one (A : Tm 4 n) (B : Tm 4 (n + 1)) : Δ ∣ Γ ∷ A ∷ B ⊢ # 1 ∶ ⇡ ⇡ A := by
  tc

theorem var_two (A : Tm 4 n) (B : Tm 4 (n + 1)) (C : Tm 4 (n + 2)) :
    Δ ∣ Γ ∷ A ∷ B ∷ C ⊢ # 2 ∶ ⇡ ⇡ ⇡ A := by
  tc

theorem selfMethod_typed (k : Fin 2) :
    Δ ∣ Γ ∷ Δ[2].indexTy ∷ (Δ[2].body k [/ ⇡ (Δ[2].total selfMotive) , # 0 ])
      ⊢ selfMethod k ∶ Δ[2].methodTy k selfMotive := by
  tc [absurd_typed, test_congr, test_yes, idTwo_congr]

theorem fromMethod_typed (k : Fin 2) :
    Δ ∣ Γ ∷ Δ[2].indexTy ∷ (Δ[2].body k [/ ⇡ (Δ[2].total fromMotive) , # 0 ])
      ⊢ fromMethod k ∶ Δ[2].methodTy k fromMotive := by
  match k with
  | 0 =>
    rw [methodTy_from_yes]
    show Δ ∣ Γ ∷ 𝓤 0 ∷ # 0 ⊢ ƛ (# 1) ∶ Π̶ (Id Two (test (# 1) (yes (# 0))) tt) (# 2)
    have hj : Δ ∣ Γ ∷ 𝓤 0 ∷ # 0 ⊢ # 1 ∶ 𝓤 0 := var_one _ _
    refine DefEq.lam (ℓ := 0) (var_two _ _ _) ?_ (var_one _ _)
    refine DefEq.id two_typed ?_ tt_typed
    refine test_typed hj ?_
    exact yes_typed hj (DefEq.var .here)
  | 1 =>
    rw [methodTy_from_no]
    show Δ ∣ Γ ∷ 𝓤 0 ∷ Π̶ (# 0) Emp ⊢ ƛ (absurd (neqFT (# 0)))
      ∶ Π̶ (Id Two (test (# 1) (no (ƛ (# 1 # 0)))) tt) (# 2)
    have hj : Δ ∣ Γ ∷ 𝓤 0 ∷ Π̶ (# 0) Emp ⊢ # 1 ∶ 𝓤 0 := var_one _ _
    have e : Δ ∣ Γ ∷ 𝓤 0 ∷ Π̶ (# 0) Emp ⊢ test (# 1) (no (ƛ (# 1 # 0))) ≡ ff ∶ Two := by
      refine test_no hj ?_
      refine DefEq.lam emp_typed hj ?_
      refine DefEq.app (υ := Emp) ?_ (DefEq.var .here)
      exact var_one _ _
    refine DefEq.lam (var_two _ _ _) (DefEq.id two_typed e.wf_left tt_typed) ?_
    refine absurd_typed (var_two _ _ _) ?_
    refine neqFT_typed ?_
    exact DefEq.conv (DefEq.var .here) (idTwo_congr e tt_typed).weaken

def selfTm (l q : Tm 4 n) : Tm 4 n :=
  Tm.elim 2 Δ[2].arity selfMethod (Id Pred q q) (l (Id Pred q q)) refl

def fromTm (l q p h : Tm 4 n) : Tm 4 n :=
  Tm.elim 2 Δ[2].arity fromMethod (Id Pred q p) (l (Id Pred q p)) h

def injEq (l p q h : Tm 4 n) : Tm 4 n :=
  fromTm l q p (Tm.transport h (selfTm l q))

theorem selfTm_typed (hl : Δ ∣ Γ ⊢ l ∶ Lem) (hq : Δ ∣ Γ ⊢ q ∶ Pred) :
    Δ ∣ Γ ⊢ selfTm l q ∶ Id Two (chi l q q) tt := by
  have hA := DefEq.id pred_typed hq hq
  refine DefEq.conv ?_ (idTwo_congr (chi_app hl hq hq).symm tt_typed)
  simpa [Tm.subst1, selfTm] using DefEq.app (DefEq.elim selfMotive_typed selfMethod_typed hA
    (lem_app hl hA)) (DefEq.refl pred_typed hq)

theorem fromTm_typed (hl : Δ ∣ Γ ⊢ l ∶ Lem) (hp : Δ ∣ Γ ⊢ p ∶ Pred) (hq : Δ ∣ Γ ⊢ q ∶ Pred)
    (hh : Δ ∣ Γ ⊢ h ∶ Id Two (chi l p q) tt) : Δ ∣ Γ ⊢ fromTm l q p h ∶ Id Pred q p := by
  have hA := DefEq.id pred_typed hq hp
  have e := DefEq.elim fromMotive_typed
    fromMethod_typed hA (lem_app hl hA)
  simp [Tm.subst2, fromMotive] at e
  simpa [Tm.subst1, fromTm] using DefEq.app e (DefEq.conv hh (idTwo_congr (chi_app hl hp hq) tt_typed))

theorem unfold_inj (hl : Δ ∣ Γ ⊢ l ∶ Lem) (hp : Δ ∣ Γ ⊢ p ∶ Pred) (hq : Δ ∣ Γ ⊢ q ∶ Pred) :
    Δ ∣ Γ ⊢ unfold (inj l p) q ≡ chi l p q ∶ Two :=
  DefEq.app (unfold_fold (chi_typed hl hp)) hq

theorem fiber_typed (hq : Δ ∣ Γ ⊢ q ∶ Pred) :
    Δ ∣ Γ ⊢ ƛ (Id Two (unfold # 0 (⇡ q)) tt) ∶ Π̶ T (𝓤 0) := by
  tc [T_typed, two_typed, tt_typed, unfold_typed]

theorem fiber_app (hq : Δ ∣ Γ ⊢ q ∶ Pred) (hc : Δ ∣ Γ ⊢ c ∶ T) :
    Δ ∣ Γ ⊢ (ƛ (Id Two (unfold # 0 (⇡ q)) tt)) c ≡ Id Two (unfold c q) tt ∶ 𝓤 0 := by
  tc [tt, two_typed, unfold_typed, tt_typed]

theorem injEq_typed (hl : Δ ∣ Γ ⊢ l ∶ Lem) (hp : Δ ∣ Γ ⊢ p ∶ Pred) (hq : Δ ∣ Γ ⊢ q ∶ Pred)
    (hh : Δ ∣ Γ ⊢ h ∶ Id T (inj l p) (inj l q)) : Δ ∣ Γ ⊢ injEq l p q h ∶ Id Pred q p := by
  have hs : Δ ∣ Γ ⊢ selfTm l q ∶ (ƛ (Id Two (unfold # 0 (⇡ q)) tt)) (inj l q) :=
    DefEq.conv (selfTm_typed hl hq) ((fiber_app hq (inj_typed hl hq)).trans
      (idTwo_congr (unfold_inj hl hq hq) tt_typed)).symm
  refine fromTm_typed hl hp hq (DefEq.conv ?_ ((fiber_app hq (inj_typed hl hp)).trans
    (idTwo_congr (unfold_inj hl hp hq) tt_typed)))
  simpa [Tm.subst1] using DefEq.app (DefEq.transport_typed (fiber_typed hq) (inj_typed hl hp) hh) hs

def S (l t : Tm 4 n) : Tm 4 n :=
  Σ̶ Pred (Σ̶ (Id T (inj (⇡ l) (# 0)) (⇡ t)) (Id Two ff (# 1 (⇡ ⇡ t))))

def d (l : Tm 4 n) : Tm 4 n := ƛ (test (S (⇡ l) (# 0)) (⇡ l (S (⇡ l) (# 0))))

term_lemmas S : S l t in 4
term_lemmas d : d l in 4

theorem S_inner_typed (hl : Δ ∣ Γ ⊢ l ∶ Lem) (ht : Δ ∣ Γ ⊢ t ∶ T) :
    Δ ∣ Γ ∷ Pred ⊢ Id T (inj (⇡ l) (# 0)) (⇡ t) ∶ 𝓤 0 := by
  tc [T_typed, inj_typed]

theorem S_last_typed (ht : Δ ∣ Γ ⊢ t ∶ T) :
    Δ ∣ Γ ∷ Pred ∷ Id T (inj (⇡ l) (# 0)) (⇡ t) ⊢ Id Two ff (# 1 (⇡ ⇡ t)) ∶ 𝓤 0 := by
  tc [idTwo_congr]

theorem S_typed (hl : Δ ∣ Γ ⊢ l ∶ Lem) (ht : Δ ∣ Γ ⊢ t ∶ T) : Δ ∣ Γ ⊢ S l t ∶ 𝓤 0 := by
  tc [pred_typed, S_inner_typed, S_last_typed]

theorem d_typed (hl : Δ ∣ Γ ⊢ l ∶ Lem) : Δ ∣ Γ ⊢ d l ∶ Pred := by
  tc [two_typed, T_typed, decide_typed]

theorem d_app (hl : Δ ∣ Γ ⊢ l ∶ Lem) (hc : Δ ∣ Γ ⊢ c ∶ T) :
    Δ ∣ Γ ⊢ d l c ≡ test (S l c) (l (S l c)) ∶ Two := by
  tc [d, decide_typed, S_typed]

theorem var_three (A : Tm 4 n) (B : Tm 4 (n + 1)) (C : Tm 4 (n + 2)) (E : Tm 4 (n + 3)) :
    Δ ∣ Γ ∷ A ∷ B ∷ C ∷ E ⊢ # 3 ∶ ⇡ ⇡ ⇡ ⇡ A := by
  tc

theorem var_four (A : Tm 4 n) (B : Tm 4 (n + 1)) (C : Tm 4 (n + 2)) (E : Tm 4 (n + 3))
    (F : Tm 4 (n + 4)) : Δ ∣ Γ ∷ A ∷ B ∷ C ∷ E ∷ F ⊢ # 4 ∶ ⇡ ⇡ ⇡ ⇡ ⇡ A := by
  tc

def mainMotive : Tm 4 (n + 2) :=
  Π̶ Two (Π̶ (Π̶ (# 2) (Π̶ (Id Two tt (# 1)) Emp))
    (Π̶ (Π̶ (Id Two ff (# 1)) (# 4)) (Π̶ (Id Two (test (# 4) (# 3)) (# 2)) Emp)))

def mainMethod : Fin 2 → Tm 4 (n + 2)
  | 0 => ƛ (ƛ (ƛ (ƛ (# 2 # 4 # 0))))
  | 1 => ƛ (ƛ (ƛ (ƛ (# 4 (# 1 # 0)))))

theorem methodTy_main_yes :
    (Δ[2].methodTy (0 : Fin 2) mainMotive : Tm 4 (n + 2))
      = Π̶ Two (Π̶ (Π̶ (# 2) (Π̶ (Id Two tt (# 1)) Emp))
          (Π̶ (Π̶ (Id Two ff (# 1)) (# 4)) (Π̶ (Id Two (test (# 4) (yes (# 3))) (# 2)) Emp))) := by
  simp [Decl.methodTy, mainMotive, Tm.weakenUnder2, Tm.subst2, yes]
  and_intros <;> rfl

theorem methodTy_main_no :
    (Δ[2].methodTy (1 : Fin 2) mainMotive : Tm 4 (n + 2))
      = Π̶ Two (Π̶ (Π̶ (# 2) (Π̶ (Id Two tt (# 1)) Emp))
          (Π̶ (Π̶ (Id Two ff (# 1)) (# 4))
            (Π̶ (Id Two (test (# 4) (no (ƛ (# 4 # 0)))) (# 2)) Emp))) := by
  simp [Decl.methodTy, mainMotive, Tm.weakenUnder2, Tm.subst2, no]
  and_intros <;> rfl

theorem mainMotive_typed :
    Δ ∣ Γ ∷ Δ[2].indexTy ∷ μ 2 # 0 ⊢ mainMotive ∶ 𝓤 0 := by
  tc [test_congr, idTwo_congr]

theorem mainMethod_typed (k : Fin 2) :
    Δ ∣ Γ ∷ Δ[2].indexTy ∷ (Δ[2].body k [/ ⇡ (Δ[2].total mainMotive) , # 0 ])
      ⊢ mainMethod k ∶ Δ[2].methodTy k mainMotive := by
  match k with
  | 0 =>
    rw [methodTy_main_yes]
    show Δ ∣ Γ ∷ 𝓤 0 ∷ # 0 ⊢ ƛ (ƛ (ƛ (ƛ (# 2 # 4 # 0)))) ∶ _
    have hA1 := DefEq.pi (Γ := Γ ∷ 𝓤 0 ∷ # 0 ∷ Two) (var_two _ _ _)
      (DefEq.pi (DefEq.id two_typed tt_typed (var_one _ _)) emp_typed)
    have hA2 := DefEq.pi (Γ := Γ ∷ 𝓤 0 ∷ # 0 ∷ Two ∷ Π̶ (# 2) (Π̶ (Id Two tt (# 1)) Emp))
      (DefEq.id two_typed ff_typed (var_one _ _)) (var_four _ _ _ _ _)
    have e : Δ ∣ Γ ∷ 𝓤 0 ∷ # 0 ∷ Two ∷ Π̶ (# 2) (Π̶ (Id Two tt (# 1)) Emp)
        ∷ Π̶ (Id Two ff (# 1)) (# 4) ⊢ test (# 4) (yes (# 3)) ≡ tt ∶ Two :=
      test_yes (var_four _ _ _ _ _) (var_three _ _ _ _)
    have hE := DefEq.id two_typed e.wf_left (var_two _ _ _)
    have hP₃ := DefEq.pi hE emp_typed
    have hP₂ := DefEq.pi hA2 hP₃
    refine DefEq.lam (DefEq.pi hA1 hP₂) two_typed ?_
    refine DefEq.lam hP₂ hA1 ?_
    refine DefEq.lam hP₃ hA2 ?_
    refine DefEq.lam emp_typed hE ?_
    refine DefEq.app (τ := Id Two tt (# 3)) (υ := Emp) ?_ ?_
    · refine DefEq.app (τ := # 5) (υ := Π̶ (Id Two tt (# 4)) Emp) ?_ ?_
      · exact var_two _ _ _
      · exact var_four _ _ _ _ _
    · exact DefEq.conv (DefEq.var .here) (idTwo_congr e (var_two _ _ _)).weaken
  | 1 =>
    rw [methodTy_main_no]
    show Δ ∣ Γ ∷ 𝓤 0 ∷ Π̶ (# 0) Emp ⊢ ƛ (ƛ (ƛ (ƛ (# 4 (# 1 # 0))))) ∶ _
    have hA1 := DefEq.pi (Γ := Γ ∷ 𝓤 0 ∷ Π̶ (# 0) Emp ∷ Two)
      (var_two _ _ _)
      (DefEq.pi (DefEq.id two_typed tt_typed (var_one _ _)) emp_typed)
    have hA2 := DefEq.pi
      (Γ := Γ ∷ 𝓤 0 ∷ Π̶ (# 0) Emp ∷ Two ∷ Π̶ (# 2) (Π̶ (Id Two tt (# 1)) Emp))
      (DefEq.id two_typed ff_typed (var_one _ _)) (var_four _ _ _ _ _)
    have hj : Δ ∣ Γ ∷ 𝓤 0 ∷ Π̶ (# 0) Emp ∷ Two ∷ Π̶ (# 2) (Π̶ (Id Two tt (# 1)) Emp)
        ∷ Π̶ (Id Two ff (# 1)) (# 4) ⊢ # 4 ∶ 𝓤 0 := var_four _ _ _ _ _
    have e : Δ ∣ Γ ∷ 𝓤 0 ∷ Π̶ (# 0) Emp ∷ Two ∷ Π̶ (# 2) (Π̶ (Id Two tt (# 1)) Emp)
        ∷ Π̶ (Id Two ff (# 1)) (# 4) ⊢ test (# 4) (no (ƛ (# 4 # 0))) ≡ ff ∶ Two := by
      refine test_no hj ?_
      refine DefEq.lam emp_typed hj ?_
      refine DefEq.app (υ := Emp) ?_ (DefEq.var .here)
      exact var_four _ _ _ _ _
    have hE := DefEq.id two_typed e.wf_left (var_two _ _ _)
    have hP₃ := DefEq.pi hE emp_typed
    have hP₂ := DefEq.pi hA2 hP₃
    refine DefEq.lam (DefEq.pi hA1 hP₂) two_typed ?_
    refine DefEq.lam hP₂ hA1 ?_
    refine DefEq.lam hP₃ hA2 ?_
    refine DefEq.lam emp_typed hE ?_
    refine DefEq.app (τ := # 5) (υ := Emp) ?_ ?_
    · exact var_four _ _ _ _ _
    · refine DefEq.app (τ := Id Two ff (# 3)) (υ := # 6) ?_ ?_
      · exact var_one _ _
      · exact DefEq.conv (DefEq.var .here) (idTwo_congr e (var_two _ _ _)).weaken

def yesBody (l s e : Tm 4 n) : Tm 4 n :=
  neqFT (Tm.transport e (Tm.transport (injEq l (pr₁ s) (d l) (pr₁ (pr₂ s))) (pr₂ (pr₂ s))))

def yesFn (l : Tm 4 n) : Tm 4 n := ƛ (ƛ (yesBody (⇡ ⇡ l) (# 1) (# 0)))

def mk (l : Tm 4 n) : Tm 4 n := ƛ ⸨ d (⇡ l) , ⸨ refl , # 0 ⸩ ⸩

def refute (l : Tm 4 n) : Tm 4 n :=
  Tm.elim 2 Δ[2].arity mainMethod (S l (inj l (d l))) (l (S l (inj l (d l)))) (d l (inj l (d l)))
    (yesFn l) (mk l) refl

public def main : Tm 4 n :=
  ƛ (Tm.elim 2 Δ[2].arity mainMethod (S # 0 (inj # 0 (d # 0))) (# 0 (S # 0 (inj # 0 (d # 0))))
    (d # 0 (inj # 0 (d # 0))) (yesFn # 0) (mk # 0) refl)

theorem predFiber_typed (hc : Δ ∣ Γ ⊢ c ∶ T) :
    Δ ∣ Γ ⊢ ƛ (Id Two ff (# 0 (⇡ c))) ∶ Π̶ Pred (𝓤 0) := by
  tc [pred_typed, two_typed, ff_typed]

theorem predFiber_app (hc : Δ ∣ Γ ⊢ c ∶ T) (hp : Δ ∣ Γ ⊢ p ∶ Pred) :
    Δ ∣ Γ ⊢ (ƛ (Id Two ff (# 0 (⇡ c)))) p ≡ Id Two ff (p c) ∶ 𝓤 0 := by
  tc [two_typed, ff_typed]

theorem twoFiber_typed : Δ ∣ Γ ⊢ ƛ (Id Two ff (# 0)) ∶ Π̶ Two (𝓤 0) := by
  tc [two_typed, ff_typed]

theorem twoFiber_app (hb : Δ ∣ Γ ⊢ b ∶ Two) :
    Δ ∣ Γ ⊢ (ƛ (Id Two ff (# 0))) b ≡ Id Two ff b ∶ 𝓤 0 := by
  tc [two_typed, ff_typed]

theorem yesBody_typed (hl : Δ ∣ Γ ⊢ l ∶ Lem) (hs : Δ ∣ Γ ⊢ s ∶ S l (inj l (d l)))
    (he : Δ ∣ Γ ⊢ e ∶ Id Two tt (d l (inj l (d l)))) : Δ ∣ Γ ⊢ yesBody l s e ∶ Emp := by
  have hd := d_typed hl
  have hc := inj_typed hl hd
  have hp := DefEq.fst hs
  have hsnd := DefEq.snd hs
  simp [Tm.subst1, -S_weaken, -d_weaken, -inj_weaken] at hsnd
  have hh := DefEq.fst hsnd
  have hk := DefEq.snd hsnd
  simp [Tm.subst1, -S_weaken, -d_weaken, -inj_weaken] at hk
  have hinj := injEq_typed hl hp hd hh
  have ht₁ := DefEq.transport_typed (predFiber_typed hc) hd hinj
  have r₁ := DefEq.app ht₁ (DefEq.conv hk (predFiber_app hc hp).symm)
  simp [Tm.subst1, -S_weaken, -d_weaken, -inj_weaken] at r₁
  have ht₂ := DefEq.transport_typed twoFiber_typed tt_typed he
  have r₂ := DefEq.app ht₂ (DefEq.conv r₁
    (((predFiber_app hc hd).trans (twoFiber_app (DefEq.app hd hc)).symm)))
  simp [Tm.subst1, -S_weaken, -d_weaken, -inj_weaken] at r₂
  exact neqFT_typed (DefEq.conv r₂ (twoFiber_app tt_typed))

theorem yesFn_typed (hl : Δ ∣ Γ ⊢ l ∶ Lem) :
    Δ ∣ Γ ⊢ yesFn l ∶ Π̶ (S l (inj l (d l))) (Π̶ (Id Two tt (⇡ (d l (inj l (d l))))) Emp) := by
  have hE : Δ ∣ Γ ∷ S l (inj l (d l)) ⊢ Id Two tt (⇡ (d l (inj l (d l)))) ∶ 𝓤 0 :=
    DefEq.id two_typed tt_typed (DefEq.app (d_typed hl) (inj_typed hl (d_typed hl))).weaken
  refine DefEq.lam (ℓ := 0) (DefEq.pi hE emp_typed) ?_ ?_
  · exact S_typed hl (inj_typed hl (d_typed hl))
  refine DefEq.lam emp_typed hE ?_
  refine yesBody_typed hl.weaken.weaken ?_ ?_
  · have hs := var_one (Γ := Γ) (S l (inj l (d l))) (Id Two tt (⇡ (d l (inj l (d l)))))
    rwa [S_weaken, S_weaken, inj_weaken, inj_weaken, d_weaken, d_weaken] at hs
  · have he : Δ ∣ Γ ∷ S l (inj l (d l)) ∷ Id Two tt (⇡ (d l (inj l (d l))))
        ⊢ # 0 ∶ Id Two tt (⇡ ⇡ (d l) (⇡ ⇡ (inj l (d l)))) := DefEq.var .here
    rwa [d_weaken, d_weaken, inj_weaken, inj_weaken, d_weaken, d_weaken] at he

theorem mk_typed (hl : Δ ∣ Γ ⊢ l ∶ Lem) :
    Δ ∣ Γ ⊢ mk l ∶ Π̶ (Id Two ff (d l (inj l (d l)))) (⇡ (S l (inj l (d l)))) := by
  have hl₁ : Δ ∣ Γ ∷ Id Two ff (d l (inj l (d l))) ⊢ ⇡ l ∶ Lem := hl.weaken
  have hc := inj_typed hl₁ (d_typed hl₁)
  rw [S_weaken, inj_weaken, d_weaken]
  refine DefEq.lam (ℓ := 0) (S_typed hl₁ hc) ?_ ?_
  · exact DefEq.id two_typed ff_typed (DefEq.app (d_typed hl) (inj_typed hl (d_typed hl)))
  refine DefEq.pair (ℓ' := 0) pred_typed ?_ (d_typed hl₁) ?_
  · exact DefEq.sigma (S_inner_typed hl₁ hc) (S_last_typed hc)
  have he : Δ ∣ Γ ∷ Id Two ff (d l (inj l (d l))) ⊢ # 0 ∶ Id Two ff (⇡ (d l) (⇡ (inj l (d l)))) :=
    DefEq.var .here
  rw [d_weaken, inj_weaken, d_weaken] at he
  have hinner := DefEq.pair (υ := Id Two ff (⇡ (d (⇡ l)) (⇡ (inj (⇡ l) (d (⇡ l))))))
    (DefEq.id T_typed hc hc) (DefEq.id two_typed ff_typed (DefEq.app (d_typed hl₁) hc)).weaken
    (DefEq.refl T_typed hc) (by simpa [Tm.subst1] using he)
  simpa [Tm.subst1] using hinner

theorem refute_typed (hl : Δ ∣ Γ ⊢ l ∶ Lem) : Δ ∣ Γ ⊢ refute l ∶ Emp := by
  have hd := d_typed hl
  have hc := inj_typed hl hd
  have hA := S_typed hl hc
  have hD := DefEq.app hd hc
  have E := DefEq.elim
    mainMotive_typed mainMethod_typed hA (lem_app hl hA)
  have r₁ := DefEq.app E hD
  simp [Tm.subst1, -S_weaken, -d_weaken, -inj_weaken] at r₁
  have r₂ := DefEq.app r₁ (yesFn_typed hl)
  simp [Tm.subst1, -S_weaken, -d_weaken, -inj_weaken] at r₂
  have r₃ := DefEq.app r₂ (mk_typed hl)
  simp [Tm.subst1, -S_weaken, -d_weaken, -inj_weaken] at r₃
  have hrefl : Δ ∣ Γ ⊢ refl ∶ Id Two (test (S l (inj l (d l))) (l (S l (inj l (d l)))))
      (d l (inj l (d l))) :=
    DefEq.conv (DefEq.refl two_typed hD) (idTwo_congr (d_app hl hc) hD)
  exact DefEq.app r₃ hrefl

public theorem not_lem : Δ ∣ ∅ ⊢ main ∶ Π̶ Lem Emp := by
  tc [emp_typed, lem_typed, refute_typed]

public theorem lem_not_derivable : ¬ ∃ t, Δ ∣ ∅ ⊢ t ∶ Lem :=
  fun ⟨_, ht⟩ => consistency_empty Δ_wf 0 rfl ⟨_, _, refute_typed ht⟩

end Cantor
