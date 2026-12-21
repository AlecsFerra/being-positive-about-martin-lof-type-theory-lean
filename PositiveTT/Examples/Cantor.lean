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

def tt : Tm 4 n := Tm.ctor 1 0 ⋆ ⋆

def ff : Tm 4 n := Tm.ctor 1 1 ⋆ ⋆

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

def absurd (C e : Tm 4 n) : Tm 4 n := Tm.elim 0 0 (⇡ ⇡ C) Fin.elim0 ⋆ e

def codeMethod : Fin 2 → Tm 4 (n + 2)
  | 0 => ⊤̶
  | 1 => Emp

def code (b : Tm 4 n) : Tm 4 n := Tm.elim 1 2 (𝓤 0) codeMethod ⋆ b

def neqFT (e : Tm 4 n) : Tm 4 n := Tm.transport (ƛ Two (code # 0)) ff e ⋆

def testMethod : Fin 2 → Tm 4 (n + 2)
  | 0 => tt
  | 1 => ff

def test (j o : Tm 4 n) : Tm 4 n := Tm.elim 2 2 Two testMethod j o

term_lemmas absurd : absurd C e in 4
method_lemmas codeMethod in 4
method_lemmas testMethod in 4
term_lemmas code : code b in 4
term_lemmas neqFT : neqFT e in 4
term_lemmas test : test j o in 4

@[tc_lemma]
theorem absurd_typed (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 ℓ) (he : Δ ∣ Γ ⊢ e ∶ Emp) :
    Δ ∣ Γ ⊢ absurd C e ∶ C := by
  tc

@[tc_lemma]
theorem neqFT_typed (he : Δ ∣ Γ ⊢ e ∶ Id Two ff tt) : Δ ∣ Γ ⊢ neqFT e ∶ Emp := by
  tc

def yes (A u : Tm 4 n) : Tm 4 n := Tm.ctor 2 0 A u

def no (A u : Tm 4 n) : Tm 4 n := Tm.ctor 2 1 A u

term_lemmas yes : yes A u in 4
term_lemmas no : no A u in 4

@[tc_lemma]
theorem test_typed (hj : Δ ∣ Γ ⊢ j ∶ 𝓤 0) (ho : Δ ∣ Γ ⊢ o ∶ Dec j) :
    Δ ∣ Γ ⊢ test j o ∶ Two := by
  tc

def PredB : Tm 4 n := Π̶ Pred Two

def fold (z : Tm 4 n) : Tm 4 n := Tm.ctor 3 0 ⋆ z

def TTotal : Tm 4 n := Δ[3].total PredB ⋆

def precompFst (y : Tm 4 n) : Tm 4 n := ƛ TTotal (⇡ y (pr₁ # 0))

def unfoldMethod : Fin 1 → Tm 4 (n + 2)
  | 0 => ƛ Pred (# 1 (precompFst # 0))

def unfold : Tm 4 n := Δ[3].recursor PredB unfoldMethod ⋆

term_lemmas predB : PredB in 4
term_lemmas fold : fold z in 4
term_lemmas tTotal : TTotal in 4
term_lemmas precompFst : precompFst y in 4
recursor_lemmas unfold : Δ[3] PredB unfoldMethod in 4
term_lemmas unfold : unfold in 4

@[tc_lemma]
theorem unfold_typed : Δ ∣ Γ ⊢ unfold ∶ Π̶ T PredB := by
  tc

@[tc_lemma]
theorem unfold_fold (hz : Δ ∣ Γ ⊢ z ∶ PredB) : Δ ∣ Γ ⊢ unfold (fold z) ≡ z ∶ PredB := by
  tc

def selfMotive : Tm 4 (n + 2) := Π̶ (# 1) (Id Two (test (# 2) (# 1)) tt)

def selfMethod : Fin 2 → Tm 4 (n + 2)
  | 0 => ƛ (# 1) (refl Two tt)
  | 1 => ƛ (# 1) (absurd (Id Two (test (# 2) (no (# 2) (ƛ (# 2) (# 2 # 0)))) tt) (# 1 # 0))

def fromMotive : Tm 4 (n + 2) := Π̶ (Id Two (test (# 1) (# 0)) tt) (# 2)

def fromMethod : Fin 2 → Tm 4 (n + 2)
  | 0 => ƛ (Id Two (test (# 1) (yes (# 1) (# 0))) tt) (# 1)
  | 1 => ƛ (Id Two (test (# 1) (no (# 1) (ƛ (# 1) (# 1 # 0)))) tt) (absurd (# 2) (neqFT (# 0)))

@[tc_lemma]
theorem selfMethod_typed (k : Fin 2) :
    Δ ∣ Γ ∷ Δ[2].indexTy ∷ (Δ[2].body k [/ ⇡ (Δ[2].total selfMotive) , # 0 ])
      ⊢ selfMethod k ∶ Δ[2].methodTy k selfMotive := by
  tc

@[tc_lemma]
theorem fromMethod_typed (k : Fin 2) :
    Δ ∣ Γ ∷ Δ[2].indexTy ∷ (Δ[2].body k [/ ⇡ (Δ[2].total fromMotive) , # 0 ])
      ⊢ fromMethod k ∶ Δ[2].methodTy k fromMotive := by
  tc

def mainMotive : Tm 4 (n + 2) :=
  Π̶ Two (Π̶ (Π̶ (# 2) (Π̶ (Id Two tt (# 1)) Emp))
    (Π̶ (Π̶ (Id Two ff (# 1)) (# 4)) (Π̶ (Id Two (test (# 4) (# 3)) (# 2)) Emp)))

def mainMethod : Fin 2 → Tm 4 (n + 2)
  | 0 => ƛ Two (ƛ (Π̶ (# 2) (Π̶ (Id Two tt (# 1)) Emp)) (ƛ (Π̶ (Id Two ff (# 1)) (# 4))
      (ƛ (Id Two (test (# 4) (yes (# 4) (# 3))) (# 2)) (# 2 # 4 # 0))))
  | 1 => ƛ Two (ƛ (Π̶ (# 2) (Π̶ (Id Two tt (# 1)) Emp)) (ƛ (Π̶ (Id Two ff (# 1)) (# 4))
      (ƛ (Id Two (test (# 4) (no (# 4) (ƛ (# 4) (# 4 # 0)))) (# 2)) (# 4 (# 1 # 0)))))

@[tc_lemma]
theorem mainMethod_typed (k : Fin 2) :
    Δ ∣ Γ ∷ Δ[2].indexTy ∷ (Δ[2].body k [/ ⇡ (Δ[2].total mainMotive) , # 0 ])
      ⊢ mainMethod k ∶ Δ[2].methodTy k mainMotive := by
  tc

@[expose]
public def Neg (A : Tm 4 n) : Tm 4 n := Π̶ A Emp

@[expose]
public def WeakLem : Tm 4 n := Π̶ (𝓤 0) (Dec (Neg # 0))

term_lemmas neg : Neg A in 4
term_lemmas weakLem : WeakLem in 4

@[tc_lemma]
theorem weakLem_typed : Δ ∣ Γ ⊢ WeakLem ∶ 𝓤 1 := by
  tc

def chi (w p : Tm 4 n) : Tm 4 n :=
  ƛ Pred (test (Neg (Neg (Id Pred # 0 (⇡ p)))) (⇡ w (Neg (Id Pred # 0 (⇡ p)))))

def inj (w p : Tm 4 n) : Tm 4 n := fold (chi w p)

term_lemmas chi : chi w p in 4
term_lemmas inj : inj w p in 4

@[tc_lemma]
theorem inj_typed (hw : Δ ∣ Γ ⊢ w ∶ WeakLem) (hp : Δ ∣ Γ ⊢ p ∶ Pred) : Δ ∣ Γ ⊢ inj w p ∶ T := by
  tc

def selfTm (w q : Tm 4 n) : Tm 4 n :=
  Tm.elim 2 Δ[2].arity selfMotive selfMethod (Neg (Neg (Id Pred q q))) (w (Neg (Id Pred q q)))
    (ƛ (Neg (Id Pred q q)) (# 0 (refl Pred ⇡ q)))

def fromTm (w q p h : Tm 4 n) : Tm 4 n :=
  Tm.elim 2 Δ[2].arity fromMotive fromMethod (Neg (Neg (Id Pred q p))) (w (Neg (Id Pred q p))) h

def injEq (w p q h : Tm 4 n) : Tm 4 n :=
  fromTm w q p (Tm.transport (ƛ T (Id Two (unfold # 0 (⇡ q)) tt)) (inj w p) h (selfTm w q))

@[tc_lemma]
theorem selfTm_typed (hw : Δ ∣ Γ ⊢ w ∶ WeakLem) (hq : Δ ∣ Γ ⊢ q ∶ Pred) :
    Δ ∣ Γ ⊢ selfTm w q ∶ Id Two (chi w q q) tt := by
  tc

@[tc_lemma]
theorem fromTm_typed (hw : Δ ∣ Γ ⊢ w ∶ WeakLem) (hp : Δ ∣ Γ ⊢ p ∶ Pred) (hq : Δ ∣ Γ ⊢ q ∶ Pred)
    (hh : Δ ∣ Γ ⊢ h ∶ Id Two (chi w p q) tt) :
    Δ ∣ Γ ⊢ fromTm w q p h ∶ Neg (Neg (Id Pred q p)) := by
  tc

@[tc_lemma]
theorem injEq_typed (hw : Δ ∣ Γ ⊢ w ∶ WeakLem) (hp : Δ ∣ Γ ⊢ p ∶ Pred) (hq : Δ ∣ Γ ⊢ q ∶ Pred)
    (hh : Δ ∣ Γ ⊢ h ∶ Id T (inj w p) (inj w q)) :
    Δ ∣ Γ ⊢ injEq w p q h ∶ Neg (Neg (Id Pred q p)) := by
  tc

def SCod (w t : Tm 4 n) : Tm 4 (n + 1) :=
  Σ̶ (Id T (inj (⇡ w) (# 0)) (⇡ t)) (Id Two ff (# 1 (⇡ ⇡ t)))

def S (w t : Tm 4 n) : Tm 4 n := Σ̶ Pred (SCod w t)

def d (w : Tm 4 n) : Tm 4 n :=
  ƛ T (test (Neg (Neg (S (⇡ w) (# 0)))) (⇡ w (Neg (S (⇡ w) (# 0)))))

term_lemmas SCod : SCod w t under 1 in 4
term_lemmas S : S w t in 4
term_lemmas d : d w in 4

@[tc_lemma]
theorem S_typed (hw : Δ ∣ Γ ⊢ w ∶ WeakLem) (ht : Δ ∣ Γ ⊢ t ∶ T) : Δ ∣ Γ ⊢ S w t ∶ 𝓤 0 := by
  tc

@[tc_lemma]
theorem d_typed (hw : Δ ∣ Γ ⊢ w ∶ WeakLem) : Δ ∣ Γ ⊢ d w ∶ Pred := by
  tc

@[tc_lemma]
theorem d_app (hw : Δ ∣ Γ ⊢ w ∶ WeakLem) (ht : Δ ∣ Γ ⊢ t ∶ T) :
    Δ ∣ Γ ⊢ d w t ≡ test (Neg (Neg (S w t))) (w (Neg (S w t))) ∶ Two := by
  tc

def yesBody (w s e : Tm 4 n) : Tm 4 n :=
  injEq w (pr₁ s) (d w) (pr₁ (pr₂ s))
    (ƛ (Id Pred (d w) (pr₁ s)) (neqFT (Tm.transport (ƛ Two (Id Two ff (# 0))) tt (⇡ e)
      (Tm.transport (ƛ Pred (Id Two ff (# 0 (⇡ ⇡ (inj w (d w)))))) (d (⇡ w)) (# 0)
        (pr₂ (pr₂ (⇡ s)))))))

def yesFn (w : Tm 4 n) : Tm 4 n :=
  ƛ (Neg (Neg (S w (inj w (d w))))) (ƛ (Id Two tt (d ⇡ w (inj ⇡ w (d ⇡ w))))
    (# 1 (ƛ (S ⇡ ⇡ w (inj ⇡ ⇡ w (d ⇡ ⇡ w))) (yesBody (⇡ ⇡ ⇡ w) (# 0) (# 1)))))

def mk (w : Tm 4 n) : Tm 4 n :=
  ƛ (Id Two ff (d w (inj w (d w)))) (ƛ (Neg (S ⇡ w (inj ⇡ w (d ⇡ w))))
    (# 0 ⸨ d ⇡ ⇡ w , ⸨ refl T (inj ⇡ ⇡ w (d ⇡ ⇡ w)) , # 1 ⸩[
      Id Two ff ⇡ (d ⇡ ⇡ w (inj ⇡ ⇡ w (d ⇡ ⇡ w))) ] ⸩[ SCod ⇡ ⇡ w (inj ⇡ ⇡ w (d ⇡ ⇡ w)) ]))

def refute (w : Tm 4 n) : Tm 4 n :=
  Tm.elim 2 Δ[2].arity mainMotive mainMethod (Neg (Neg (S w (inj w (d w)))))
    (w (Neg (S w (inj w (d w))))) (d w (inj w (d w))) (yesFn w) (mk w)
    (refl Two (d w (inj w (d w))))

@[tc_lemma]
theorem yesBody_typed (hw : Δ ∣ Γ ⊢ w ∶ WeakLem) (hs : Δ ∣ Γ ⊢ s ∶ S w (inj w (d w)))
    (he : Δ ∣ Γ ⊢ e ∶ Id Two tt (d w (inj w (d w)))) : Δ ∣ Γ ⊢ yesBody w s e ∶ Emp := by
  tc

@[tc_lemma]
theorem yesFn_typed (hw : Δ ∣ Γ ⊢ w ∶ WeakLem) :
    Δ ∣ Γ ⊢ yesFn w ∶ Π̶ (Neg (Neg (S w (inj w (d w)))))
      (Π̶ (Id Two tt (d (⇡ w) (inj (⇡ w) (d (⇡ w))))) Emp) := by
  tc

@[tc_lemma]
theorem mk_typed (hw : Δ ∣ Γ ⊢ w ∶ WeakLem) :
    Δ ∣ Γ ⊢ mk w ∶ Π̶ (Id Two ff (d w (inj w (d w))))
      (Neg (Neg (S (⇡ w) (inj (⇡ w) (d (⇡ w)))))) := by
  tc

@[tc_lemma]
theorem refute_typed (hw : Δ ∣ Γ ⊢ w ∶ WeakLem) : Δ ∣ Γ ⊢ refute w ∶ Emp := by
  tc

public def noWeakLem : Tm 4 n := ƛ WeakLem (refute (# 0))

@[tc_lemma]
public theorem not_weakLem : Δ ∣ ∅ ⊢ noWeakLem ∶ Π̶ WeakLem Emp := by
  tc

public theorem weakLem_not_derivable : ¬ ∃ t, Δ ∣ ∅ ⊢ t ∶ WeakLem :=
  fun ⟨_, ht⟩ => consistency_empty Δ_wf 0 rfl ⟨_, _, refute_typed ht⟩

namespace Choice

@[expose]
public def GlobalChoice : Tm 4 n := Π̶ (𝓤 0) (Dec # 0)

term_lemmas globalChoice : GlobalChoice in 4

def choice (l : Tm 4 n) : Tm 4 n := ƛ (𝓤 0) (⇡ l (Neg # 0))

term_lemmas choice : choice l in 4

@[tc_lemma]
theorem choice_typed (hl : Δ ∣ Γ ⊢ l ∶ GlobalChoice) : Δ ∣ Γ ⊢ choice l ∶ WeakLem := by
  tc

public def noGlobalChoice : Tm 4 n := ƛ GlobalChoice (refute (choice (# 0)))

@[tc_lemma]
public theorem not_globalChoice : Δ ∣ ∅ ⊢ noGlobalChoice ∶ Π̶ GlobalChoice Emp := by
  tc

public theorem globalChoice_not_derivable : ¬ ∃ t, Δ ∣ ∅ ⊢ t ∶ GlobalChoice :=
  fun ⟨_, ht⟩ => consistency_empty Δ_wf 0 rfl ⟨_, _, refute_typed (choice_typed ht)⟩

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

@[tc_lemma]
theorem funExt_typed : Δ ∣ Γ ⊢ FunExt ∶ 𝓤 1 := by
  tc

def isPropNeg (e A : Tm 4 n) : Tm 4 n :=
  ƛ (Neg A) (ƛ (Neg ⇡ A) (⇡ ⇡ e (⇡ ⇡ A) (ƛ ⇡ ⇡ A Emp) (# 1) (# 0)
    (ƛ ⇡ ⇡ A (absurd (Id Emp (# 2 # 0) (# 1 # 0)) (# 2 # 0)))))

def toWeakLem (e l : Tm 4 n) : Tm 4 n := ƛ (𝓤 0) (⇡ l (Neg (# 0)) (isPropNeg (⇡ e) (# 0)))

term_lemmas isPropNeg : isPropNeg e A in 4
term_lemmas toWeakLem : toWeakLem e l in 4

@[tc_lemma]
theorem toWeakLem_typed (he : Δ ∣ Γ ⊢ e ∶ FunExt) (hl : Δ ∣ Γ ⊢ l ∶ Lem) :
    Δ ∣ Γ ⊢ toWeakLem e l ∶ WeakLem := by
  tc

public def noLem : Tm 4 n := ƛ FunExt (ƛ Lem (refute (toWeakLem (# 1) (# 0))))

@[tc_lemma]
public theorem not_lem : Δ ∣ ∅ ⊢ noLem ∶ Π̶ FunExt (Π̶ Lem Emp) := by
  tc

theorem funext_realized
    (d : ⊨[W] ⟦ Δ ∣ (FunExt : Tm 4 0) ⟧ᵈ ∅ ∼ ⟦ Δ ∣ (FunExt : Tm 4 0) ⟧ᵈ ∅ ∈[ℓ] τ) :
    ⟦ Δ ∣ (ƛ ⊤̶ (ƛ ⊤̶ (ƛ ⊤̶ (ƛ ⊤̶ (ƛ ⊤̶ (refl ⊤̶ ⋆))))) : Tm 4 0) ⟧ᵈ ∅
      ~ ⟦ Δ ∣ (ƛ ⊤̶ (ƛ ⊤̶ (ƛ ⊤̶ (ƛ ⊤̶ (ƛ ⊤̶ (refl ⊤̶ ⋆))))) : Tm 4 0) ⟧ᵈ ∅ ∈ₚ τ := by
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
