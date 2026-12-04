module

public import PositiveTT.Typing.Typing
import PositiveTT.Examples.Util
import PositiveTT.Tactic.TypeChecker
import PositiveTT.Model.Realizability.Consistency
import PositiveTT.Model.Realizability.Valid
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

-- T. Coquand and C. Paulin, Inductively defined types, COLOG-88, LNCS 417, 50–66, 1990.
-- https://doi.org/10.1007/3-540-52335-9_47

open Realizability

namespace CoquandPaulin

-- §3.1: Φ(X) = ((X)Prop)Prop
@[expose]
public def Φ : Fin 1 → Tm 0 2
  | 0 => Π̶ (Π̶ (# 1 ⋆) (𝓤 0)) (𝓤 0)

@[expose]
public def Δ : Sig 1 := ∅ ∷ ⟨1, ⊤̶, 1, Φ⟩

public theorem Δ_wf : ⊢ Δ := by tc

-- §3.1: A = μ(Φ)
@[expose]
public def A : Tm 1 n := μ 0 ⋆

-- §3.1: intro : Φ(A) → A
@[expose]
public def intro (z : Tm 1 n) : Tm 1 n := Tm.ctor 0 0 z

@[expose]
public def PowA : Tm 1 n := Π̶ A (𝓤 0)

@[expose]
public def ΦA : Tm 1 n := Π̶ PowA (𝓤 0)

@[expose]
public def AFam : Tm 1 n := ƛ (μ 0 # 0) ⋆

@[expose]
public def ATotal : Tm 1 n := Δ[0].total ΦA ⋆

@[expose]
public def precompFst (y : Tm 1 n) : Tm 1 n := ƛ (⇡ y (pr₁ # 0))

@[expose]
public def matchMethod : Fin 1 → Tm 1 (n + 2)
  | 0 => ƛ (# 1 (precompFst # 0))

-- §3.1: match = rec(λz.Φ(π₁)(z))
@[expose]
public def match' : Tm 1 n := Δ[0].recursor matchMethod ⋆

@[expose]
public def pairMatch (c : Tm 1 n) : Tm 1 n := ⸨ c , match' c ⸩

@[expose]
public def precompPairMatch (k : Tm 1 n) : Tm 1 n := ƛ (⇡ k (pairMatch # 0))

public term_lemmas A : A in 1
public term_lemmas powA : PowA in 1
public term_lemmas φA : ΦA in 1
public term_lemmas aFam : AFam in 1
public term_lemmas aTotal : ATotal in 1
public term_lemmas precompFst : precompFst y in 1
public recursor_lemmas «match» : (Δ[0]) matchMethod in 1
public term_lemmas «match» : match' in 1
public term_lemmas pairMatch : pairMatch c in 1
public term_lemmas precompPairMatch : precompPairMatch k in 1

public theorem intro_typed (hz : Δ ∣ Γ ⊢ z ∶ ΦA) : Δ ∣ Γ ⊢ intro z ∶ A
  := by tc

public theorem point_typed : Δ ∣ Γ ⊢ (intro (ƛ ⊤̶)) ∶ A := by tc

public theorem match_typed : Δ ∣ Γ ⊢ match' ∶ Π̶ A ΦA := by
  apply TC.recursor (P := ΦA)
  tc

-- §3.1: match(intro(z)) = z
public theorem match_intro (hz : Δ ∣ Γ ⊢ z ∶ ΦA) : Δ ∣ Γ ⊢ match' (intro z) ≡ z ∶ ΦA := by
  apply TC.iota (P := ΦA)
  case h =>
    tc
    apply TC.lamβ (τ := Π̶ ATotal (𝓤 0))
    tc [match_typed]
  tc

-- §3.1: intro is an intensional injection
public theorem intro_inj (hz : Δ ∣ Γ ⊢ z ∶ ΦA) (hz' : Δ ∣ Γ ⊢ z' ∶ ΦA)
    (h : Δ ∣ Γ ⊢ intro z ≡ intro z' ∶ A) : Δ ∣ Γ ⊢ z ≡ z' ∶ ΦA :=
  (match_intro hz).symm.trans ((DefEq.app match_typed h).trans (match_intro hz'))

public theorem diagonal_fails : ¬ Δ ∣ ∅ ∷ A ⊢ Π̶ ΦA B ∶ 𝓤 0 := by
  intro h
  obtain ⟨W, hW⟩ := Sig.admissible Δ
  obtain ⟨_, _, hP, hp⟩ :=
    DefEq.sound Δ_wf (point_typed) hW (Models.nil _ W ∅ ∅)
  obtain ⟨_, _, hR, hr⟩ := h.sound Δ_wf hW ((Models.nil _ W ∅ ∅).cons hP hp)
  obtain rfl := Decode.univ_eq hR
  obtain ⟨_, hc⟩ := univRel_iff.mp hr
  simp [ΦA, PowA, A] at hc hP
  obtain ⟨_, _, hF, -, -⟩ := Decode.pi_inv hc
  obtain ⟨_, _, hG, -, -⟩ := Decode.pi_inv hF
  obtain ⟨_, _, hH, cod, -⟩ := Decode.pi_inv hG
  obtain rfl := Decode.left_eq hH hP
  obtain ⟨lt, -⟩ := DecodeAt.univ_left (cod _ _ hp : ⊨[W] Dinf.univ 0 ∼ Dinf.univ 0 ∈[0] _)
  exact absurd lt (Nat.lt_irrefl 0)

end CoquandPaulin
