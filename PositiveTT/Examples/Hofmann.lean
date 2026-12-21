module

public import PositiveTT.Typing.Typing
import PositiveTT.Tactic.TypeChecker
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

-- U. Berger, R. Matthes and A. Setzer, Martin Hofmann's case for non-strictly positive data types,
-- TYPES 2018, LIPIcs 130, 1:1–1:22, 2019.
-- https://doi.org/10.4230/LIPIcs.TYPES.2018.1

namespace Hofmann

@[expose]
public def natBody : Fin 2 → Tm 0 2
  | 0 => ⊤̶
  | 1 => # 1 # 0

@[expose]
public def listBody : Fin 2 → Tm 1 2
  | 0 => ⊤̶
  | 1 => Σ̶ (μ 0 ⋆) (# 2 # 1)

-- Sect. 3: Rou with constructors Over and Next
@[expose]
public def rouBody : Fin 2 → Tm 2 2
  | 0 => ⊤̶
  | 1 => Π̶ (Π̶ (# 1 # 0) (μ 1 ⋆)) (μ 1 ⋆)

@[expose]
public def treeBody : Fin 2 → Tm 3 2
  | 0 => μ 0 ⋆
  | 1 => Σ̶ (# 1 # 0) (Σ̶ (μ 0 ⋆) (# 3 # 2))

@[expose]
public def Δ : Sig 4 :=
  ∅ ∷ ⟨0, ⊤̶, 2, natBody⟩ ∷ ⟨0, ⊤̶, 2, listBody⟩ ∷ ⟨0, ⊤̶, 2, rouBody⟩ ∷ ⟨0, ⊤̶, 2, treeBody⟩

public theorem Δ_wf : ⊢ Δ := by
  tc

@[expose]
public def NatN : Tm 4 n := μ 0 ⋆

@[expose]
public def ListN : Tm 4 n := μ 1 ⋆

@[expose]
public def Rou : Tm 4 n := μ 2 ⋆

@[expose]
public def Tree : Tm 4 n := μ 3 ⋆

@[expose]
public def nil : Tm 4 n := Tm.ctor 1 0 ⋆ ⋆

@[expose]
public def cons (a l : Tm 4 n) : Tm 4 n := Tm.ctor 1 1 ⋆ ⸨ a , l ⸩[ ListN ]

@[expose]
public def Over : Tm 4 n := Tm.ctor 2 0 ⋆ ⋆

@[expose]
public def Next (f : Tm 4 n) : Tm 4 n := Tm.ctor 2 1 ⋆ f

@[expose]
public def Leaf (a : Tm 4 n) : Tm 4 n := Tm.ctor 3 0 ⋆ a

@[expose]
public def Node (l a r : Tm 4 n) : Tm 4 n := Tm.ctor 3 1 ⋆ ⸨ l , ⸨ a , r ⸩[ Tree ] ⸩[ Σ̶ NatN Tree ]

-- Sect. 3: continuations k : Rou → List ℕ
@[expose]
public def Cont : Tm 4 n := Π̶ Rou ListN

-- Sect. 3: functionals f : (Rou → List ℕ) → List ℕ
@[expose]
public def Functional : Tm 4 n := Π̶ Cont ListN

@[expose]
public def extractMethod : Fin 2 → Tm 4 (n + 2)
  | 0 => nil
  | 1 => # 0 (ƛ (Δ[2].total ListN ⋆) (pr₂ # 0))

-- Sect. 3: extract
@[expose]
public def extract : Tm 4 n := Δ[2].recursor ListN extractMethod ⋆

@[expose]
public def unfoldMethod : Fin 2 → Tm 4 (n + 2)
  | 0 => ƛ Cont (# 0 Over)
  | 1 => ƛ Cont (# 1 (ƛ (Δ[2].total Functional ⋆) (# 1 (pr₁ # 0))))

@[expose]
public def unfold : Tm 4 n := Δ[2].recursor Functional unfoldMethod ⋆

@[expose]
public def RouEndo : Tm 4 n := Π̶ Rou Rou

-- k ↦ k ∘ g ∘ h
@[expose]
public def compose (g h : Tm 4 n) : Tm 4 n := ƛ Cont (ƛ Rou (# 1 (⇡ ⇡ g (⇡ ⇡ h # 0))))

-- Next (k ↦ cons (a, unfold c q)), with k bound in q
@[expose]
public def brNext (a c : Tm 4 n) (q : Tm 4 (n + 1)) : Tm 4 n :=
  Next (ƛ Cont (cons (⇡ a) (unfold (⇡ c) q)))

-- c ↦ Next (k ↦ cons (a, unfold c (q k)))
@[expose]
public def brStep (a q : Tm 4 n) : Tm 4 n := ƛ Rou (brNext (⇡ a) (# 0) (⇡ ⇡ q # 0))

@[expose]
public def brMethod : Fin 2 → Tm 4 (n + 2)
  | 0 => brStep (# 0) (ƛ Cont (# 0))
  | 1 => brStep (pr₁ (pr₂ # 0)) (compose (pr₂ (pr₁ # 0)) (pr₂ (pr₂ (pr₂ # 0))))

-- Sect. 3: br
@[expose]
public def br : Tm 4 n := Δ[3].recursor RouEndo brMethod ⋆

-- Sect. 3: breadthfirst
@[expose]
public def breadthfirst : Tm 4 n := ƛ Tree (extract (br # 0 Over))

term_lemmas natN : NatN in 4
term_lemmas listN : ListN in 4
term_lemmas rou : Rou in 4
term_lemmas tree : Tree in 4
term_lemmas nil : nil in 4
term_lemmas cons : cons a l in 4
term_lemmas over : Over in 4
term_lemmas next : Next f in 4
term_lemmas cont : Cont in 4
term_lemmas functional : Functional in 4
recursor_lemmas extract : Δ[2] ListN extractMethod in 4
term_lemmas extract : extract in 4
recursor_lemmas unfold : Δ[2] Functional unfoldMethod in 4
term_lemmas unfold : unfold in 4
term_lemmas rouEndo : RouEndo in 4
term_lemmas compose : compose g h in 4

term_lemmas brNext : brNext a c (q under 1) in 4
term_lemmas brStep : brStep a q in 4
recursor_lemmas br : Δ[3] RouEndo brMethod in 4
term_lemmas br : br in 4
term_lemmas breadthfirst : breadthfirst in 4

@[tc_lemma]
public theorem extract_typed : Δ ∣ Γ ⊢ extract ∶ Cont := by
  tc

-- Sect. 3: extract Over = []
@[tc_lemma]
public theorem extract_over : Δ ∣ Γ ⊢ extract Over ≡ nil ∶ ListN := by
  tc

-- Sect. 3: extract (Next f) = f extract
@[tc_lemma]
public theorem extract_next (hf : Δ ∣ Γ ⊢ f ∶ Functional) :
    Δ ∣ Γ ⊢ extract (Next f) ≡ f extract ∶ ListN := by
  tc

@[tc_lemma]
public theorem unfold_typed : Δ ∣ Γ ⊢ unfold ∶ Π̶ Rou Functional := by
  tc

@[tc_lemma]
public theorem unfold_over (hk : Δ ∣ Γ ⊢ k ∶ Cont) : Δ ∣ Γ ⊢ unfold Over k ≡ k Over ∶ ListN := by
  tc

@[tc_lemma]
public theorem unfold_next (hf : Δ ∣ Γ ⊢ f ∶ Functional) (hk : Δ ∣ Γ ⊢ k ∶ Cont) :
    Δ ∣ Γ ⊢ unfold (Next f) k ≡ f k ∶ ListN := by
  tc

@[tc_lemma]
public theorem br_typed : Δ ∣ Γ ⊢ br ∶ Π̶ Tree RouEndo := by
  tc

@[tc_lemma]
public theorem br_leaf (ha : Δ ∣ Γ ⊢ a ∶ NatN) (hc : Δ ∣ Γ ⊢ c ∶ Rou) :
    Δ ∣ Γ ⊢ br (Leaf a) c ≡ brNext a c (# 0) ∶ Rou := by
  tc

@[tc_lemma]
public theorem br_node (hl : Δ ∣ Γ ⊢ l ∶ Tree) (ha : Δ ∣ Γ ⊢ a ∶ NatN) (hl' : Δ ∣ Γ ⊢ l' ∶ Tree)
    (hc : Δ ∣ Γ ⊢ c ∶ Rou) :
    Δ ∣ Γ ⊢ br (Node l a l') c ≡ brNext a c (compose (br ⇡ l) (br ⇡ l') # 0) ∶ Rou := by
  tc

@[tc_lemma]
public theorem breadthfirst_typed : Δ ∣ Γ ⊢ breadthfirst ∶ Π̶ Tree ListN := by
  tc

-- Sect. 3: breadthfirst t = extract (br t Over)
@[tc_lemma]
public theorem breadthfirst_app (ht : Δ ∣ Γ ⊢ t ∶ Tree) :
    Δ ∣ Γ ⊢ breadthfirst t ≡ extract (br t Over) ∶ ListN := by
  tc

end Hofmann
