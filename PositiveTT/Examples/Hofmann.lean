module

public import PositiveTT.Typing.Typing
import PositiveTT.Examples.Util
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
public def ListN : Tm 4 n := μ 1 ⋆

@[expose]
public def Rou : Tm 4 n := μ 2 ⋆

@[expose]
public def nil : Tm 4 n := Tm.ctor 1 0 ⋆

@[expose]
public def Over : Tm 4 n := Tm.ctor 2 0 ⋆

@[expose]
public def Next (f : Tm 4 n) : Tm 4 n := Tm.ctor 2 1 f

-- Sect. 3: continuations k : Rou → List ℕ
@[expose]
public def Cont : Tm 4 n := Π̶ Rou ListN

-- Sect. 3: functionals f : (Rou → List ℕ) → List ℕ
@[expose]
public def Functional : Tm 4 n := Π̶ Cont ListN

@[expose]
public def RouFam : Tm 4 n := ƛ (μ 2 # 0) ⋆

@[expose]
public def RouTotal (i : Tm 4 n) : Tm 4 n := Δ[2].total ListN i

@[expose]
public def takeResult : Tm 4 n := ƛ (pr₂ # 0)

@[expose]
public def extractMethod : Fin 2 → Tm 4 (n + 2)
  | 0 => nil
  | 1 => # 0 takeResult

-- Sect. 3: extract
@[expose]
public def extract : Tm 4 n := Δ[2].recursor extractMethod ⋆

@[expose]
public def extractPair (c : Tm 4 n) : Tm 4 n := ⸨ c , extract c ⸩

@[expose]
public def precompExtractPair (k : Tm 4 n) : Tm 4 n := ƛ (⇡ k (extractPair # 0))

public term_lemmas listN : ListN in 4
public term_lemmas rou : Rou in 4
public term_lemmas rouFam : RouFam in 4
public term_lemmas rouTotal : RouTotal i in 4
public term_lemmas takeResult : takeResult in 4
public recursor_lemmas extract : (Δ[2]) extractMethod in 4
public term_lemmas extract : extract in 4
public term_lemmas extractPair : extractPair c in 4
public term_lemmas precompExtractPair : precompExtractPair k in 4

public theorem listN_typed : Δ ∣ Γ ⊢ ListN ∶ 𝓤 0 := by
  tc

public theorem rou_typed : Δ ∣ Γ ⊢ Rou ∶ 𝓤 0 := by
  tc

public theorem cont_typed : Δ ∣ Γ ⊢ Cont ∶ 𝓤 0 := by
  tc [rou_typed, listN_typed]

public theorem over_typed : Δ ∣ Γ ⊢ Over ∶ Rou := by
  tc

public theorem rouFam_defEq : Δ ∣ Γ ⊢ RouFam ≡ Rou ∶ 𝓤 0 := by
  tc

public theorem functional_defEq : Δ ∣ Γ ⊢ Functional ≡ Π̶ (Π̶ RouFam ListN) ListN ∶ 𝓤 0 := by
  tc [rouFam_defEq, listN_typed]

public theorem rouTotal_defEq (hi : Δ ∣ Γ ⊢ i ∶ ⊤̶) :
    Δ ∣ Γ ⊢ RouTotal i ≡ Σ̶ (μ 2 i) ListN ∶ 𝓤 0 := by
  tc [listN_typed]

public theorem takeResult_body_typed (hi : Δ ∣ Γ ⊢ i ∶ ⊤̶) :
    Δ ∣ Γ ∷ RouTotal i ⊢ pr₂ # 0 ∶ ListN := by
  tc [rouTotal_defEq]

public theorem takeResult_typed (hi : Δ ∣ Γ ⊢ i ∶ ⊤̶) :
    Δ ∣ Γ ⊢ takeResult ∶ Π̶ (RouTotal i) ListN := by
  tc [listN_typed, rouTotal_defEq, takeResult_body_typed]

public theorem extractMethod_typed (k : Fin 2) :
    Δ ∣ Γ ∷ ⊤̶ ∷ (Δ[2].body k [/ ⇡ (Δ[2].total ListN) , # 0 ])
      ⊢ extractMethod k ∶ Δ[2].methodTy k ListN := by
  tc [rouTotal_defEq]

public theorem extract_typed : Δ ∣ Γ ⊢ extract ∶ Cont := by
  apply TC.recursor (P := ListN)
  tc [listN_typed]

-- Sect. 3: extract Over = []
public theorem extract_over : Δ ∣ Γ ⊢ extract Over ≡ nil ∶ ListN := by
  apply TC.iota (P := ListN)
  tc [listN_typed]

public theorem extractPair_typed (hc : Δ ∣ Γ ⊢ c ∶ Rou) :
    Δ ∣ Γ ⊢ extractPair c ∶ RouTotal ⋆ := by
  tc [rou_typed, listN_typed, extract_typed, rouTotal_defEq]

public theorem precompExtractPair_typed (hk : Δ ∣ Γ ⊢ k ∶ Π̶ (RouTotal ⋆) ListN) :
    Δ ∣ Γ ⊢ precompExtractPair k ∶ Π̶ RouFam ListN := by
  tc [rouFam_defEq, rouTotal_defEq, extractPair_typed]

public theorem precompExtractPair_takeResult :
    Δ ∣ Γ ⊢ precompExtractPair takeResult ≡ extract ∶ Π̶ RouFam ListN := by
  tc [precompExtractPair, rouFam_defEq, rouTotal_defEq, extract_typed, extractPair_typed]

public theorem up_next (h : 1 < Δ[2].arity) (f : Tm 4 n) :
    Δ[2].up ⟨1, h⟩ extractMethod ⋆ f = ƛ (⇡ f (precompExtractPair # 0)) := by
  show (Π̶ (Π̶ (# 1 # 0) (μ 1 ⋆)) (μ 1 ⋆) : Tm 4 2).map 1
    (Subst.pair (ƛ (μ 2 # 0)) ⋆) (Δ[2].recursor extractMethod) f = _
  simp [Tm.weaken, precompExtractPair, extractPair, extract]

-- Sect. 3: extract (Next f) = f extract
public theorem extract_next (hf : Δ ∣ Γ ⊢ f ∶ Functional) :
    Δ ∣ Γ ⊢ extract (Next f) ≡ f extract ∶ ListN := by
  apply TC.iota (Δ := Δ) (c := 2) (i := ⋆) (P := ListN) (he := extractMethod_typed)
  tc [up_next, functional_defEq, extract_typed, takeResult_typed (i := ⋆), precompExtractPair_typed,
    precompExtractPair_takeResult]

@[expose]
public def unfoldMotive : Tm 4 n := Π̶ Cont ListN

@[expose]
public def unfoldMethod : Fin 2 → Tm 4 (n + 2)
  | 0 => ƛ (# 0 Over)
  | 1 => ƛ (# 1 (ƛ (# 1 (pr₁ # 0))))

@[expose]
public def unfold : Tm 4 n := Δ[2].recursor unfoldMethod ⋆

@[expose]
public def unfoldPair (c : Tm 4 n) : Tm 4 n := ⸨ c , unfold c ⸩

@[expose]
public def precompUnfoldPair (k : Tm 4 n) : Tm 4 n := ƛ (⇡ k (unfoldPair # 0))

@[expose]
public def UnfoldTotal (i : Tm 4 n) : Tm 4 n := Δ[2].total unfoldMotive i

@[expose]
public def precompFst (k : Tm 4 n) : Tm 4 n := ƛ (⇡ k (pr₁ # 0))

public term_lemmas cont : Cont in 4
public term_lemmas over : Over in 4
public term_lemmas unfoldMotive : unfoldMotive in 4
public term_lemmas unfoldTotal : UnfoldTotal i in 4
public recursor_lemmas unfold : (Δ[2]) unfoldMethod in 4
public term_lemmas unfold : unfold in 4
public term_lemmas unfoldPair : unfoldPair c in 4
public term_lemmas precompUnfoldPair : precompUnfoldPair k in 4
public term_lemmas precompFst : precompFst k in 4

public theorem unfoldMotive_typed : Δ ∣ Γ ⊢ unfoldMotive ∶ 𝓤 0 := by
  tc [cont_typed, listN_typed]

public theorem unfoldTotal_defEq (hi : Δ ∣ Γ ⊢ i ∶ ⊤̶) :
    Δ ∣ Γ ⊢ UnfoldTotal i ≡ Σ̶ (μ 2 i) unfoldMotive ∶ 𝓤 0 := by
  tc [unfoldMotive_typed]

public theorem unfoldMethod_typed (k : Fin 2) :
    Δ ∣ Γ ∷ ⊤̶ ∷ (Δ[2].body k [/ ⇡ (Δ[2].total unfoldMotive) , # 0 ])
      ⊢ unfoldMethod k ∶ Δ[2].methodTy k unfoldMotive := by
  tc [listN_typed, cont_typed, over_typed, unfoldTotal_defEq]

public theorem unfold_typed : Δ ∣ Γ ⊢ unfold ∶ Π̶ Rou unfoldMotive := by
  apply TC.recursor (P := unfoldMotive)
  tc [unfoldMotive_typed]

public theorem unfoldUp_next (h : 1 < Δ[2].arity) (f : Tm 4 n) :
    Δ[2].up ⟨1, h⟩ unfoldMethod ⋆ f = ƛ (⇡ f (precompUnfoldPair # 0)) := by
  show (Π̶ (Π̶ (# 1 # 0) (μ 1 ⋆)) (μ 1 ⋆) : Tm 4 2).map 1
    (Subst.pair (ƛ (μ 2 # 0)) ⋆) (Δ[2].recursor unfoldMethod) f = _
  simp [Tm.weaken, precompUnfoldPair, unfoldPair, unfold]

public theorem unfold_over_step : Δ ∣ Γ ⊢ unfold Over ≡ ƛ (# 0 Over) ∶ unfoldMotive := by
  apply TC.iota (P := unfoldMotive)
  tc [unfoldMotive_typed]

public theorem unfold_over (hk : Δ ∣ Γ ⊢ k ∶ Cont) : Δ ∣ Γ ⊢ unfold Over k ≡ k Over ∶ ListN := by
  tc [rouFam_defEq, functional_defEq, unfold_over_step]

public theorem unfoldPair_typed (hc : Δ ∣ Γ ⊢ c ∶ Rou) : Δ ∣ Γ ⊢ unfoldPair c ∶ UnfoldTotal ⋆ := by
  tc [unfoldTotal_defEq, rou_typed, unfoldMotive_typed, unfold_typed]

public theorem precompFst_body_typed (hk : Δ ∣ Γ ⊢ k ∶ Cont) :
    Δ ∣ Γ ∷ UnfoldTotal ⋆ ⊢ ⇡ k (pr₁ # 0) ∶ ListN := by
  tc [Cont, unfoldTotal_defEq]

public theorem precompFst_typed (hk : Δ ∣ Γ ⊢ k ∶ Cont) :
    Δ ∣ Γ ⊢ precompFst k ∶ Π̶ (UnfoldTotal ⋆) ListN := by
  tc [listN_typed, unfoldTotal_defEq, precompFst_body_typed]

public theorem precompUnfoldPair_typed (hq : Δ ∣ Γ ⊢ q ∶ Π̶ (UnfoldTotal ⋆) ListN) :
    Δ ∣ Γ ⊢ precompUnfoldPair q ∶ Π̶ RouFam ListN := by
  tc [rouFam_defEq, functional_defEq, unfoldTotal_defEq, unfoldPair_typed]

public theorem precompFst_unfoldPair (hk : Δ ∣ Γ ⊢ k ∶ Cont) (hc : Δ ∣ Γ ⊢ c ∶ Rou) :
    Δ ∣ Γ ⊢ precompFst k (unfoldPair c) ≡ k c ∶ ListN := by
  tc [precompFst, precompFst_body_typed, unfoldPair_typed, unfold_typed]

public theorem precompUnfoldPair_precompFst (hk : Δ ∣ Γ ⊢ k ∶ Cont) :
    Δ ∣ Γ ⊢ precompUnfoldPair (precompFst k) ≡ k ∶ Cont := by
  tc [precompUnfoldPair, precompFst_unfoldPair]

public theorem unfoldNextMethod_body_typed (hf : Δ ∣ Γ ⊢ f ∶ Π̶ (Π̶ RouFam ListN) ListN) :
    Δ ∣ Γ ∷ Cont ⊢ (ƛ (⇡ ⇡ f (precompUnfoldPair # 0))) (ƛ (# 1 (pr₁ # 0))) ∶ ListN := by
  apply DefEq.app (τ := Π̶ (UnfoldTotal ⋆) ListN) (υ := ListN)
  · tc [Cont, listN_typed, unfoldTotal_defEq, precompUnfoldPair_typed]
  · tc [Cont, listN_typed, unfoldTotal_defEq]

public theorem unfold_next (hf : Δ ∣ Γ ⊢ f ∶ Functional) (hk : Δ ∣ Γ ⊢ k ∶ Cont) :
    Δ ∣ Γ ⊢ unfold (Next f) k ≡ f k ∶ ListN := by
  apply TC.head_step
  case hf =>
    apply TC.iota (Δ := Δ) (c := 2) (i := ⋆) (P := unfoldMotive) (he := unfoldMethod_typed)
    tc [unfoldUp_next, functional_defEq, unfoldNextMethod_body_typed]
  tc [unfoldNextMethod_body_typed, precompFst_typed, precompUnfoldPair_typed,
    precompUnfoldPair_precompFst]

@[expose]
public def NatN : Tm 4 n := μ 0 ⋆

@[expose]
public def Tree : Tm 4 n := μ 3 ⋆

@[expose]
public def cons (p : Tm 4 n) : Tm 4 n := Tm.ctor 1 1 p

@[expose]
public def Leaf (a : Tm 4 n) : Tm 4 n := Tm.ctor 3 0 a

@[expose]
public def Node (l a r : Tm 4 n) : Tm 4 n := Tm.ctor 3 1 ⸨ l , ⸨ a , r ⸩ ⸩

@[expose]
public def RouEndo : Tm 4 n := Π̶ Rou Rou

@[expose]
public def ContEndo : Tm 4 n := Π̶ Cont Cont

-- a subtree paired with its image under br
@[expose]
public def TreeHyp : Tm 4 n := Σ̶ Tree RouEndo

-- k ↦ k ∘ g ∘ h
@[expose]
public def compose (g h : Tm 4 n) : Tm 4 n := ƛ (ƛ (# 1 (⇡ ⇡ g (⇡ ⇡ h # 0))))

-- Next (k ↦ cons (a, unfold c q)), with k bound in q
@[expose]
public def brNext (a c : Tm 4 n) (q : Tm 4 (n + 1)) : Tm 4 n :=
  Next (ƛ (cons ⸨ ⇡ a , unfold (⇡ c) q ⸩))

-- c ↦ Next (k ↦ cons (a, unfold c (q k)))
@[expose]
public def brStep (a q : Tm 4 n) : Tm 4 n := ƛ (brNext (⇡ a) (# 0) (⇡ ⇡ q # 0))

@[expose]
public def brMethod : Fin 2 → Tm 4 (n + 2)
  | 0 => brStep (# 0) (ƛ (# 0))
  | 1 => brStep (pr₁ (pr₂ # 0)) (compose (pr₂ (pr₁ # 0)) (pr₂ (pr₂ (pr₂ # 0))))

-- Sect. 3: br
@[expose]
public def br : Tm 4 n := Δ[3].recursor brMethod ⋆

@[expose]
public def TreeTotal (i : Tm 4 n) : Tm 4 n := Δ[3].total RouEndo i

-- Sect. 3: breadthfirst
@[expose]
public def breadthfirst : Tm 4 n := ƛ (extract (br # 0 Over))

public term_lemmas natN : NatN in 4
public term_lemmas tree : Tree in 4
public term_lemmas rouEndo : RouEndo in 4
public term_lemmas contEndo : ContEndo in 4
public term_lemmas treeHyp : TreeHyp in 4
public term_lemmas treeTotal : TreeTotal i in 4
public term_lemmas next : Next f in 4
public term_lemmas cons : cons p in 4
public term_lemmas leaf : Leaf a in 4
public term_lemmas node : Node l a r in 4
public term_lemmas compose : compose g h in 4
@[simp]
public theorem brNext_subst (σ : Subst n m 4) (a c : Tm 4 n) (q : Tm 4 (n + 1)) :
    (brNext a c q).subst σ = brNext (a.subst σ) (c.subst σ) (q.subst σ.lift) := by
  simp [brNext]

public term_lemmas brStep : brStep a q in 4
public recursor_lemmas br : (Δ[3]) brMethod in 4
public term_lemmas br : br in 4
public term_lemmas breadthfirst : breadthfirst in 4

public theorem brUp_leaf (h : 0 < Δ[3].arity) (a : Tm 4 n) : Δ[3].up ⟨0, h⟩ brMethod ⋆ a = a := by
  show (μ 0 ⋆ : Tm 4 2).map 1 (Subst.pair (ƛ (μ 3 # 0)) ⋆) (Δ[3].recursor brMethod) a = _
  simp

-- each subtree of a node paired with its image under br
@[expose]
public def nodeUp (t : Tm 4 n) : Tm 4 n :=
  ⸨ ⸨ pr₁ t , br (pr₁ t) ⸩ , ⸨ pr₁ (pr₂ t) , ⸨ pr₂ (pr₂ t) , br (pr₂ (pr₂ t)) ⸩ ⸩ ⸩

public theorem brUp_node (h : 1 < Δ[3].arity) (t : Tm 4 n) : Δ[3].up ⟨1, h⟩ brMethod ⋆ t = nodeUp t := by
  show (Σ̶ (# 1 # 0) (Σ̶ (μ 0 ⋆) (# 3 # 2)) : Tm 4 2).map 1
    (Subst.pair (ƛ (μ 3 # 0)) ⋆) (Δ[3].recursor brMethod) t = _
  simp [br, nodeUp, Subst.extend, Subst.pair]
  exact ⟨rfl, rfl⟩

public theorem natN_typed : Δ ∣ Γ ⊢ NatN ∶ 𝓤 0 := by
  tc

public theorem tree_typed : Δ ∣ Γ ⊢ Tree ∶ 𝓤 0 := by
  tc

public theorem rouEndo_typed : Δ ∣ Γ ⊢ RouEndo ∶ 𝓤 0 := by
  tc [rou_typed]

public theorem treeTotal_defEq (hi : Δ ∣ Γ ⊢ i ∶ ⊤̶) :
    Δ ∣ Γ ⊢ TreeTotal i ≡ Σ̶ (μ 3 i) RouEndo ∶ 𝓤 0 := by
  tc [rouEndo_typed]

public theorem cons_congr (ha : Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ NatN) (hl : Δ ∣ Γ ⊢ l₁ ≡ l₂ ∶ ListN) :
    Δ ∣ Γ ⊢ cons ⸨ a₁ , l₁ ⸩ ≡ cons ⸨ a₂ , l₂ ⸩ ∶ ListN := by
  tc [natN_typed, listN_typed]

public theorem next_congr (hf : Δ ∣ Γ ⊢ f₁ ≡ f₂ ∶ Functional) :
    Δ ∣ Γ ⊢ Next f₁ ≡ Next f₂ ∶ Rou := by
  tc [functional_defEq]

public theorem brNext_congr (ha : Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ NatN) (hc : Δ ∣ Γ ⊢ c₁ ≡ c₂ ∶ Rou)
    (hq : Δ ∣ Γ ∷ Cont ⊢ q₁ ≡ q₂ ∶ Cont) :
    Δ ∣ Γ ⊢ brNext a₁ c₁ q₁ ≡ brNext a₂ c₂ q₂ ∶ Rou := by
  tc [unfold_typed]

public theorem brStep_congr (ha : Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ NatN) (hq : Δ ∣ Γ ⊢ q₁ ≡ q₂ ∶ ContEndo) :
    Δ ∣ Γ ⊢ brStep a₁ q₁ ≡ brStep a₂ q₂ ∶ RouEndo := by
  tc [rouFam_defEq, functional_defEq, unfold_typed, cons_congr, next_congr]

public theorem brStep_app (ha : Δ ∣ Γ ⊢ a ∶ NatN) (hq : Δ ∣ Γ ⊢ q ∶ ContEndo) (hc : Δ ∣ Γ ⊢ c ∶ Rou) :
    Δ ∣ Γ ⊢ brStep a q c ≡ brNext a c (⇡ q # 0) ∶ Rou := by
  tc [brStep, rouFam_defEq, functional_defEq, unfold_typed, cons_congr, next_congr]

public theorem compose_congr (hg : Δ ∣ Γ ⊢ g₁ ≡ g₂ ∶ RouEndo) (hh : Δ ∣ Γ ⊢ h₁ ≡ h₂ ∶ RouEndo) :
    Δ ∣ Γ ⊢ compose g₁ h₁ ≡ compose g₂ h₂ ∶ ContEndo := by
  tc [RouEndo, cont_typed, listN_typed, rou_typed]

public theorem brMethod_typed (k : Fin 2) :
    Δ ∣ Γ ∷ ⊤̶ ∷ (Δ[3].body k [/ ⇡ (Δ[3].total RouEndo) , # 0 ])
      ⊢ brMethod k ∶ Δ[3].methodTy k RouEndo := by
  tc [treeTotal_defEq, brStep_congr, compose_congr]

public theorem br_typed : Δ ∣ Γ ⊢ br ∶ Π̶ Tree RouEndo := by
  apply TC.recursor (P := RouEndo)
  tc [treeTotal_defEq, brStep_congr, compose_congr]

public theorem rouEndo_app (hf : Δ ∣ Γ ⊢ f₁ ≡ f₂ ∶ RouEndo) (hc : Δ ∣ Γ ⊢ c₁ ≡ c₂ ∶ Rou) :
    Δ ∣ Γ ⊢ f₁ c₁ ≡ f₂ c₂ ∶ Rou := by
  tc

public theorem br_leaf (ha : Δ ∣ Γ ⊢ a ∶ NatN) (hc : Δ ∣ Γ ⊢ c ∶ Rou) :
    Δ ∣ Γ ⊢ br (Leaf a) c ≡ brNext a c (# 0) ∶ Rou := by
  apply TC.head_step
  case hf =>
    apply TC.iota (Δ := Δ) (c := 3) (i := ⋆) (P := RouEndo) (he := brMethod_typed)
    tc [brUp_leaf, unfold_typed]
  tc [brNext_congr]

public theorem br_app (hl : Δ ∣ Γ ⊢ l₁ ≡ l₂ ∶ Tree) : Δ ∣ Γ ⊢ br l₁ ≡ br l₂ ∶ RouEndo := by
  tc [br_typed]

public theorem nodeUp_left (hl : Δ ∣ Γ ⊢ l ∶ Tree) (ha : Δ ∣ Γ ⊢ a ∶ NatN) (hl' : Δ ∣ Γ ⊢ l' ∶ Tree) :
    Δ ∣ Γ ⊢ pr₂ (pr₁ (nodeUp ⸨ l , ⸨ a , l' ⸩ ⸩)) ≡ br l ∶ RouEndo := by
  tc [br_typed, br_app]

public theorem nodeUp_label (hl : Δ ∣ Γ ⊢ l ∶ Tree) (ha : Δ ∣ Γ ⊢ a ∶ NatN) (hl' : Δ ∣ Γ ⊢ l' ∶ Tree) :
    Δ ∣ Γ ⊢ pr₁ (pr₂ (nodeUp ⸨ l , ⸨ a , l' ⸩ ⸩)) ≡ a ∶ NatN := by
  tc [br_app]

public theorem nodeUp_right (hl : Δ ∣ Γ ⊢ l ∶ Tree) (ha : Δ ∣ Γ ⊢ a ∶ NatN) (hl' : Δ ∣ Γ ⊢ l' ∶ Tree) :
    Δ ∣ Γ ⊢ pr₂ (pr₂ (pr₂ (nodeUp ⸨ l , ⸨ a , l' ⸩ ⸩))) ≡ br l' ∶ RouEndo := by
  tc [br_typed, br_app]

public theorem br_node (hl : Δ ∣ Γ ⊢ l ∶ Tree) (ha : Δ ∣ Γ ⊢ a ∶ NatN) (hl' : Δ ∣ Γ ⊢ l' ∶ Tree)
    (hc : Δ ∣ Γ ⊢ c ∶ Rou) :
    Δ ∣ Γ ⊢ br (Node l a l') c ≡ brNext a c (compose (br ⇡ l) (br ⇡ l') # 0) ∶ Rou := by
  apply TC.head_step (f' := brStep a (compose (br l) (br l')))
  case hf =>
    apply TC.iota (Δ := Δ) (c := 3) (i := ⋆) (P := RouEndo) (he := brMethod_typed)
    tc [brUp_node, br_typed, nodeUp_left, nodeUp_label, nodeUp_right, compose_congr, brStep_congr]
  tc [br_typed, compose_congr, brStep_app, brNext_congr]

public theorem breadthfirst_body_typed : Δ ∣ Γ ∷ Tree ⊢ extract (br # 0 Over) ∶ ListN := by
  refine DefEq.app (τ := Rou) (υ := ListN) extract_typed ?_
  refine rouEndo_app ?_ over_typed
  exact br_app (DefEq.var .here)

public theorem breadthfirst_typed : Δ ∣ Γ ⊢ breadthfirst ∶ Π̶ Tree ListN := by
  tc [listN_typed, tree_typed, breadthfirst_body_typed]

-- Sect. 3: breadthfirst t = extract (br t Over)
public theorem breadthfirst_app (ht : Δ ∣ Γ ⊢ t ∶ Tree) :
    Δ ∣ Γ ⊢ breadthfirst t ≡ extract (br t Over) ∶ ListN := by
  tc [extract_typed, br_typed]

end Hofmann
