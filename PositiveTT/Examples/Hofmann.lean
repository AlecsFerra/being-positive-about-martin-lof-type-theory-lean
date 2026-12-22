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
public def levelsBody : Fin 2 → Tm 4 2
  | 0 => ⊤̶
  | 1 => Σ̶ (μ 1 ⋆) (# 2 # 1)

@[expose]
public def Δ : Sig 5 :=
  ∅ ∷ ⟨0, ⊤̶, 2, natBody⟩ ∷ ⟨0, ⊤̶, 2, listBody⟩ ∷ ⟨0, ⊤̶, 2, rouBody⟩ ∷ ⟨0, ⊤̶, 2, treeBody⟩ ∷
    ⟨0, ⊤̶, 2, levelsBody⟩

public theorem Δ_wf : ⊢ Δ := by
  tc

@[expose]
public def ListN : Tm 5 n := μ 1 ⋆

@[expose]
public def Rou : Tm 5 n := μ 2 ⋆

@[expose]
public def nil : Tm 5 n := Tm.ctor 1 0 ⋆

@[expose]
public def Over : Tm 5 n := Tm.ctor 2 0 ⋆

@[expose]
public def Next (f : Tm 5 n) : Tm 5 n := Tm.ctor 2 1 f

-- Sect. 3: continuations k : Rou → List ℕ
@[expose]
public def Cont : Tm 5 n := Π̶ Rou ListN

-- Sect. 3: functionals f : (Rou → List ℕ) → List ℕ
@[expose]
public def Functional : Tm 5 n := Π̶ Cont ListN

@[expose]
public def RouFam : Tm 5 n := ƛ (μ 2 # 0) ⋆

@[expose]
public def RouTotal (i : Tm 5 n) : Tm 5 n := Δ[2].total ListN i

@[expose]
public def takeResult : Tm 5 n := ƛ (pr₂ # 0)

@[expose]
public def extractMethod : Fin 2 → Tm 5 (n + 2)
  | 0 => nil
  | 1 => # 0 takeResult

-- Sect. 3: extract
@[expose]
public def extract : Tm 5 n := Δ[2].recursor extractMethod ⋆

@[expose]
public def extractPair (c : Tm 5 n) : Tm 5 n := ⸨ c , extract c ⸩

@[expose]
public def precompExtractPair (k : Tm 5 n) : Tm 5 n := ƛ (⇡ k (extractPair # 0))

term_lemmas listN : ListN in 5
term_lemmas rou : Rou in 5
term_lemmas rouFam : RouFam in 5
term_lemmas rouTotal : RouTotal i in 5
term_lemmas takeResult : takeResult in 5
recursor_lemmas extract : Δ[2] extractMethod in 5
term_lemmas extract : extract in 5
term_lemmas extractPair : extractPair c in 5
term_lemmas precompExtractPair : precompExtractPair k in 5

theorem listN_typed : Δ ∣ Γ ⊢ ListN ∶ 𝓤 0 := by
  tc

theorem rou_typed : Δ ∣ Γ ⊢ Rou ∶ 𝓤 0 := by
  tc

theorem cont_typed : Δ ∣ Γ ⊢ Cont ∶ 𝓤 0 := by
  tc

theorem over_typed : Δ ∣ Γ ⊢ Over ∶ Rou := by
  tc

theorem rouFam_defEq : Δ ∣ Γ ⊢ RouFam ≡ Rou ∶ 𝓤 0 := by
  tc

theorem functional_defEq : Δ ∣ Γ ⊢ Functional ≡ Π̶ (Π̶ RouFam ListN) ListN ∶ 𝓤 0 := by
  tc

theorem rouTotal_defEq (hi : Δ ∣ Γ ⊢ i ∶ ⊤̶) :
    Δ ∣ Γ ⊢ RouTotal i ≡ Σ̶ (μ 2 i) ListN ∶ 𝓤 0 := by
  tc

theorem takeResult_body_typed (hi : Δ ∣ Γ ⊢ i ∶ ⊤̶) :
    Δ ∣ Γ ∷ RouTotal i ⊢ pr₂ # 0 ∶ ListN := by
  tc

theorem takeResult_typed (hi : Δ ∣ Γ ⊢ i ∶ ⊤̶) :
    Δ ∣ Γ ⊢ takeResult ∶ Π̶ (RouTotal i) ListN := by
  tc

theorem extractMethod_typed (k : Fin 2) :
    Δ ∣ Γ ∷ ⊤̶ ∷ (Δ[2].body k [/ ⇡ (Δ[2].total ListN) , # 0 ])
      ⊢ extractMethod k ∶ Δ[2].methodTy k ListN := by
  tc

public theorem extract_typed : Δ ∣ Γ ⊢ extract ∶ Cont := by
  apply TC.recursor (P := ListN)
  tc

-- Sect. 3: extract Over = []
public theorem extract_over : Δ ∣ Γ ⊢ extract Over ≡ nil ∶ ListN := by
  apply TC.iota (P := ListN)
  tc

theorem extractPair_typed (hc : Δ ∣ Γ ⊢ c ∶ Rou) :
    Δ ∣ Γ ⊢ extractPair c ∶ RouTotal ⋆ := by
  tc [extract_typed]

theorem precompExtractPair_typed (hk : Δ ∣ Γ ⊢ k ∶ Π̶ (RouTotal ⋆) ListN) :
    Δ ∣ Γ ⊢ precompExtractPair k ∶ Π̶ RouFam ListN := by
  tc [extractPair_typed]

theorem precompExtractPair_takeResult :
    Δ ∣ Γ ⊢ precompExtractPair takeResult ≡ extract ∶ Π̶ RouFam ListN := by
  tc [extract_typed]

theorem up_next (h : 1 < Δ[2].arity) (f : Tm 5 n) :
    Δ[2].map ⟨1, h⟩ extractMethod ⋆ f = ƛ (⇡ f (precompExtractPair # 0)) := by
  tc [precompExtractPair, extractPair, extract]

-- Sect. 3: extract (Next f) = f extract
public theorem extract_next (hf : Δ ∣ Γ ⊢ f ∶ Functional) :
    Δ ∣ Γ ⊢ extract (Next f) ≡ f extract ∶ ListN := by
  apply TC.iota (Δ := Δ) (c := 2) (i := ⋆) (P := ListN) (he := extractMethod_typed)
  tc [extract_typed, takeResult_typed (i := ⋆)]

@[expose]
public def unfoldMotive : Tm 5 n := Π̶ Cont ListN

@[expose]
public def unfoldMethod : Fin 2 → Tm 5 (n + 2)
  | 0 => ƛ (# 0 Over)
  | 1 => ƛ (# 1 (ƛ (# 1 (pr₁ # 0))))

@[expose]
public def unfold : Tm 5 n := Δ[2].recursor unfoldMethod ⋆

@[expose]
public def unfoldPair (c : Tm 5 n) : Tm 5 n := ⸨ c , unfold c ⸩

@[expose]
public def precompUnfoldPair (k : Tm 5 n) : Tm 5 n := ƛ (⇡ k (unfoldPair # 0))

@[expose]
public def UnfoldTotal (i : Tm 5 n) : Tm 5 n := Δ[2].total unfoldMotive i

@[expose]
public def precompFst (k : Tm 5 n) : Tm 5 n := ƛ (⇡ k (pr₁ # 0))

term_lemmas cont : Cont in 5
term_lemmas over : Over in 5
term_lemmas unfoldMotive : unfoldMotive in 5
term_lemmas unfoldTotal : UnfoldTotal i in 5
recursor_lemmas unfold : Δ[2] unfoldMethod in 5
term_lemmas unfold : unfold in 5
term_lemmas unfoldPair : unfoldPair c in 5
term_lemmas precompUnfoldPair : precompUnfoldPair k in 5
term_lemmas precompFst : precompFst k in 5

theorem unfoldMotive_typed : Δ ∣ Γ ⊢ unfoldMotive ∶ 𝓤 0 := by
  tc

theorem unfoldTotal_defEq (hi : Δ ∣ Γ ⊢ i ∶ ⊤̶) :
    Δ ∣ Γ ⊢ UnfoldTotal i ≡ Σ̶ (μ 2 i) unfoldMotive ∶ 𝓤 0 := by
  tc

theorem unfoldMethod_typed (k : Fin 2) :
    Δ ∣ Γ ∷ ⊤̶ ∷ (Δ[2].body k [/ ⇡ (Δ[2].total unfoldMotive) , # 0 ])
      ⊢ unfoldMethod k ∶ Δ[2].methodTy k unfoldMotive := by
  tc

public theorem unfold_typed : Δ ∣ Γ ⊢ unfold ∶ Π̶ Rou unfoldMotive := by
  apply TC.recursor (P := unfoldMotive)
  tc

theorem unfoldUp_next (h : 1 < Δ[2].arity) (f : Tm 5 n) :
    Δ[2].map ⟨1, h⟩ unfoldMethod ⋆ f = ƛ (⇡ f (precompUnfoldPair # 0)) := by
  tc [precompUnfoldPair, unfoldPair, unfold]

theorem unfold_over_step : Δ ∣ Γ ⊢ unfold Over ≡ ƛ (# 0 Over) ∶ unfoldMotive := by
  apply TC.iota (P := unfoldMotive)
  tc

public theorem unfold_over (hk : Δ ∣ Γ ⊢ k ∶ Cont) : Δ ∣ Γ ⊢ unfold Over k ≡ k Over ∶ ListN := by
  tc [unfold_over_step]

theorem unfoldPair_typed (hc : Δ ∣ Γ ⊢ c ∶ Rou) : Δ ∣ Γ ⊢ unfoldPair c ∶ UnfoldTotal ⋆ := by
  tc [unfold_typed]

theorem precompFst_body_typed (hk : Δ ∣ Γ ⊢ k ∶ Cont) :
    Δ ∣ Γ ∷ UnfoldTotal ⋆ ⊢ ⇡ k (pr₁ # 0) ∶ ListN := by
  tc

theorem precompFst_typed (hk : Δ ∣ Γ ⊢ k ∶ Cont) :
    Δ ∣ Γ ⊢ precompFst k ∶ Π̶ (UnfoldTotal ⋆) ListN := by
  tc

theorem precompUnfoldPair_typed (hq : Δ ∣ Γ ⊢ q ∶ Π̶ (UnfoldTotal ⋆) ListN) :
    Δ ∣ Γ ⊢ precompUnfoldPair q ∶ Π̶ RouFam ListN := by
  tc [unfoldPair_typed]

theorem precompFst_unfoldPair (hk : Δ ∣ Γ ⊢ k ∶ Cont) (hc : Δ ∣ Γ ⊢ c ∶ Rou) :
    Δ ∣ Γ ⊢ precompFst k (unfoldPair c) ≡ k c ∶ ListN := by
  tc [unfold_typed]

theorem precompUnfoldPair_precompFst (hk : Δ ∣ Γ ⊢ k ∶ Cont) :
    Δ ∣ Γ ⊢ precompUnfoldPair (precompFst k) ≡ k ∶ Cont := by
  tc [precompFst_unfoldPair]

theorem unfoldNextMethod_body_typed (hf : Δ ∣ Γ ⊢ f ∶ Π̶ (Π̶ RouFam ListN) ListN) :
    Δ ∣ Γ ∷ Cont ⊢ (ƛ (⇡ ⇡ f (precompUnfoldPair # 0))) (ƛ (# 1 (pr₁ # 0))) ∶ ListN := by
  apply TC.app (τ := Π̶ (UnfoldTotal ⋆) ListN)
  tc [precompUnfoldPair_typed]

public theorem unfold_next (hf : Δ ∣ Γ ⊢ f ∶ Functional) (hk : Δ ∣ Γ ⊢ k ∶ Cont) :
    Δ ∣ Γ ⊢ unfold (Next f) k ≡ f k ∶ ListN := by
  apply TC.head_step
  case hf =>
    apply TC.iota (Δ := Δ) (c := 2) (i := ⋆) (P := unfoldMotive) (he := unfoldMethod_typed)
    tc [unfoldUp_next, unfoldNextMethod_body_typed]
  tc [unfoldNextMethod_body_typed, precompFst_typed, precompUnfoldPair_typed,
    precompUnfoldPair_precompFst]

@[expose]
public def NatN : Tm 5 n := μ 0 ⋆

@[expose]
public def Tree : Tm 5 n := μ 3 ⋆

@[expose]
public def cons (p : Tm 5 n) : Tm 5 n := Tm.ctor 1 1 p

@[expose]
public def Leaf (a : Tm 5 n) : Tm 5 n := Tm.ctor 3 0 a

@[expose]
public def Node (l a r : Tm 5 n) : Tm 5 n := Tm.ctor 3 1 ⸨ l , ⸨ a , r ⸩ ⸩

@[expose]
public def RouEndo : Tm 5 n := Π̶ Rou Rou

@[expose]
public def ContEndo : Tm 5 n := Π̶ Cont Cont

-- a subtree paired with its image under br
@[expose]
public def TreeHyp : Tm 5 n := Σ̶ Tree RouEndo

-- k ↦ k ∘ g ∘ h
@[expose]
public def compose (g h : Tm 5 n) : Tm 5 n := ƛ (ƛ (# 1 (⇡ ⇡ g (⇡ ⇡ h # 0))))

-- Next (k ↦ cons (a, unfold c q)), with k bound in q
@[expose]
public def brNext (a c : Tm 5 n) (q : Tm 5 (n + 1)) : Tm 5 n :=
  Next (ƛ (cons ⸨ ⇡ a , unfold (⇡ c) q ⸩))

-- c ↦ Next (k ↦ cons (a, unfold c (q k)))
@[expose]
public def brStep (a q : Tm 5 n) : Tm 5 n := ƛ (brNext (⇡ a) (# 0) (⇡ ⇡ q # 0))

@[expose]
public def brMethod : Fin 2 → Tm 5 (n + 2)
  | 0 => brStep (# 0) (ƛ (# 0))
  | 1 => brStep (pr₁ (pr₂ # 0)) (compose (pr₂ (pr₁ # 0)) (pr₂ (pr₂ (pr₂ # 0))))

-- Sect. 3: br
@[expose]
public def br : Tm 5 n := Δ[3].recursor brMethod ⋆

@[expose]
public def TreeTotal (i : Tm 5 n) : Tm 5 n := Δ[3].total RouEndo i

-- Sect. 3: breadthfirst
@[expose]
public def breadthfirst : Tm 5 n := ƛ (extract (br # 0 Over))

term_lemmas natN : NatN in 5
term_lemmas tree : Tree in 5
term_lemmas rouEndo : RouEndo in 5
term_lemmas contEndo : ContEndo in 5
term_lemmas treeHyp : TreeHyp in 5
term_lemmas treeTotal : TreeTotal i in 5
term_lemmas next : Next f in 5
term_lemmas cons : cons p in 5
term_lemmas leaf : Leaf a in 5
term_lemmas node : Node l a r in 5
term_lemmas compose : compose g h in 5
@[simp]
theorem brNext_subst (σ : Subst n m 5) (a c : Tm 5 n) (q : Tm 5 (n + 1)) :
    (brNext a c q).subst σ = brNext (a.subst σ) (c.subst σ) (q.subst σ.lift) := by
  tc

term_lemmas brStep : brStep a q in 5
recursor_lemmas br : Δ[3] brMethod in 5
term_lemmas br : br in 5
term_lemmas breadthfirst : breadthfirst in 5

theorem brUp_leaf (h : 0 < Δ[3].arity) (a : Tm 5 n) : Δ[3].map ⟨0, h⟩ brMethod ⋆ a = a := by
  tc

-- each subtree of a node paired with its image under br
@[expose]
public def nodeUp (t : Tm 5 n) : Tm 5 n :=
  ⸨ ⸨ pr₁ t , br (pr₁ t) ⸩ , ⸨ pr₁ (pr₂ t) , ⸨ pr₂ (pr₂ t) , br (pr₂ (pr₂ t)) ⸩ ⸩ ⸩

theorem brUp_node (h : 1 < Δ[3].arity) (t : Tm 5 n) : Δ[3].map ⟨1, h⟩ brMethod ⋆ t = nodeUp t := by
  tc [br, nodeUp]

theorem natN_typed : Δ ∣ Γ ⊢ NatN ∶ 𝓤 0 := by
  tc

theorem tree_typed : Δ ∣ Γ ⊢ Tree ∶ 𝓤 0 := by
  tc

theorem rouEndo_typed : Δ ∣ Γ ⊢ RouEndo ∶ 𝓤 0 := by
  tc

theorem treeTotal_defEq (hi : Δ ∣ Γ ⊢ i ∶ ⊤̶) :
    Δ ∣ Γ ⊢ TreeTotal i ≡ Σ̶ (μ 3 i) RouEndo ∶ 𝓤 0 := by
  tc

theorem cons_congr (ha : Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ NatN) (hl : Δ ∣ Γ ⊢ l₁ ≡ l₂ ∶ ListN) :
    Δ ∣ Γ ⊢ cons ⸨ a₁ , l₁ ⸩ ≡ cons ⸨ a₂ , l₂ ⸩ ∶ ListN := by
  tc

theorem next_congr (hf : Δ ∣ Γ ⊢ f₁ ≡ f₂ ∶ Functional) :
    Δ ∣ Γ ⊢ Next f₁ ≡ Next f₂ ∶ Rou := by
  tc

theorem brNext_congr (ha : Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ NatN) (hc : Δ ∣ Γ ⊢ c₁ ≡ c₂ ∶ Rou)
    (hq : Δ ∣ Γ ∷ Cont ⊢ q₁ ≡ q₂ ∶ Cont) :
    Δ ∣ Γ ⊢ brNext a₁ c₁ q₁ ≡ brNext a₂ c₂ q₂ ∶ Rou := by
  tc [unfold_typed]

theorem brStep_congr (ha : Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ NatN) (hq : Δ ∣ Γ ⊢ q₁ ≡ q₂ ∶ ContEndo) :
    Δ ∣ Γ ⊢ brStep a₁ q₁ ≡ brStep a₂ q₂ ∶ RouEndo := by
  tc [unfold_typed]

theorem brStep_app (ha : Δ ∣ Γ ⊢ a ∶ NatN) (hq : Δ ∣ Γ ⊢ q ∶ ContEndo) (hc : Δ ∣ Γ ⊢ c ∶ Rou) :
    Δ ∣ Γ ⊢ brStep a q c ≡ brNext a c (⇡ q # 0) ∶ Rou := by
  tc [unfold_typed]

theorem compose_congr (hg : Δ ∣ Γ ⊢ g₁ ≡ g₂ ∶ RouEndo) (hh : Δ ∣ Γ ⊢ h₁ ≡ h₂ ∶ RouEndo) :
    Δ ∣ Γ ⊢ compose g₁ h₁ ≡ compose g₂ h₂ ∶ ContEndo := by
  tc

theorem brMethod_typed (k : Fin 2) :
    Δ ∣ Γ ∷ ⊤̶ ∷ (Δ[3].body k [/ ⇡ (Δ[3].total RouEndo) , # 0 ])
      ⊢ brMethod k ∶ Δ[3].methodTy k RouEndo := by
  tc [brStep_congr]

public theorem br_typed : Δ ∣ Γ ⊢ br ∶ Π̶ Tree RouEndo := by
  apply TC.recursor (P := RouEndo)
  tc [brStep_congr]

theorem rouEndo_app (hf : Δ ∣ Γ ⊢ f₁ ≡ f₂ ∶ RouEndo) (hc : Δ ∣ Γ ⊢ c₁ ≡ c₂ ∶ Rou) :
    Δ ∣ Γ ⊢ f₁ c₁ ≡ f₂ c₂ ∶ Rou := by
  tc

public theorem br_leaf (ha : Δ ∣ Γ ⊢ a ∶ NatN) (hc : Δ ∣ Γ ⊢ c ∶ Rou) :
    Δ ∣ Γ ⊢ br (Leaf a) c ≡ brNext a c (# 0) ∶ Rou := by
  apply TC.head_step
  case hf =>
    apply TC.iota (Δ := Δ) (c := 3) (i := ⋆) (P := RouEndo) (he := brMethod_typed)
    tc [unfold_typed]
  tc [brNext_congr]

theorem br_app (hl : Δ ∣ Γ ⊢ l₁ ≡ l₂ ∶ Tree) : Δ ∣ Γ ⊢ br l₁ ≡ br l₂ ∶ RouEndo := by
  tc [br_typed]

theorem nodeUp_left (hl : Δ ∣ Γ ⊢ l ∶ Tree) (ha : Δ ∣ Γ ⊢ a ∶ NatN) (hl' : Δ ∣ Γ ⊢ l' ∶ Tree) :
    Δ ∣ Γ ⊢ pr₂ (pr₁ (nodeUp ⸨ l , ⸨ a , l' ⸩ ⸩)) ≡ br l ∶ RouEndo := by
  tc [br_typed]

theorem nodeUp_label (hl : Δ ∣ Γ ⊢ l ∶ Tree) (ha : Δ ∣ Γ ⊢ a ∶ NatN) (hl' : Δ ∣ Γ ⊢ l' ∶ Tree) :
    Δ ∣ Γ ⊢ pr₁ (pr₂ (nodeUp ⸨ l , ⸨ a , l' ⸩ ⸩)) ≡ a ∶ NatN := by
  tc [br_app]

theorem nodeUp_right (hl : Δ ∣ Γ ⊢ l ∶ Tree) (ha : Δ ∣ Γ ⊢ a ∶ NatN) (hl' : Δ ∣ Γ ⊢ l' ∶ Tree) :
    Δ ∣ Γ ⊢ pr₂ (pr₂ (pr₂ (nodeUp ⸨ l , ⸨ a , l' ⸩ ⸩))) ≡ br l' ∶ RouEndo := by
  tc [br_typed]

public theorem br_node (hl : Δ ∣ Γ ⊢ l ∶ Tree) (ha : Δ ∣ Γ ⊢ a ∶ NatN) (hl' : Δ ∣ Γ ⊢ l' ∶ Tree)
    (hc : Δ ∣ Γ ⊢ c ∶ Rou) :
    Δ ∣ Γ ⊢ br (Node l a l') c ≡ brNext a c (compose (br ⇡ l) (br ⇡ l') # 0) ∶ Rou := by
  apply TC.head_step (f' := brStep a (compose (br l) (br l')))
  case hf =>
    apply TC.iota (Δ := Δ) (c := 3) (i := ⋆) (P := RouEndo) (he := brMethod_typed)
    tc [br_typed, brStep_congr]
  tc [br_typed, brNext_congr]

theorem breadthfirst_body_typed : Δ ∣ Γ ∷ Tree ⊢ extract (br # 0 Over) ∶ ListN := by
  tc [extract_typed, br_typed]

public theorem breadthfirst_typed : Δ ∣ Γ ⊢ breadthfirst ∶ Π̶ Tree ListN := by
  tc [breadthfirst_body_typed]

-- Sect. 3: breadthfirst t = extract (br t Over)
public theorem breadthfirst_app (ht : Δ ∣ Γ ⊢ t ∶ Tree) :
    Δ ∣ Γ ⊢ breadthfirst t ≡ extract (br t Over) ∶ ListN := by
  tc [extract_typed, br_typed]

@[expose]
public def Levels : Tm 5 n := μ 4 ⋆

@[expose]
public def noLevels : Tm 5 n := Tm.ctor 4 0 ⋆

@[expose]
public def addLevel (l ls : Tm 5 n) : Tm 5 n := Tm.ctor 4 1 ⸨ l , ls ⸩

@[expose]
public def ListEndo : Tm 5 n := Π̶ ListN ListN

@[expose]
public def appendMethod : Fin 2 → Tm 5 (n + 2)
  | 0 => ƛ # 0
  | 1 => ƛ (cons ⸨ pr₁ # 1 , pr₂ (pr₂ # 1) # 0 ⸩)

@[expose]
public def append : Tm 5 n := Δ[1].recursor appendMethod ⋆

@[expose]
public def concatMethod : Fin 2 → Tm 5 (n + 2)
  | 0 => nil
  | 1 => append (pr₁ # 0) (pr₂ (pr₂ # 0))

@[expose]
public def concat : Tm 5 n := Δ[4].recursor concatMethod ⋆

@[expose]
public def firstMethod : Fin 2 → Tm 5 (n + 2)
  | 0 => nil
  | 1 => pr₁ # 0

@[expose]
public def first : Tm 5 n := Δ[4].recursor firstMethod ⋆

@[expose]
public def restMethod : Fin 2 → Tm 5 (n + 2)
  | 0 => noLevels
  | 1 => pr₁ (pr₂ # 0)

@[expose]
public def rest : Tm 5 n := Δ[4].recursor restMethod ⋆

@[expose]
public def LevelsEndo : Tm 5 n := Π̶ Levels Levels

@[expose]
public def levelsStep (a q : Tm 5 n) : Tm 5 n :=
  ƛ (addLevel (cons ⸨ ⇡ a , first # 0 ⸩) (⇡ q (rest # 0)))

@[expose]
public def levelsMethod : Fin 2 → Tm 5 (n + 2)
  | 0 => levelsStep (# 0) (ƛ # 0)
  | 1 => levelsStep (pr₁ (pr₂ # 0)) (ƛ (pr₂ (pr₁ # 1) (pr₂ (pr₂ (pr₂ # 1)) # 0)))

@[expose]
public def levels : Tm 5 n := Δ[3].recursor levelsMethod ⋆

term_lemmas levelsTy : Levels in 5
term_lemmas noLevels : noLevels in 5
term_lemmas addLevel : addLevel l ls in 5
term_lemmas listEndo : ListEndo in 5
recursor_lemmas append : Δ[1] appendMethod in 5
term_lemmas append : append in 5
recursor_lemmas concat : Δ[4] concatMethod in 5
term_lemmas concat : concat in 5
recursor_lemmas first : Δ[4] firstMethod in 5
term_lemmas first : first in 5
recursor_lemmas rest : Δ[4] restMethod in 5
term_lemmas rest : rest in 5
term_lemmas levelsEndo : LevelsEndo in 5
term_lemmas levelsStep : levelsStep a q in 5
recursor_lemmas levels : Δ[3] levelsMethod in 5
term_lemmas levels : levels in 5

theorem append_typed : Δ ∣ Γ ⊢ append ∶ Π̶ ListN ListEndo := by
  apply TC.recursor (Δ := Δ) (c := 1) (P := ListEndo)
  tc

theorem concat_typed : Δ ∣ Γ ⊢ concat ∶ Π̶ Levels ListN := by
  apply TC.recursor (Δ := Δ) (c := 4) (P := ListN)
  tc [append_typed]

theorem first_typed : Δ ∣ Γ ⊢ first ∶ Π̶ Levels ListN := by
  apply TC.recursor (Δ := Δ) (c := 4) (P := ListN)
  tc

theorem rest_typed : Δ ∣ Γ ⊢ rest ∶ Π̶ Levels Levels := by
  apply TC.recursor (Δ := Δ) (c := 4) (P := Levels)
  tc

theorem levelsStep_congr (ha : Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ NatN) (hq : Δ ∣ Γ ⊢ q₁ ≡ q₂ ∶ LevelsEndo) :
    Δ ∣ Γ ⊢ levelsStep a₁ q₁ ≡ levelsStep a₂ q₂ ∶ LevelsEndo := by
  tc [first_typed, rest_typed]

theorem levels_typed : Δ ∣ Γ ⊢ levels ∶ Π̶ Tree LevelsEndo := by
  apply TC.recursor (Δ := Δ) (c := 3) (P := LevelsEndo)
  tc [levelsStep_congr]

theorem append_nil (hm : Δ ∣ Γ ⊢ m ∶ ListN) : Δ ∣ Γ ⊢ append nil m ≡ m ∶ ListN := by
  apply TC.head_step (f' := ƛ # 0)
  case hf =>
    apply TC.iota (Δ := Δ) (c := 1) (i := ⋆) (P := ListEndo)
    tc
  tc

theorem append_cons (ha : Δ ∣ Γ ⊢ a ∶ NatN) (hl : Δ ∣ Γ ⊢ l ∶ ListN) (hm : Δ ∣ Γ ⊢ m ∶ ListN) :
    Δ ∣ Γ ⊢ append (cons ⸨ a , l ⸩) m ≡ cons ⸨ a , append l m ⸩ ∶ ListN := by
  apply TC.head_step (f' := ƛ (cons ⸨ ⇡ a , append ⇡ l # 0 ⸩))
  case hf =>
    apply TC.iota (Δ := Δ) (c := 1) (i := ⋆) (P := ListEndo)
    tc [append_typed]
  tc [append_typed]

theorem concat_nil : Δ ∣ Γ ⊢ concat noLevels ≡ nil ∶ ListN := by
  apply TC.iota (Δ := Δ) (c := 4) (P := ListN)
  tc [append_typed]

theorem concat_add (hl : Δ ∣ Γ ⊢ l ∶ ListN) (hs : Δ ∣ Γ ⊢ ls ∶ Levels) :
    Δ ∣ Γ ⊢ concat (addLevel l ls) ≡ append l (concat ls) ∶ ListN := by
  apply TC.iota (Δ := Δ) (c := 4) (P := ListN)
  tc [append_typed, concat_typed]

theorem first_none : Δ ∣ Γ ⊢ first noLevels ≡ nil ∶ ListN := by
  apply TC.iota (Δ := Δ) (c := 4) (P := ListN)
  tc

theorem first_add (hl : Δ ∣ Γ ⊢ l ∶ ListN) (hs : Δ ∣ Γ ⊢ ls ∶ Levels) :
    Δ ∣ Γ ⊢ first (addLevel l ls) ≡ l ∶ ListN := by
  apply TC.iota (Δ := Δ) (c := 4) (P := ListN)
  tc [first_typed]

theorem rest_none : Δ ∣ Γ ⊢ rest noLevels ≡ noLevels ∶ Levels := by
  apply TC.iota (Δ := Δ) (c := 4) (P := Levels)
  tc

theorem rest_add (hl : Δ ∣ Γ ⊢ l ∶ ListN) (hs : Δ ∣ Γ ⊢ ls ∶ Levels) :
    Δ ∣ Γ ⊢ rest (addLevel l ls) ≡ ls ∶ Levels := by
  apply TC.iota (Δ := Δ) (c := 4) (P := Levels)
  tc [rest_typed]

theorem levels_leaf (ha : Δ ∣ Γ ⊢ a ∶ NatN) (hs : Δ ∣ Γ ⊢ ls ∶ Levels) :
    Δ ∣ Γ ⊢ levels (Leaf a) ls ≡ addLevel (cons ⸨ a , first ls ⸩) (rest ls) ∶ Levels := by
  apply TC.head_step (f' := levelsStep a (ƛ # 0))
  case hf =>
    apply TC.iota (Δ := Δ) (c := 3) (i := ⋆) (P := LevelsEndo)
    tc [levelsStep_congr]
  tc [first_typed, rest_typed]

theorem levels_node (hl : Δ ∣ Γ ⊢ l ∶ Tree) (ha : Δ ∣ Γ ⊢ a ∶ NatN) (hr : Δ ∣ Γ ⊢ r ∶ Tree)
    (hs : Δ ∣ Γ ⊢ ls ∶ Levels) :
    Δ ∣ Γ ⊢ levels (Node l a r) ls
      ≡ addLevel (cons ⸨ a , first ls ⸩) (levels l (levels r (rest ls))) ∶ Levels := by
  apply TC.head_step (f' := levelsStep a (ƛ (levels ⇡ l (levels ⇡ r # 0))))
  case hf =>
    apply TC.iota (Δ := Δ) (c := 3) (i := ⋆) (P := LevelsEndo)
    tc [levelsStep_congr, levels_typed, first_typed, rest_typed]
  tc [levels_typed, first_typed, rest_typed]

@[expose]
public def Unfolds (c l c' : Tm 5 n) : Tm 5 n :=
  Π̶ Cont (Id ListN (unfold ⇡ c # 0) (append ⇡ l (# 0 ⇡ c')))

@[expose]
public def representsMethod : Fin 2 → Tm 5 (n + 2)
  | 0 => ƛ (Π̶ Cont (Id ListN (unfold # 1 # 0) (# 0 Over)))
  | 1 => ƛ (Σ̶ Rou (Σ̶ (pr₂ (pr₂ # 2) # 0) (Unfolds # 2 (pr₁ # 3) # 1)))

@[expose]
public def Represents : Tm 5 n := Δ[4].recursor representsMethod ⋆

term_lemmas unfolds : Unfolds c l c' in 5
recursor_lemmas represents : Δ[4] representsMethod in 5
term_lemmas represents : Represents in 5

theorem unfolds_typed (hc : Δ ∣ Γ ⊢ c ∶ Rou) (hl : Δ ∣ Γ ⊢ l ∶ ListN) (hc' : Δ ∣ Γ ⊢ c' ∶ Rou) :
    Δ ∣ Γ ⊢ Unfolds c l c' ∶ 𝓤 0 := by
  tc [unfold_typed, append_typed]

theorem represents_typed : Δ ∣ Γ ⊢ Represents ∶ Π̶ Levels (Π̶ Rou (𝓤 0)) := by
  apply TC.recursor (Δ := Δ) (c := 4) (P := Π̶ Rou (𝓤 0))
  tc [unfold_typed, unfolds_typed, append_typed]

theorem represents_none (hc : Δ ∣ Γ ⊢ c ∶ Rou) :
    Δ ∣ Γ ⊢ Represents noLevels c ≡ Π̶ Cont (Id ListN (unfold ⇡ c # 0) (# 0 Over)) ∶ 𝓤 0 := by
  apply TC.head_step (f' := ƛ (Π̶ Cont (Id ListN (unfold # 1 # 0) (# 0 Over))))
  case hf =>
    apply TC.iota (Δ := Δ) (c := 4) (i := ⋆) (P := Π̶ Rou (𝓤 0))
    tc [unfold_typed, unfolds_typed, append_typed]
  tc [unfold_typed]

theorem represents_add (hl : Δ ∣ Γ ⊢ l ∶ ListN) (hs : Δ ∣ Γ ⊢ ls ∶ Levels) (hc : Δ ∣ Γ ⊢ c ∶ Rou) :
    Δ ∣ Γ ⊢ Represents (addLevel l ls) c
      ≡ Σ̶ Rou (Σ̶ (Represents ⇡ ls # 0) (Unfolds (⇡ ⇡ c) (⇡ ⇡ l) # 1)) ∶ 𝓤 0 := by
  apply TC.head_step (f' := ƛ (Σ̶ Rou (Σ̶ (Represents (⇡ ⇡ ls) # 0) (Unfolds # 2 (⇡ ⇡ ⇡ l) # 1))))
  case hf =>
    apply TC.iota (Δ := Δ) (c := 4) (i := ⋆) (P := Π̶ Rou (𝓤 0))
    tc [unfold_typed, unfolds_typed, append_typed, represents_typed]
  tc [unfold_typed, append_typed, represents_typed]

@[expose]
public def congr (p : Tm 5 n) : Tm 5 n := J refl p

@[expose]
public def trans (p q : Tm 5 n) : Tm 5 n := J p q

term_lemmas congr : congr p in 5
term_lemmas trans : trans p q in 5

theorem congr_cons (ha : Δ ∣ Γ ⊢ a ∶ NatN) (hl : Δ ∣ Γ ⊢ l ∶ ListN) (hp : Δ ∣ Γ ⊢ p ∶ Id ListN l m) :
    Δ ∣ Γ ⊢ congr p ∶ Id ListN (cons ⸨ a , l ⸩) (cons ⸨ a , m ⸩) := by
  refine TC.cast (DefEq.j (ℓ := 0) (C := Id ListN (cons ⸨ ⇡ ⇡ a , ⇡ ⇡ l ⸩) (cons ⸨ ⇡ ⇡ a , # 1 ⸩))
    ?_ ?_ hp) ?_
  tc

theorem congr_append (hk : Δ ∣ Γ ⊢ k ∶ ListN) (hl : Δ ∣ Γ ⊢ l ∶ ListN)
    (hp : Δ ∣ Γ ⊢ p ∶ Id ListN l m) :
    Δ ∣ Γ ⊢ congr p ∶ Id ListN (append k l) (append k m) := by
  refine TC.cast (DefEq.j (ℓ := 0) (C := Id ListN (append (⇡ ⇡ k) (⇡ ⇡ l)) (append (⇡ ⇡ k) # 1))
    ?_ ?_ hp) ?_
  tc [append_typed]

theorem trans_typed (hl : Δ ∣ Γ ⊢ l ∶ ListN) (hp : Δ ∣ Γ ⊢ p ∶ Id ListN l m)
    (hq : Δ ∣ Γ ⊢ q ∶ Id ListN m k) : Δ ∣ Γ ⊢ trans p q ∶ Id ListN l k := by
  refine TC.cast (DefEq.j (ℓ := 0) (C := Id ListN (⇡ ⇡ l) # 1) ?_ (TC.cast hp ?_) hq) ?_
  tc

@[expose]
public def extractUnfoldMethod : Fin 2 → Tm 5 (n + 2)
  | 0 => refl
  | 1 => refl

@[expose]
public def extractUnfold : Tm 5 n := Δ[2].recursor extractUnfoldMethod ⋆

recursor_lemmas extractUnfold : Δ[2] extractUnfoldMethod in 5
term_lemmas extractUnfold : extractUnfold in 5

theorem extract_ctor_over (ha : Δ ∣ Γ ⊢ a ∶ ⊤̶) : Δ ∣ Γ ⊢ extract (Tm.ctor 2 0 a) ≡ nil ∶ ListN := by
  refine .trans ?_ extract_over
  tc [extract_typed]

theorem unfold_ctor_over (ha : Δ ∣ Γ ⊢ a ∶ ⊤̶) (hk : Δ ∣ Γ ⊢ k ∶ Cont) :
    Δ ∣ Γ ⊢ unfold (Tm.ctor 2 0 a) k ≡ k Over ∶ ListN := by
  refine .trans ?_ (unfold_over hk)
  tc [unfold_typed]

theorem extractUnfold_typed :
    Δ ∣ Γ ⊢ extractUnfold ∶ Π̶ Rou (Id ListN (extract # 0) (unfold # 0 extract)) := by
  apply TC.recursor (Δ := Δ) (c := 2) (P := Id ListN (extract # 0) (unfold # 0 extract))
  tc [extract_typed, unfold_typed, extract_over, extract_ctor_over, extract_next, unfold_ctor_over,
    unfold_next]

@[expose]
public def Split (ls c : Tm 5 n) : Tm 5 n :=
  Σ̶ Rou (Σ̶ (Represents (rest ⇡ ls) # 0) (Unfolds (⇡ ⇡ c) (first (⇡ ⇡ ls)) # 1))

@[expose]
public def splitMotive : Tm 5 (n + 2) := Π̶ Rou (Π̶ (Represents # 1 # 0) (Split # 2 # 1))

@[expose]
public def splitNone (r : Tm 5 n) : Tm 5 n := ⸨ Over , ⸨ ƛ refl , r ⸩ ⸩

@[expose]
public def splitMethod : Fin 2 → Tm 5 (n + 2)
  | 0 => ƛ (ƛ (splitNone # 0))
  | 1 => ƛ (ƛ # 0)

@[expose]
public def split : Tm 5 n := Δ[4].recursor splitMethod ⋆

term_lemmas split : Split ls c in 5
term_lemmas splitNone : splitNone r in 5
recursor_lemmas splitRec : Δ[4] splitMethod in 5
term_lemmas splitTm : split in 5

theorem append_first_none (hm : Δ ∣ Γ ⊢ m ∶ ListN) :
    Δ ∣ Γ ⊢ append (first noLevels) m ≡ m ∶ ListN := by
  refine .trans ?_ (append_nil hm)
  tc [append_typed, first_none]

theorem represents_over : Δ ∣ Γ ⊢ ƛ refl ∶ Represents noLevels Over := by
  refine .conv (ℓ := 0) ?_ (represents_none ?_).symm
  tc [unfold_typed, unfold_over]

theorem represents_rest_none (hc : Δ ∣ Γ ⊢ c ∶ Rou) :
    Δ ∣ Γ ⊢ Represents noLevels c ≡ Represents (rest noLevels) c ∶ 𝓤 0 := by
  tc [represents_typed, rest_typed, rest_none]

theorem split_none_pair (hc : Δ ∣ Γ ⊢ c ∶ Rou)
    (ho : Δ ∣ Γ ⊢ o ∶ Represents (rest noLevels) Over)
    (hr : Δ ∣ Γ ⊢ r ∶ Π̶ Cont (Id ListN (unfold ⇡ c # 0) (# 0 Over))) :
    Δ ∣ Γ ⊢ ⸨ Over , ⸨ o , r ⸩ ⸩ ∶ Split noLevels c := by
  tc [represents_typed, rest_typed, first_typed, unfold_typed, append_typed, append_first_none]

theorem split_congr (hs : Δ ∣ Γ ⊢ ls ≡ ls' ∶ Levels) (hc : Δ ∣ Γ ⊢ c ∶ Rou) :
    Δ ∣ Γ ⊢ Split ls c ≡ Split ls' c ∶ 𝓤 0 := by
  tc [represents_typed, rest_typed, first_typed, unfold_typed, append_typed]

theorem ctor_none (ha : Δ ∣ Γ ⊢ a ∶ ⊤̶) : Δ ∣ Γ ⊢ Tm.ctor 4 0 a ≡ noLevels ∶ Levels := by
  tc

theorem represents_congr (hs : Δ ∣ Γ ⊢ ls ≡ ls' ∶ Levels) (hc : Δ ∣ Γ ⊢ c ≡ c' ∶ Rou) :
    Δ ∣ Γ ⊢ Represents ls c ≡ Represents ls' c' ∶ 𝓤 0 := by
  tc [represents_typed]

theorem splitNone_typed (ha : Δ ∣ Γ ⊢ a ∶ ⊤̶) (hc : Δ ∣ Γ ⊢ c ∶ Rou)
    (hr : Δ ∣ Γ ⊢ r ∶ Represents (Tm.ctor 4 0 a) c) :
    Δ ∣ Γ ⊢ splitNone r ∶ Split (Tm.ctor 4 0 a) c :=
  (split_none_pair hc (represents_over.conv (represents_rest_none over_typed))
    (hr.conv ((represents_congr (ctor_none ha) hc).trans (represents_none hc)))).conv
    (split_congr (ctor_none ha) hc).symm

theorem split_add (hl : Δ ∣ Γ ⊢ l ∶ ListN) (hs : Δ ∣ Γ ⊢ ls ∶ Levels) (hc : Δ ∣ Γ ⊢ c ∶ Rou) :
    Δ ∣ Γ ⊢ Represents (addLevel l ls) c ≡ Split (addLevel l ls) c ∶ 𝓤 0 := by
  refine (represents_add hl hs hc).trans ?_
  tc [represents_typed, rest_typed, first_typed, unfold_typed, append_typed, rest_add, first_add]

theorem split_typed : Δ ∣ Γ ⊢ split ∶ Π̶ Levels (Π̶ Rou (Π̶ (Represents # 1 # 0) (Split # 2 # 1))) := by
  apply TC.recursor (Δ := Δ) (c := 4) (P := splitMotive)
  tc [represents_congr, rest_typed, first_typed, unfold_typed, append_typed, split_congr,
    splitNone_typed, split_add]

@[expose]
public def RepresentsBr (t : Tm 5 n) : Tm 5 n :=
  Π̶ Levels (Π̶ Rou (Π̶ (Represents # 1 # 0)
    (Represents (levels (⇡ ⇡ ⇡ t) # 2) (br (⇡ ⇡ ⇡ t) # 1))))

@[expose]
public def leafRep (ls c r : Tm 5 n) : Tm 5 n :=
  ⸨ pr₁ (split ls c r) , ⸨ pr₁ (pr₂ (split ls c r)) , ƛ (congr (pr₂ (pr₂ (split ⇡ ls ⇡ c ⇡ r)) # 0)) ⸩ ⸩

@[expose]
public def nodeRep (l g r h ls c s : Tm 5 n) : Tm 5 n :=
  ⸨ br l (br r (pr₁ (split ls c s))) ,
    ⸨ g (levels r (rest ls)) (br r (pr₁ (split ls c s)))
        (h (rest ls) (pr₁ (split ls c s)) (pr₁ (pr₂ (split ls c s)))) ,
      ƛ (congr (pr₂ (pr₂ (split ⇡ ls ⇡ c ⇡ s)) (compose (br ⇡ l) (br ⇡ r) # 0))) ⸩ ⸩

@[expose]
public def representsBrMethod : Fin 2 → Tm 5 (n + 2)
  | 0 => ƛ (ƛ (ƛ (leafRep # 2 # 1 # 0)))
  | 1 => ƛ (ƛ (ƛ (nodeRep (pr₁ (pr₁ # 3)) (pr₂ (pr₁ # 3)) (pr₁ (pr₂ (pr₂ # 3)))
      (pr₂ (pr₂ (pr₂ # 3))) # 2 # 1 # 0)))

@[expose]
public def representsBr : Tm 5 n := Δ[3].recursor representsBrMethod ⋆

@[expose]
public def concatMotive : Tm 5 (n + 2) :=
  Π̶ Rou (Π̶ (Represents # 1 # 0) (Id ListN (extract # 1) (concat # 2)))

@[expose]
public def concatNil (c r : Tm 5 n) : Tm 5 n := trans (extractUnfold c) (r extract)

@[expose]
public def concatStep (h c r : Tm 5 n) : Tm 5 n :=
  trans (extractUnfold c) (trans (pr₂ (pr₂ r) extract) (congr (h (pr₁ r) (pr₁ (pr₂ r)))))

@[expose]
public def extractConcatMethod : Fin 2 → Tm 5 (n + 2)
  | 0 => ƛ (ƛ (concatNil # 1 # 0))
  | 1 => ƛ (ƛ (concatStep (pr₂ (pr₂ # 2)) # 1 # 0))

@[expose]
public def extractConcat : Tm 5 n := Δ[4].recursor extractConcatMethod ⋆

@[expose]
public def correctness : Tm 5 n :=
  ƛ (extractConcat (levels # 0 noLevels) (br # 0 Over) (representsBr # 0 noLevels Over (ƛ refl)))

term_lemmas representsBrTy : RepresentsBr t in 5
term_lemmas leafRep : leafRep ls c r in 5
term_lemmas nodeRep : nodeRep l g r h ls c s in 5
recursor_lemmas representsBr : Δ[3] representsBrMethod in 5
term_lemmas representsBr : representsBr in 5
term_lemmas concatNil : concatNil c r in 5
term_lemmas concatStep : concatStep h c r in 5
recursor_lemmas extractConcat : Δ[4] extractConcatMethod in 5
term_lemmas extractConcat : extractConcat in 5

theorem pair_represents (hl : Δ ∣ Γ ⊢ l ∶ ListN) (hs : Δ ∣ Γ ⊢ ls ∶ Levels) (hc : Δ ∣ Γ ⊢ c ∶ Rou)
    (hd : Δ ∣ Γ ⊢ d ∶ Rou) (hr : Δ ∣ Γ ⊢ r ∶ Represents ls d)
    (hp : Δ ∣ Γ ∷ Cont ⊢ p ∶ Id ListN (unfold ⇡ c # 0) (append ⇡ l (# 0 ⇡ d))) :
    Δ ∣ Γ ⊢ ⸨ d , ⸨ r , ƛ p ⸩ ⸩ ∶ Represents (addLevel l ls) c := by
  refine .conv ?_ (represents_add hl hs hc).symm
  tc [represents_typed, unfold_typed, append_typed]

theorem split_app (hs : Δ ∣ Γ ⊢ ls ∶ Levels) (hc : Δ ∣ Γ ⊢ c ∶ Rou)
    (hr : Δ ∣ Γ ⊢ r ∶ Represents ls c) : Δ ∣ Γ ⊢ split ls c r ∶ Split ls c := by
  tc [split_typed]

theorem unfold_br_leaf (ha : Δ ∣ Γ ⊢ a ∶ NatN) (hc : Δ ∣ Γ ⊢ c ∶ Rou) (hk : Δ ∣ Γ ⊢ k ∶ Cont) :
    Δ ∣ Γ ⊢ unfold (br (Leaf a) c) k ≡ cons ⸨ a , unfold c k ⸩ ∶ ListN := by
  refine .trans (t₂ := unfold (brNext a c # 0) k) ?_ ?_
  case refine_1 => tc [unfold_typed, br_leaf]
  refine (unfold_next ?_ hk).trans ?_
  tc [unfold_typed]

theorem unfold_br_node (hl : Δ ∣ Γ ⊢ l ∶ Tree) (ha : Δ ∣ Γ ⊢ a ∶ NatN) (hr : Δ ∣ Γ ⊢ r ∶ Tree)
    (hc : Δ ∣ Γ ⊢ c ∶ Rou) (hk : Δ ∣ Γ ⊢ k ∶ Cont) :
    Δ ∣ Γ ⊢ unfold (br (Node l a r) c) k
      ≡ cons ⸨ a , unfold c (compose (br l) (br r) k) ⸩ ∶ ListN := by
  refine .trans (t₂ := unfold (brNext a c (compose (br ⇡ l) (br ⇡ r) # 0)) k) ?_ ?_
  case refine_1 => tc [unfold_typed, br_typed, br_node]
  refine (unfold_next ?_ hk).trans ?_
  tc [unfold_typed, br_typed]

theorem congr_unfold (ha : Δ ∣ Γ ⊢ a ∶ NatN) (hu : Δ ∣ Γ ⊢ u ≡ cons ⸨ a , x ⸩ ∶ ListN)
    (hx : Δ ∣ Γ ⊢ x ∶ ListN) (hl : Δ ∣ Γ ⊢ l ∶ ListN) (hm : Δ ∣ Γ ⊢ m ∶ ListN)
    (hp : Δ ∣ Γ ⊢ p ∶ Id ListN x (append l m)) :
    Δ ∣ Γ ⊢ congr p ∶ Id ListN u (append (cons ⸨ a , l ⸩) m) := by
  refine (congr_cons ha hx hp).conv (ℓ := 0) (.id ?_ hu.symm (append_cons ha hl hm).symm)
  tc

theorem leafRep_typed (ha : Δ ∣ Γ ⊢ a ∶ NatN) (hs : Δ ∣ Γ ⊢ ls ∶ Levels) (hc : Δ ∣ Γ ⊢ c ∶ Rou)
    (hr : Δ ∣ Γ ⊢ r ∶ Represents ls c) :
    Δ ∣ Γ ⊢ leafRep ls c r ∶ Represents (levels (Tm.ctor 3 0 a) ls) (br (Tm.ctor 3 0 a) c) := by
  refine .conv (pair_represents (l := cons ⸨ a , first ls ⸩) (ls := rest ls) (c := br (Leaf a) c) ?_ ?_ ?_ ?_ ?_
    (congr_unfold (a := ⇡ a) (x := unfold ⇡ c # 0) ?_ ?_ ?_ ?_ ?_ ?_))
    (represents_congr (levels_leaf ha hs).symm ?_)
  tc [split_app, first_typed, rest_typed, br_typed, unfold_typed, unfold_br_leaf, represents_typed]

theorem levels_app (ht : Δ ∣ Γ ⊢ t ≡ t' ∶ Tree) (hs : Δ ∣ Γ ⊢ ls ≡ ls' ∶ Levels) :
    Δ ∣ Γ ⊢ levels t ls ≡ levels t' ls' ∶ Levels := by
  tc [levels_typed]

theorem br_congr (ht : Δ ∣ Γ ⊢ t ≡ t' ∶ Tree) (hc : Δ ∣ Γ ⊢ c ≡ c' ∶ Rou) :
    Δ ∣ Γ ⊢ br t c ≡ br t' c' ∶ Rou :=
  rouEndo_app (br_app ht) hc

theorem representsBr_app (hg : Δ ∣ Γ ⊢ g ∶ RepresentsBr t)
    (hs : Δ ∣ Γ ⊢ ls ∶ Levels) (hc : Δ ∣ Γ ⊢ c ∶ Rou) (hr : Δ ∣ Γ ⊢ r ∶ Represents ls c) :
    Δ ∣ Γ ⊢ g ls c r ∶ Represents (levels t ls) (br t c) := by
  tc [represents_typed, levels_typed, br_typed]

theorem append_app (hl : Δ ∣ Γ ⊢ l ∶ ListN) (hm : Δ ∣ Γ ⊢ m ≡ m' ∶ ListN) :
    Δ ∣ Γ ⊢ append l m ≡ append l m' ∶ ListN := by
  tc [append_typed]

theorem compose_app (hg : Δ ∣ Γ ⊢ g ∶ RouEndo) (hh : Δ ∣ Γ ⊢ h ∶ RouEndo) (hk : Δ ∣ Γ ⊢ k ∶ Cont)
    (hc : Δ ∣ Γ ⊢ c ∶ Rou) : Δ ∣ Γ ⊢ compose g h k c ≡ k (g (h c)) ∶ ListN := by
  apply TC.head_step (f' := ƛ (⇡ k (⇡ g (⇡ h # 0))))
  tc

theorem append_compose (hf : Δ ∣ Γ ⊢ f ∶ ListN) (hl : Δ ∣ Γ ⊢ l ∶ Tree) (hr : Δ ∣ Γ ⊢ r ∶ Tree)
    (hk : Δ ∣ Γ ⊢ k ∶ Cont) (hc : Δ ∣ Γ ⊢ c ∶ Rou) :
    Δ ∣ Γ ⊢ append f (compose (br l) (br r) k c) ≡ append f (k (br l (br r c))) ∶ ListN :=
  append_app hf (compose_app (br_app hl) (br_app hr) hk hc)

theorem nodeRep_typed (hl : Δ ∣ Γ ⊢ l ∶ Tree) (hg : Δ ∣ Γ ⊢ g ∶ RepresentsBr l)
    (ha : Δ ∣ Γ ⊢ a ∶ NatN) (hr : Δ ∣ Γ ⊢ r ∶ Tree) (hh : Δ ∣ Γ ⊢ h ∶ RepresentsBr r)
    (hs : Δ ∣ Γ ⊢ ls ∶ Levels) (hc : Δ ∣ Γ ⊢ c ∶ Rou) (hp : Δ ∣ Γ ⊢ s ∶ Represents ls c) :
    Δ ∣ Γ ⊢ nodeRep l g r h ls c s
      ∶ Represents (levels (Tm.ctor 3 1 ⸨ l , ⸨ a , r ⸩ ⸩) ls) (br (Tm.ctor 3 1 ⸨ l , ⸨ a , r ⸩ ⸩) c) := by
  refine .conv (pair_represents (l := cons ⸨ a , first ls ⸩) (ls := levels l (levels r (rest ls)))
    (c := br (Node l a r) c)
    ?_ ?_ ?_ ?_ (representsBr_app hg ?_ ?_ (representsBr_app hh ?_ ?_ ?_))
    (congr_unfold (a := ⇡ a) (x := unfold ⇡ c (compose (br ⇡ l) (br ⇡ r) # 0)) ?_ ?_ ?_ ?_ ?_ ?_))
    (represents_congr (levels_node hl ha hr hs).symm ?_)
  tc [split_app, first_typed, rest_typed, levels_app, br_congr, br_app, unfold_typed, unfold_br_node,
    append_compose, append_app, represents_congr]

theorem representsBr_typed : Δ ∣ Γ ⊢ representsBr ∶ Π̶ Tree (RepresentsBr # 0) := by
  apply TC.recursor (Δ := Δ) (c := 3) (P := RepresentsBr # 0)
  tc [represents_congr, levels_app, br_congr, leafRep_typed, nodeRep_typed]

theorem unfolds_app (hp : Δ ∣ Γ ⊢ p ∶ Unfolds c l d) (hk : Δ ∣ Γ ⊢ k ∶ Cont) :
    Δ ∣ Γ ⊢ p k ∶ Id ListN (unfold c k) (append l (k d)) := by
  tc [unfold_typed, append_typed]

theorem extractUnfold_app (hc : Δ ∣ Γ ⊢ c ∶ Rou) :
    Δ ∣ Γ ⊢ extractUnfold c ∶ Id ListN (extract c) (unfold c extract) := by
  tc [extractUnfold_typed, extract_typed, unfold_typed]

theorem concatStep_pair (hl : Δ ∣ Γ ⊢ l ∶ ListN)
    (hh : Δ ∣ Γ ⊢ h ∶ Π̶ Rou (Π̶ (Represents (⇡ ls) # 0) (Id ListN (extract # 1) (concat (⇡ ⇡ ls)))))
    (hc : Δ ∣ Γ ⊢ c ∶ Rou)
    (hr : Δ ∣ Γ ⊢ r ∶ Σ̶ Rou (Σ̶ (Represents ⇡ ls # 0) (Unfolds (⇡ ⇡ c) (⇡ ⇡ l) # 1))) :
    Δ ∣ Γ ⊢ concatStep h c r ∶ Id ListN (extract c) (append l (concat ls)) := by
  refine trans_typed ?_ (extractUnfold_app hc) (trans_typed ?_ (unfolds_app (d := pr₁ r) ?_ ?_)
    (congr_append hl ?_ ?_))
  tc [represents_typed, extract_typed, unfold_typed, append_typed, concat_typed]

theorem concatStep_typed (hl : Δ ∣ Γ ⊢ l ∶ ListN) (hs : Δ ∣ Γ ⊢ ls ∶ Levels)
    (hh : Δ ∣ Γ ⊢ h ∶ Π̶ Rou (Π̶ (Represents (⇡ ls) # 0) (Id ListN (extract # 1) (concat (⇡ ⇡ ls)))))
    (hc : Δ ∣ Γ ⊢ c ∶ Rou) (hr : Δ ∣ Γ ⊢ r ∶ Represents (addLevel l ls) c) :
    Δ ∣ Γ ⊢ concatStep h c r ∶ Id ListN (extract c) (concat (addLevel l ls)) := by
  refine (concatStep_pair hl hh hc (hr.conv (represents_add hl hs hc))).conv (ℓ := 0)
    (.id ?_ ?_ (concat_add hl hs).symm)
  tc [extract_typed]

theorem concatNil_pair (hc : Δ ∣ Γ ⊢ c ∶ Rou)
    (hr : Δ ∣ Γ ⊢ r ∶ Π̶ Cont (Id ListN (unfold ⇡ c # 0) (# 0 Over))) :
    Δ ∣ Γ ⊢ concatNil c r ∶ Id ListN (extract c) (extract Over) := by
  refine trans_typed ?_ (extractUnfold_app hc) ?_
  tc [extract_typed, unfold_typed]

theorem concatNil_typed (ha : Δ ∣ Γ ⊢ a ∶ ⊤̶) (hc : Δ ∣ Γ ⊢ c ∶ Rou)
    (hr : Δ ∣ Γ ⊢ r ∶ Represents (Tm.ctor 4 0 a) c) :
    Δ ∣ Γ ⊢ concatNil c r ∶ Id ListN (extract c) (concat (Tm.ctor 4 0 a)) := by
  refine (concatNil_pair hc (hr.conv ((represents_congr (ctor_none ha) hc).trans
    (represents_none hc)))).conv (ℓ := 0) (.id ?_ ?_ (extract_over.trans (concat_nil.symm.trans ?_)))
  tc [extract_typed, concat_typed]

theorem extractConcat_typed :
    Δ ∣ Γ ⊢ extractConcat
      ∶ Π̶ Levels (Π̶ Rou (Π̶ (Represents # 1 # 0) (Id ListN (extract # 1) (concat # 2)))) := by
  apply TC.recursor (Δ := Δ) (c := 4) (P := concatMotive)
  tc [represents_congr, extract_typed, concat_typed, concatStep_typed, concatNil_typed]

theorem extractConcat_app (hs : Δ ∣ Γ ⊢ ls ∶ Levels) (hc : Δ ∣ Γ ⊢ c ∶ Rou)
    (hr : Δ ∣ Γ ⊢ r ∶ Represents ls c) :
    Δ ∣ Γ ⊢ extractConcat ls c r ∶ Id ListN (extract c) (concat ls) := by
  tc [extractConcat_typed, extract_typed, concat_typed]

theorem representsBr_inst (ht : Δ ∣ Γ ⊢ t ∶ Tree) : Δ ∣ Γ ⊢ representsBr t ∶ RepresentsBr t := by
  refine TC.cast (.app representsBr_typed ht) ?_
  tc

theorem correctness_app (ht : Δ ∣ Γ ⊢ t ∶ Tree) :
    Δ ∣ Γ ⊢ extractConcat (levels t noLevels) (br t Over) (representsBr t noLevels Over (ƛ refl))
      ∶ Id ListN (breadthfirst t) (concat (levels t noLevels)) := by
  refine (extractConcat_app ?_ ?_ (representsBr_app (representsBr_inst ht) ?_ over_typed
    represents_over)).conv (ℓ := 0) (.id ?_ (breadthfirst_app ht).symm ?_)
  tc [levels_app, br_congr, concat_typed]

public theorem breadthfirst_correct :
    Δ ∣ Γ ⊢ correctness ∶ Π̶ Tree (Id ListN (breadthfirst # 0) (concat (levels # 0 noLevels))) := by
  tc [correctness_app, extract_typed, concat_typed, levels_app, br_congr]

end Hofmann
