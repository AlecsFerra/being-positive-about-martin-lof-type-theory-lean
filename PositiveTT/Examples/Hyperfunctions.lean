module

public import PositiveTT.Typing.Typing
import PositiveTT.Tactic.TypeChecker
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

-- A port of the module Hyper.Base accompanying
-- D. O. Kidney and N. Wu, Hyperfunctions: Communicating Continuations, POPL 2026.
-- https://doisinkidney.com/code/hyperfunctions/Hyper.Base.html

namespace Hyperfunctions

@[expose]
public def Idx : Tm s n := Σ̶ (𝓤 0) (𝓤 0)

@[expose]
public def hypBody : Fin 1 → Tm 0 2
  | 0 => Π̶ (Π̶ (# 1 # 0) (pr₁ # 1)) (pr₂ # 1)

@[expose]
public def listBody : Fin 2 → Tm 1 2
  | 0 => ⊤̶
  | 1 => Σ̶ (# 0) (# 2 # 1)

@[expose]
public def Δ : Sig 2 := ∅ ∷ ⟨1, Idx, 1, hypBody⟩ ∷ ⟨1, 𝓤 0, 2, listBody⟩

term_lemmas idx : Idx in s

public theorem Δ_wf : ⊢ Δ := by tc

@[expose]
public def Hyp (A B : Tm 2 n) : Tm 2 n := μ 0 ⸨ A , B ⸩[ 𝓤 0 ]

@[expose]
public def Next (A B f : Tm 2 n) : Tm 2 n := Tm.ctor 0 0 ⸨ A , B ⸩[ 𝓤 0 ] f

term_lemmas hyp : Hyp A B in 2
term_lemmas next : Next A B f in 2

@[expose]
public def Unfolded (A B : Tm 2 n) : Tm 2 n := Π̶ (Π̶ (Hyp A B) (⇡ A)) (⇡ B)

term_lemmas unfolded : Unfolded A B in 2

@[expose]
public def unfoldMotive : Tm 2 (n + 2) := Π̶ (Π̶ (μ 0 # 1) (pr₁ # 2)) (pr₂ # 2)

@[expose]
public def unfoldMethod : Fin 1 → Tm 2 (n + 2)
  | 0 => ƛ (Π̶ (μ 0 # 1) (pr₁ # 2)) (# 1 (ƛ (Δ[0].total unfoldMotive # 2) (# 1 (pr₁ # 0))))

@[expose]
public def unfold (A B : Tm 2 n) : Tm 2 n :=
  Δ[0].recursor unfoldMotive unfoldMethod ⸨ A , B ⸩[ 𝓤 0 ]

recursor_lemmas unfold : Δ[0] unfoldMotive unfoldMethod in 2
term_lemmas unfold : unfold A B in 2

@[tc_lemma]
public theorem unfold_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) :
    Δ ∣ Γ ⊢ unfold A B ∶ Π̶ (Hyp A B) (Unfolded ⇡ A ⇡ B) := by
  tc

@[tc_lemma]
public theorem unfold_next (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0)
    (hf : Δ ∣ Γ ⊢ f ∶ Unfolded A B) : Δ ∣ Γ ⊢ unfold A B (Next A B f) ≡ f ∶ Unfolded A B := by
  tc

-- 𝕂 : A → B ↬ A, with ι (𝕂 x) k = x
@[expose]
public def const (A B x : Tm 2 n) : Tm 2 n := Next B A (ƛ (Π̶ (Hyp B A) ⇡ B) (⇡ x))

term_lemmas const : const A B x in 2

@[tc_lemma]
public theorem const_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hx : Δ ∣ Γ ⊢ x ∶ A) :
    Δ ∣ Γ ⊢ const A B x ∶ Hyp B A := by
  tc

@[tc_lemma]
public theorem unfold_const (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hx : Δ ∣ Γ ⊢ x ∶ A)
    (hk : Δ ∣ Γ ⊢ k ∶ Π̶ (Hyp B A) ⇡ B) : Δ ∣ Γ ⊢ unfold B A (const A B x) k ≡ x ∶ A := by
  tc

-- _◃_ : (A → B) → A ↬ B → A ↬ B, with ι (f ◃ h) k = f (k h)
@[expose]
public def push (A B f h : Tm 2 n) : Tm 2 n := Next A B (ƛ (Π̶ (Hyp A B) ⇡ A) (⇡ f (# 0 ⇡ h)))

term_lemmas push : push A B f h in 2

@[tc_lemma]
public theorem push_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0)
    (hf : Δ ∣ Γ ⊢ f ∶ Π̶ A ⇡ B) (hh : Δ ∣ Γ ⊢ h ∶ Hyp A B) : Δ ∣ Γ ⊢ push A B f h ∶ Hyp A B := by
  tc

@[tc_lemma]
public theorem unfold_push (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0)
    (hf : Δ ∣ Γ ⊢ f ∶ Π̶ A ⇡ B) (hh : Δ ∣ Γ ⊢ h ∶ Hyp A B) (hk : Δ ∣ Γ ⊢ k ∶ Π̶ (Hyp A B) ⇡ A) :
    Δ ∣ Γ ⊢ unfold A B (push A B f h) k ≡ f (k h) ∶ B := by
  tc

-- Prod A B = (A → B) ↬ B, Cons A B = B ↬ (A → B)
@[expose]
public def Prod (A B : Tm 2 n) : Tm 2 n := Hyp (Π̶ A ⇡ B) B

@[expose]
public def Cons (A B : Tm 2 n) : Tm 2 n := Hyp B (Π̶ A ⇡ B)

term_lemmas prodTy : Prod A B in 2
term_lemmas consTy : Cons A B in 2

-- cons : A → Prod A B → Prod A B, with ι (cons x h) k = k h x
@[expose]
public def cons (A B x h : Tm 2 n) : Tm 2 n :=
  Next (Π̶ A ⇡ B) B (ƛ (Π̶ (Prod A B) ⇡ (Π̶ A ⇡ B)) (# 0 ⇡ h ⇡ x))

term_lemmas cons : cons A B x h in 2

@[tc_lemma]
public theorem cons_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hx : Δ ∣ Γ ⊢ x ∶ A)
    (hh : Δ ∣ Γ ⊢ h ∶ Prod A B) : Δ ∣ Γ ⊢ cons A B x h ∶ Prod A B := by
  tc

@[tc_lemma]
public theorem unfold_cons (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hx : Δ ∣ Γ ⊢ x ∶ A)
    (hh : Δ ∣ Γ ⊢ h ∶ Prod A B) (hk : Δ ∣ Γ ⊢ k ∶ Π̶ (Prod A B) (Π̶ ⇡ A ⇡ ⇡ B)) :
    Δ ∣ Γ ⊢ unfold (Π̶ A ⇡ B) B (cons A B x h) k ≡ k h x ∶ B := by
  tc

-- prod : (A → B → B) → Cons A B → Cons A B, with ι (prod f h) k x = f x (k h)
@[expose]
public def prod (A B f h : Tm 2 n) : Tm 2 n :=
  Next B (Π̶ A ⇡ B) (ƛ (Π̶ (Cons A B) ⇡ B) (ƛ ⇡ A (⇡ ⇡ f # 0 (# 1 ⇡ ⇡ h))))

term_lemmas prod : prod A B f h in 2

@[tc_lemma]
public theorem prod_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0)
    (hf : Δ ∣ Γ ⊢ f ∶ Π̶ A (Π̶ ⇡ B ⇡ ⇡ B)) (hh : Δ ∣ Γ ⊢ h ∶ Cons A B) :
    Δ ∣ Γ ⊢ prod A B f h ∶ Cons A B := by
  tc

@[tc_lemma]
public theorem unfold_prod (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0)
    (hf : Δ ∣ Γ ⊢ f ∶ Π̶ A (Π̶ ⇡ B ⇡ ⇡ B)) (hh : Δ ∣ Γ ⊢ h ∶ Cons A B)
    (hk : Δ ∣ Γ ⊢ k ∶ Π̶ (Cons A B) ⇡ B) (hx : Δ ∣ Γ ⊢ x ∶ A) :
    Δ ∣ Γ ⊢ unfold B (Π̶ A ⇡ B) (prod A B f h) k x ≡ f x (k h) ∶ B := by
  tc

-- cata : (((C → A) → B) → C) → A ↬ B → C, with cata ϕ h = ϕ (λ k. ι h (k ∘ cata ϕ)).
-- The algebra is taken after the hyperfunction, since the method must work at every index.
@[expose]
public def Alg (C A B : Tm 2 n) : Tm 2 n := Π̶ (Π̶ (Π̶ C ⇡ A) ⇡ B) ⇡ C

term_lemmas alg : Alg C A B in 2

@[expose]
public def cataMotive (C : Tm 2 n) : Tm 2 (n + 2) := Π̶ (Alg ⇡ ⇡ C (pr₁ # 1) (pr₂ # 1)) ⇡ ⇡ ⇡ C

motive_lemmas cataMotive : cataMotive C in 2

@[expose]
public def cataMethod (C : Tm 2 n) : Fin 1 → Tm 2 (n + 2)
  | 0 => ƛ (Alg ⇡ ⇡ C (pr₁ # 1) (pr₂ # 1)) (# 0 (ƛ (Π̶ ⇡ ⇡ ⇡ C (pr₁ # 3))
      (# 2 (ƛ (Δ[0].total (cataMotive ⇡ ⇡ ⇡ ⇡ C) # 3) (# 1 (pr₂ # 0 # 2))))))

@[expose]
public def cata (A B C : Tm 2 n) : Tm 2 n :=
  Δ[0].recursor (cataMotive C) (cataMethod C) ⸨ A , B ⸩[ 𝓤 0 ]

recursor_lemmas cata : Δ[0] _ cataMethod C with cataMotive C in 2
term_lemmas cata : cata A B C in 2

@[tc_lemma]
public theorem cata_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0) :
    Δ ∣ Γ ⊢ cata A B C ∶ Π̶ (Hyp A B) (Π̶ (Alg ⇡ C ⇡ A ⇡ B) ⇡ ⇡ C) := by
  tc

@[tc_lemma]
public theorem cata_next (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0)
    (hf : Δ ∣ Γ ⊢ f ∶ Unfolded A B) (hϕ : Δ ∣ Γ ⊢ ϕ ∶ Alg C A B) :
    Δ ∣ Γ ⊢ cata A B C (Next A B f) ϕ
      ≡ ϕ (ƛ (Π̶ C ⇡ A) (⇡ f (ƛ (Hyp ⇡ A ⇡ B) (# 1 (cata ⇡ ⇡ A ⇡ ⇡ B ⇡ ⇡ C # 0 ⇡ ⇡ ϕ))))) ∶ C := by
  tc

-- run : A ↬ A → A, with run h = ι h (hyp run), i.e. run = cata (λ g. g id)
@[expose]
public def run (A h : Tm 2 n) : Tm 2 n := cata A A A h (ƛ (Π̶ (Π̶ A ⇡ A) ⇡ A) (# 0 (ƛ ⇡ A (# 0))))

term_lemmas run : run A h in 2

@[tc_lemma]
public theorem run_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hh : Δ ∣ Γ ⊢ h ∶ Hyp A A) : Δ ∣ Γ ⊢ run A h ∶ A := by
  tc

@[tc_lemma]
public theorem run_next (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hf : Δ ∣ Γ ⊢ f ∶ Unfolded A A) :
    Δ ∣ Γ ⊢ run A (Next A A f) ≡ f (ƛ (Hyp A A) (run ⇡ A # 0)) ∶ A := by
  tc

-- Lists, the second declaration of Δ
@[expose]
public def List (A : Tm 2 n) : Tm 2 n := μ 1 A

@[expose]
public def nil (A : Tm 2 n) : Tm 2 n := Tm.ctor 1 0 A ⋆

@[expose]
public def lcons (A x xs : Tm 2 n) : Tm 2 n := Tm.ctor 1 1 A ⸨ x , xs ⸩[ List ⇡ A ]

term_lemmas list : List A in 2
term_lemmas nil : nil A in 2
term_lemmas lcons : lcons A x xs in 2

-- fold : (A → B → C) → C → List A → B ↬ C, with fold f b [] = 𝕂 b and fold f b (x ∷ xs) = f x ◃ fold f b xs.
-- The step and the base are taken after the list, since the methods must work at every index.
@[expose]
public def foldMotive (B C : Tm 2 n) : Tm 2 (n + 2) :=
  Π̶ (Π̶ (# 1) (Π̶ ⇡ ⇡ ⇡ B ⇡ ⇡ ⇡ ⇡ C)) (Π̶ ⇡ ⇡ ⇡ C (Hyp ⇡ ⇡ ⇡ ⇡ B ⇡ ⇡ ⇡ ⇡ C))

@[expose]
public def foldMethod (B C : Tm 2 n) : Fin 2 → Tm 2 (n + 2)
  | 0 => ƛ (Π̶ (# 1) (Π̶ ⇡ ⇡ ⇡ B ⇡ ⇡ ⇡ ⇡ C)) (ƛ ⇡ ⇡ ⇡ C (const ⇡ ⇡ ⇡ ⇡ C ⇡ ⇡ ⇡ ⇡ B (# 0)))
  | 1 => ƛ (Π̶ (# 1) (Π̶ ⇡ ⇡ ⇡ B ⇡ ⇡ ⇡ ⇡ C)) (ƛ ⇡ ⇡ ⇡ C
      (push ⇡ ⇡ ⇡ ⇡ B ⇡ ⇡ ⇡ ⇡ C (# 1 (pr₁ # 2)) (pr₂ (pr₂ # 2) # 1 # 0)))

@[expose]
public def fold (A B C f b xs : Tm 2 n) : Tm 2 n :=
  Δ[1].recursor (foldMotive B C) (foldMethod B C) A xs f b

motive_lemmas foldMotive : foldMotive B C in 2
recursor_lemmas fold : Δ[1] _ foldMethod B C with foldMotive B C in 2
term_lemmas fold : fold A B C f b xs in 2

@[tc_lemma]
public theorem fold_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0)
    (hf : Δ ∣ Γ ⊢ f ∶ Π̶ A (Π̶ ⇡ B ⇡ ⇡ C)) (hb : Δ ∣ Γ ⊢ b ∶ C) (hxs : Δ ∣ Γ ⊢ xs ∶ List A) :
    Δ ∣ Γ ⊢ fold A B C f b xs ∶ Hyp B C := by
  tc

@[tc_lemma]
public theorem fold_nil (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0)
    (hf : Δ ∣ Γ ⊢ f ∶ Π̶ A (Π̶ ⇡ B ⇡ ⇡ C)) (hb : Δ ∣ Γ ⊢ b ∶ C) :
    Δ ∣ Γ ⊢ fold A B C f b (nil A) ≡ const C B b ∶ Hyp B C := by
  tc

@[tc_lemma]
public theorem fold_cons (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0)
    (hf : Δ ∣ Γ ⊢ f ∶ Π̶ A (Π̶ ⇡ B ⇡ ⇡ C)) (hb : Δ ∣ Γ ⊢ b ∶ C) (hx : Δ ∣ Γ ⊢ x ∶ A)
    (hxs : Δ ∣ Γ ⊢ xs ∶ List A) :
    Δ ∣ Γ ⊢ fold A B C f b (lcons A x xs) ≡ push B C (f x) (fold A B C f b xs) ∶ Hyp B C := by
  tc

-- dimap : (B → B′) → (A′ → A) → A ↬ B → A′ ↬ B′,
-- with ι (dimap f g h) k = f (ι h (λ x. g (k (dimap f g x)))).
-- The maps are taken after the hyperfunction, since the method must work at every index.
@[expose]
public def dimapMotive (A' B' : Tm 2 n) : Tm 2 (n + 2) :=
  Π̶ (Π̶ (pr₂ # 1) ⇡ ⇡ ⇡ B') (Π̶ (Π̶ ⇡ ⇡ ⇡ A' (pr₁ # 3)) (Hyp ⇡ ⇡ ⇡ ⇡ A' ⇡ ⇡ ⇡ ⇡ B'))

motive_lemmas dimapMotive : dimapMotive A' B' in 2

@[expose]
public def dimapMethod (A' B' : Tm 2 n) : Fin 1 → Tm 2 (n + 2)
  | 0 => ƛ (Π̶ (pr₂ # 1) ⇡ ⇡ ⇡ B') (ƛ (Π̶ ⇡ ⇡ ⇡ A' (pr₁ # 3))
      (Next ⇡ ⇡ ⇡ ⇡ A' ⇡ ⇡ ⇡ ⇡ B' (ƛ (Π̶ (Hyp ⇡ ⇡ ⇡ ⇡ A' ⇡ ⇡ ⇡ ⇡ B') ⇡ ⇡ ⇡ ⇡ ⇡ A')
        (# 2 (# 3 (ƛ (Δ[0].total (dimapMotive ⇡ ⇡ ⇡ ⇡ ⇡ A' ⇡ ⇡ ⇡ ⇡ ⇡ B') # 4)
          (# 2 (# 1 (pr₂ # 0 # 3 # 2)))))))))

@[expose]
public def dimap (A B A' B' f g h : Tm 2 n) : Tm 2 n :=
  Δ[0].recursor (dimapMotive A' B') (dimapMethod A' B') ⸨ A , B ⸩[ 𝓤 0 ] h f g

recursor_lemmas dimap : Δ[0] _ dimapMethod A' B' with dimapMotive A' B' in 2
term_lemmas dimap : dimap A B A' B' f g h in 2

@[tc_lemma]
public theorem dimap_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hA' : Δ ∣ Γ ⊢ A' ∶ 𝓤 0)
    (hB' : Δ ∣ Γ ⊢ B' ∶ 𝓤 0) (hf : Δ ∣ Γ ⊢ f ∶ Π̶ B ⇡ B') (hg : Δ ∣ Γ ⊢ g ∶ Π̶ A' ⇡ A)
    (hh : Δ ∣ Γ ⊢ h ∶ Hyp A B) : Δ ∣ Γ ⊢ dimap A B A' B' f g h ∶ Hyp A' B' := by
  tc

@[tc_lemma]
public theorem dimap_next (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hA' : Δ ∣ Γ ⊢ A' ∶ 𝓤 0)
    (hB' : Δ ∣ Γ ⊢ B' ∶ 𝓤 0) (hf : Δ ∣ Γ ⊢ f ∶ Π̶ B ⇡ B') (hg : Δ ∣ Γ ⊢ g ∶ Π̶ A' ⇡ A)
    (hu : Δ ∣ Γ ⊢ u ∶ Unfolded A B) :
    Δ ∣ Γ ⊢ dimap A B A' B' f g (Next A B u)
      ≡ Next A' B' (ƛ (Π̶ (Hyp A' B') ⇡ A') (⇡ f (⇡ u (ƛ (Hyp ⇡ A ⇡ B)
          (⇡ ⇡ g (# 1 (dimap ⇡ ⇡ A ⇡ ⇡ B ⇡ ⇡ A' ⇡ ⇡ B' ⇡ ⇡ f ⇡ ⇡ g # 0)))))))
      ∶ Hyp A' B' := by
  tc

-- lmap : (B → C) → A ↬ B → A ↬ C and rmap : (A → B) → B ↬ C → A ↬ C as instances of dimap
@[expose]
public def lmap (A B B' f h : Tm 2 n) : Tm 2 n := dimap A B A B' f (ƛ A (# 0)) h

@[expose]
public def rmap (A B A' g h : Tm 2 n) : Tm 2 n := dimap A B A' B (ƛ B (# 0)) g h

term_lemmas lmap : lmap A B B' f h in 2
term_lemmas rmap : rmap A B A' g h in 2

@[tc_lemma]
public theorem lmap_next (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hB' : Δ ∣ Γ ⊢ B' ∶ 𝓤 0)
    (hf : Δ ∣ Γ ⊢ f ∶ Π̶ B ⇡ B') (hu : Δ ∣ Γ ⊢ u ∶ Unfolded A B) :
    Δ ∣ Γ ⊢ lmap A B B' f (Next A B u)
      ≡ Next A B' (ƛ (Π̶ (Hyp A B') ⇡ A) (⇡ f (⇡ u (ƛ (Hyp ⇡ A ⇡ B)
          (# 1 (lmap ⇡ ⇡ A ⇡ ⇡ B ⇡ ⇡ B' ⇡ ⇡ f # 0)))))) ∶ Hyp A B' := by
  tc

@[tc_lemma]
public theorem rmap_next (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hA' : Δ ∣ Γ ⊢ A' ∶ 𝓤 0)
    (hg : Δ ∣ Γ ⊢ g ∶ Π̶ A' ⇡ A) (hu : Δ ∣ Γ ⊢ u ∶ Unfolded A B) :
    Δ ∣ Γ ⊢ rmap A B A' g (Next A B u)
      ≡ Next A' B (ƛ (Π̶ (Hyp A' B) ⇡ A') (⇡ u (ƛ (Hyp ⇡ A ⇡ B)
          (⇡ ⇡ g (# 1 (rmap ⇡ ⇡ A ⇡ ⇡ B ⇡ ⇡ A' ⇡ ⇡ g # 0)))))) ∶ Hyp A' B := by
  tc

-- _#_ : B ↬ C → A ↬ B → A ↬ C, with ι (f # g) k = ι f (λ h. ι g (λ x. k (h # x))).
-- Recursion on f; the second hyperfunction is taken after it.
@[expose]
public def compMotive (A : Tm 2 n) : Tm 2 (n + 2) := Π̶ (Hyp ⇡ ⇡ A (pr₁ # 1)) (Hyp ⇡ ⇡ ⇡ A (pr₂ # 2))

motive_lemmas compMotive : compMotive A in 2

@[expose]
public def compMethod (A : Tm 2 n) : Fin 1 → Tm 2 (n + 2)
  | 0 => ƛ (Hyp ⇡ ⇡ A (pr₁ # 1)) (Next ⇡ ⇡ ⇡ A (pr₂ # 2)
      (ƛ (Π̶ (Hyp ⇡ ⇡ ⇡ A (pr₂ # 2)) ⇡ ⇡ ⇡ ⇡ A)
        (# 2 (ƛ (Δ[0].total (compMotive ⇡ ⇡ ⇡ ⇡ A) # 3)
          (unfold ⇡ ⇡ ⇡ ⇡ ⇡ A (pr₁ # 4) # 2 (ƛ (Hyp ⇡ ⇡ ⇡ ⇡ ⇡ A (pr₁ # 4)) (# 2 (pr₂ # 1 # 0))))))))

recursor_lemmas comp : Δ[0] _ compMethod A with compMotive A in 2

@[expose]
public def comp (A B C f g : Tm 2 n) : Tm 2 n :=
  Δ[0].recursor (compMotive A) (compMethod A) ⸨ B , C ⸩[ 𝓤 0 ] f g

term_lemmas comp : comp A B C f g in 2

@[tc_lemma]
public theorem comp_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0)
    (hf : Δ ∣ Γ ⊢ f ∶ Hyp B C) (hg : Δ ∣ Γ ⊢ g ∶ Hyp A B) : Δ ∣ Γ ⊢ comp A B C f g ∶ Hyp A C := by
  tc

@[tc_lemma]
public theorem comp_next (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0)
    (hu : Δ ∣ Γ ⊢ u ∶ Unfolded B C) (hg : Δ ∣ Γ ⊢ g ∶ Hyp A B) :
    Δ ∣ Γ ⊢ comp A B C (Next B C u) g
      ≡ Next A C (ƛ (Π̶ (Hyp A C) ⇡ A) (⇡ u (ƛ (Hyp ⇡ B ⇡ C) (unfold ⇡ ⇡ A ⇡ ⇡ B ⇡ ⇡ g
          (ƛ (Hyp ⇡ ⇡ A ⇡ ⇡ B) (# 2 (comp ⇡ ⇡ ⇡ A ⇡ ⇡ ⇡ B ⇡ ⇡ ⇡ C # 1 # 0)))))))
      ∶ Hyp A C := by
  tc

end Hyperfunctions
