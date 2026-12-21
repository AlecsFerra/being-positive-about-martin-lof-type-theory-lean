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
public def Hyp (A B : Tm 2 n) : Tm 2 n := μ 0 ⸨ A , B ⸩

@[expose]
public def Next (f : Tm 2 n) : Tm 2 n := Tm.ctor 0 0 f

term_lemmas hyp : Hyp A B in 2
term_lemmas next : Next f in 2

@[expose]
public def unfoldMotive : Tm 2 (n + 2) := Π̶ (Π̶ (μ 0 # 1) (pr₁ # 2)) (pr₂ # 2)

@[expose]
public def unfoldMethod : Fin 1 → Tm 2 (n + 2)
  | 0 => ƛ (# 1 (ƛ (# 1 (pr₁ # 0))))

@[expose]
public def unfold (A B : Tm 2 n) : Tm 2 n := Δ[0].recursor unfoldMotive unfoldMethod ⸨ A , B ⸩

recursor_lemmas unfold : Δ[0] unfoldMotive unfoldMethod in 2
term_lemmas unfold : unfold A B in 2

@[expose]
public def UnfoldTotal (i : Tm 2 n) : Tm 2 n := Δ[0].total unfoldMotive i

term_lemmas unfoldTotal : UnfoldTotal i in 2

@[expose]
public def Unfolded (A B : Tm 2 n) : Tm 2 n := Π̶ (Π̶ (Hyp A B) (⇡ A)) (⇡ B)

term_lemmas unfolded : Unfolded A B in 2

public theorem unfold_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) :
    Δ ∣ Γ ⊢ unfold A B ∶ Π̶ (Hyp A B) (Unfolded ⇡ A ⇡ B) := by
  apply TC.recursor
  tc

theorem unfoldRec_typed : Δ ∣ Γ ⊢ Δ[0].recursor unfoldMotive unfoldMethod ∶ Π̶ Idx (Π̶ (μ 0 # 0) unfoldMotive) := by
  apply TC.recursor_fn
  tc

theorem unfold_congr (hA : Δ ∣ Γ ⊢ A ≡ A' ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ≡ B' ∶ 𝓤 0) :
    Δ ∣ Γ ⊢ unfold A B ≡ unfold A' B' ∶ Π̶ (Hyp A B) (Unfolded ⇡ A ⇡ B) := by
  tc [unfoldRec_typed]

public theorem unfold_next (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hf : Δ ∣ Γ ⊢ f ∶ Unfolded A B) :
    Δ ∣ Γ ⊢ unfold A B (Next f) ≡ f ∶ Unfolded A B := by
  apply TC.iota
  case h =>
    tc
    apply TC.lamβ (τ := Π̶ (UnfoldTotal ⸨ ⇡ A , ⇡ B ⸩) (⇡ ⇡ A))
    tc [unfold_typed]
  tc

-- 𝕂 : A → B ↬ A, with ι (𝕂 x) k = x
@[expose]
public def const (x : Tm 2 n) : Tm 2 n := Next (ƛ (⇡ x))

term_lemmas const : const x in 2

public theorem const_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hx : Δ ∣ Γ ⊢ x ∶ A) :
    Δ ∣ Γ ⊢ const x ∶ Hyp B A := by
  tc

public theorem unfold_const (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hx : Δ ∣ Γ ⊢ x ∶ A)
    (hk : Δ ∣ Γ ⊢ k ∶ Π̶ (Hyp B A) ⇡ B) : Δ ∣ Γ ⊢ unfold B A (const x) k ≡ x ∶ A := by
  tc [unfold_next]

-- _◃_ : (A → B) → A ↬ B → A ↬ B, with ι (f ◃ h) k = f (k h)
@[expose]
public def push (f h : Tm 2 n) : Tm 2 n := Next (ƛ (⇡ f (# 0 ⇡ h)))

term_lemmas push : push f h in 2

public theorem push_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hf : Δ ∣ Γ ⊢ f ∶ Π̶ A ⇡ B)
    (hh : Δ ∣ Γ ⊢ h ∶ Hyp A B) : Δ ∣ Γ ⊢ push f h ∶ Hyp A B := by
  tc

theorem push_congr (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hf : Δ ∣ Γ ⊢ f ≡ f' ∶ Π̶ A ⇡ B)
    (hh : Δ ∣ Γ ⊢ h ≡ h' ∶ Hyp A B) : Δ ∣ Γ ⊢ push f h ≡ push f' h' ∶ Hyp A B := by
  tc

public theorem unfold_push (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hf : Δ ∣ Γ ⊢ f ∶ Π̶ A ⇡ B)
    (hh : Δ ∣ Γ ⊢ h ∶ Hyp A B) (hk : Δ ∣ Γ ⊢ k ∶ Π̶ (Hyp A B) ⇡ A) :
    Δ ∣ Γ ⊢ unfold A B (push f h) k ≡ f (k h) ∶ B := by
  tc [unfold_next]

-- Prod A B = (A → B) ↬ B, Cons A B = B ↬ (A → B)
@[expose]
public def Prod (A B : Tm 2 n) : Tm 2 n := Hyp (Π̶ A ⇡ B) B

@[expose]
public def Cons (A B : Tm 2 n) : Tm 2 n := Hyp B (Π̶ A ⇡ B)

term_lemmas prodTy : Prod A B in 2
term_lemmas consTy : Cons A B in 2

-- cons : A → Prod A B → Prod A B, with ι (cons x h) k = k h x
@[expose]
public def cons (x h : Tm 2 n) : Tm 2 n := Next (ƛ (# 0 ⇡ h ⇡ x))

term_lemmas cons : cons x h in 2

public theorem cons_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hx : Δ ∣ Γ ⊢ x ∶ A)
    (hh : Δ ∣ Γ ⊢ h ∶ Prod A B) : Δ ∣ Γ ⊢ cons x h ∶ Prod A B := by
  tc

public theorem unfold_cons (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hx : Δ ∣ Γ ⊢ x ∶ A)
    (hh : Δ ∣ Γ ⊢ h ∶ Prod A B) (hk : Δ ∣ Γ ⊢ k ∶ Π̶ (Prod A B) (Π̶ ⇡ A ⇡ ⇡ B)) :
    Δ ∣ Γ ⊢ unfold (Π̶ A ⇡ B) B (cons x h) k ≡ k h x ∶ B := by
  tc [unfold_next]

-- prod : (A → B → B) → Cons A B → Cons A B, with ι (prod f h) k x = f x (k h)
@[expose]
public def prod (f h : Tm 2 n) : Tm 2 n := Next (ƛ (ƛ (⇡ ⇡ f # 0 (# 1 ⇡ ⇡ h))))

term_lemmas prod : prod f h in 2

public theorem prod_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0)
    (hf : Δ ∣ Γ ⊢ f ∶ Π̶ A (Π̶ ⇡ B ⇡ ⇡ B)) (hh : Δ ∣ Γ ⊢ h ∶ Cons A B) :
    Δ ∣ Γ ⊢ prod f h ∶ Cons A B := by
  tc

public theorem unfold_prod (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0)
    (hf : Δ ∣ Γ ⊢ f ∶ Π̶ A (Π̶ ⇡ B ⇡ ⇡ B)) (hh : Δ ∣ Γ ⊢ h ∶ Cons A B)
    (hk : Δ ∣ Γ ⊢ k ∶ Π̶ (Cons A B) ⇡ B) (hx : Δ ∣ Γ ⊢ x ∶ A) :
    Δ ∣ Γ ⊢ unfold B (Π̶ A ⇡ B) (prod f h) k x ≡ f x (k h) ∶ B := by
  tc [unfold_next]

-- cata : (((C → A) → B) → C) → A ↬ B → C, with cata ϕ h = ϕ (λ k. ι h (k ∘ cata ϕ)).
-- The algebra is taken after the hyperfunction, since the method must work at every index.
@[expose]
public def Alg (C A B : Tm 2 n) : Tm 2 n := Π̶ (Π̶ (Π̶ C ⇡ A) ⇡ B) ⇡ C

term_lemmas alg : Alg C A B in 2

@[expose]
public def cataMotive (C : Tm 2 n) : Tm 2 (n + 2) := Π̶ (Alg ⇡ ⇡ C (pr₁ # 1) (pr₂ # 1)) ⇡ ⇡ ⇡ C

motive_lemmas cataMotive : cataMotive C in 2

@[expose]
public def cataMethod : Fin 1 → Tm 2 (n + 2)
  | 0 => ƛ (# 0 (ƛ (# 2 (ƛ (# 1 (pr₂ # 0 # 2))))))

@[expose]
public def cata (A B C : Tm 2 n) : Tm 2 n := Δ[0].recursor (cataMotive C) cataMethod ⸨ A , B ⸩

recursor_lemmas cata : Δ[0] _ cataMethod with cataMotive C in 2
term_lemmas cata : cata A B C in 2

@[expose]
public def CataTotal (C A B : Tm 2 n) : Tm 2 n := Δ[0].total (cataMotive C) ⸨ A , B ⸩

term_lemmas cataTotal : CataTotal C A B in 2

public theorem cata_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0) :
    Δ ∣ Γ ⊢ cata A B C ∶ Π̶ (Hyp A B) (Π̶ (Alg ⇡ C ⇡ A ⇡ B) ⇡ ⇡ C) := by
  apply TC.recursor
  tc

theorem cata_hyp_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0)
    (hh : Δ ∣ Γ ⊢ h ∶ Hyp A B) : Δ ∣ Γ ⊢ cata A B C h ∶ Π̶ (Alg C A B) ⇡ C := by
  tc [cata_typed hA hB hC]

theorem cata_app_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0)
    (hh : Δ ∣ Γ ⊢ h ∶ Hyp A B) (hϕ : Δ ∣ Γ ⊢ ϕ ∶ Alg C A B) : Δ ∣ Γ ⊢ cata A B C h ϕ ∶ C := by
  tc [cata_typed hA hB hC]

theorem cata_pass (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0)
    (hϕ : Δ ∣ Γ ⊢ ϕ ∶ Alg C A B) :
    Δ ∣ Γ ∷ Π̶ C ⇡ A ∷ Hyp ⇡ A ⇡ B ⊢ (ƛ (# 2 (pr₂ # 0 ⇡ ⇡ ⇡ ϕ))) ⸨ # 0 , cata ⇡ ⇡ A ⇡ ⇡ B ⇡ ⇡ C # 0 ⸩
      ≡ # 1 (cata ⇡ ⇡ A ⇡ ⇡ B ⇡ ⇡ C # 0 ⇡ ⇡ ϕ) ∶ ⇡ ⇡ A := by
  apply TC.lamβ (τ := CataTotal ⇡ ⇡ C ⇡ ⇡ A ⇡ ⇡ B)
  tc [cata_hyp_typed]

theorem cata_pass' (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0) :
    Δ ∣ Γ ∷ Alg C A B ∷ Π̶ ⇡ C ⇡ ⇡ A ∷ Hyp ⇡ ⇡ A ⇡ ⇡ B
      ⊢ (ƛ (# 2 (pr₂ # 0 # 3))) ⸨ # 0 , cata ⇡ ⇡ ⇡ A ⇡ ⇡ ⇡ B ⇡ ⇡ ⇡ C # 0 ⸩
      ≡ # 1 (cata ⇡ ⇡ ⇡ A ⇡ ⇡ ⇡ B ⇡ ⇡ ⇡ C # 0 # 2) ∶ ⇡ ⇡ ⇡ A := by
  apply TC.lamβ (τ := CataTotal ⇡ ⇡ ⇡ C ⇡ ⇡ ⇡ A ⇡ ⇡ ⇡ B)
  tc [cata_hyp_typed]

theorem cata_cont (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0)
    (hf : Δ ∣ Γ ⊢ f ∶ Unfolded A B) (hϕ : Δ ∣ Γ ⊢ ϕ ∶ Alg C A B) :
    Δ ∣ Γ ∷ Π̶ C ⇡ A ⊢ (ƛ (⇡ ⇡ f (ƛ (# 1 ⸨ # 0 , cata ⇡ ⇡ ⇡ A ⇡ ⇡ ⇡ B ⇡ ⇡ ⇡ C # 0 ⸩)))) (ƛ (# 1 (pr₂ # 0 ⇡ ⇡ ϕ)))
      ≡ ⇡ f (ƛ (# 1 (cata ⇡ ⇡ A ⇡ ⇡ B ⇡ ⇡ C # 0 ⇡ ⇡ ϕ))) ∶ ⇡ B := by
  apply TC.lamβ (τ := Π̶ (CataTotal ⇡ C ⇡ A ⇡ B) ⇡ ⇡ A)
  tc [cata_hyp_typed, cata_pass]

theorem cata_cont' (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0)
    (hf : Δ ∣ Γ ⊢ f ∶ Unfolded A B) :
    Δ ∣ Γ ∷ Alg C A B ∷ Π̶ ⇡ C ⇡ ⇡ A ⊢ (ƛ (⇡ ⇡ ⇡ f (ƛ (# 1 ⸨ # 0 , cata ⇡ ⇡ ⇡ ⇡ A ⇡ ⇡ ⇡ ⇡ B ⇡ ⇡ ⇡ ⇡ C # 0 ⸩)))) (ƛ (# 1 (pr₂ # 0 # 2)))
      ≡ ⇡ ⇡ f (ƛ (# 1 (cata ⇡ ⇡ ⇡ A ⇡ ⇡ ⇡ B ⇡ ⇡ ⇡ C # 0 # 2))) ∶ ⇡ ⇡ B := by
  apply TC.lamβ (τ := Π̶ (CataTotal ⇡ ⇡ C ⇡ ⇡ A ⇡ ⇡ B) ⇡ ⇡ ⇡ A)
  tc [cata_hyp_typed, cata_pass']

public theorem cata_next (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0)
    (hf : Δ ∣ Γ ⊢ f ∶ Unfolded A B) (hϕ : Δ ∣ Γ ⊢ ϕ ∶ Alg C A B) :
    Δ ∣ Γ ⊢ cata A B C (Next f) ϕ ≡ ϕ (ƛ (⇡ f (ƛ (# 1 (cata ⇡ ⇡ A ⇡ ⇡ B ⇡ ⇡ C # 0 ⇡ ⇡ ϕ))))) ∶ C := by
  apply TC.head_step
  case hf =>
    apply TC.iota
    tc [cata_app_typed, cata_cont']
  tc [cata_app_typed, cata_cont, cata_cont']

-- run : A ↬ A → A, with run h = ι h (hyp run), i.e. run = cata (λ g. g id)
@[expose]
public def run (A h : Tm 2 n) : Tm 2 n := cata A A A h (ƛ (# 0 (ƛ (# 0))))

term_lemmas run : run A h in 2

public theorem run_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hh : Δ ∣ Γ ⊢ h ∶ Hyp A A) : Δ ∣ Γ ⊢ run A h ∶ A := by
  tc [cata_app_typed]

public theorem run_next (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hf : Δ ∣ Γ ⊢ f ∶ Unfolded A A) :
    Δ ∣ Γ ⊢ run A (Next f) ≡ f (ƛ (run ⇡ A # 0)) ∶ A := by
  refine (cata_next hA hA hA hf ?_).trans ?_
  · tc
  apply TC.lamβ (τ := Π̶ (Π̶ A ⇡ A) ⇡ A)
  case h =>
    apply TC.lamβ (τ := Π̶ A ⇡ A)
    all_goals tc [cata_app_typed]
  all_goals tc [cata_app_typed]

-- Lists, the second declaration of Δ
@[expose]
public def List (A : Tm 2 n) : Tm 2 n := μ 1 A

@[expose]
public def nil : Tm 2 n := Tm.ctor 1 0 ⋆

@[expose]
public def lcons (x xs : Tm 2 n) : Tm 2 n := Tm.ctor 1 1 ⸨ x , xs ⸩

term_lemmas list : List A in 2
term_lemmas nil : nil in 2
term_lemmas lcons : lcons x xs in 2

-- fold : (A → B → C) → C → List A → B ↬ C, with fold f b [] = 𝕂 b and fold f b (x ∷ xs) = f x ◃ fold f b xs.
-- The step and the base are taken after the list, since the methods must work at every index.
@[expose]
public def foldMotive (B C : Tm 2 n) : Tm 2 (n + 2) :=
  Π̶ (Π̶ (# 1) (Π̶ ⇡ ⇡ ⇡ B ⇡ ⇡ ⇡ ⇡ C)) (Π̶ ⇡ ⇡ ⇡ C (Hyp ⇡ ⇡ ⇡ ⇡ B ⇡ ⇡ ⇡ ⇡ C))

@[expose]
public def foldMethod : Fin 2 → Tm 2 (n + 2)
  | 0 => ƛ (ƛ (const (# 0)))
  | 1 => ƛ (ƛ (push (# 1 (pr₁ # 2)) (pr₂ (pr₂ # 2) # 1 # 0)))

@[expose]
public def fold (A B C f b xs : Tm 2 n) : Tm 2 n := Δ[1].recursor (foldMotive B C) foldMethod A xs f b

motive_lemmas foldMotive : foldMotive B C in 2
recursor_lemmas fold : Δ[1] _ foldMethod with foldMotive B C in 2
term_lemmas fold : fold A B C f b xs in 2

@[expose]
public def FoldTy (A B C : Tm 2 n) : Tm 2 n := Π̶ (Π̶ A (Π̶ ⇡ B ⇡ ⇡ C)) (Π̶ ⇡ C (Hyp ⇡ ⇡ B ⇡ ⇡ C))

term_lemmas foldTy : FoldTy A B C in 2

theorem fold_rec_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0) :
    Δ ∣ Γ ⊢ Δ[1].recursor (foldMotive B C) foldMethod A
      ∶ Π̶ (List A) (Π̶ (Π̶ ⇡ A (Π̶ ⇡ ⇡ B ⇡ ⇡ ⇡ C)) (Π̶ ⇡ ⇡ C (Hyp ⇡ ⇡ ⇡ B ⇡ ⇡ ⇡ C))) := by
  apply TC.recursor
  tc

public theorem fold_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0)
    (hf : Δ ∣ Γ ⊢ f ∶ Π̶ A (Π̶ ⇡ B ⇡ ⇡ C)) (hb : Δ ∣ Γ ⊢ b ∶ C) (hxs : Δ ∣ Γ ⊢ xs ∶ List A) :
    Δ ∣ Γ ⊢ fold A B C f b xs ∶ Hyp B C := by
  tc [fold_rec_typed hA hB hC]

theorem fold_rec_app_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0)
    (hxs : Δ ∣ Γ ⊢ xs ∶ List A) : Δ ∣ Γ ⊢ Δ[1].recursor (foldMotive B C) foldMethod A xs ∶ FoldTy A B C := by
  tc [fold_rec_typed hA hB hC]

theorem fold_up_head (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0)
    (hx : Δ ∣ Γ ⊢ x ∶ A) (hxs : Δ ∣ Γ ⊢ xs ∶ List A) :
    Δ ∣ Γ ⊢ pr₁ ⸨ pr₁ ⸨ x , xs ⸩ , ⸨ pr₂ ⸨ x , xs ⸩ , Δ[1].recursor (foldMotive B C) foldMethod A (pr₂ ⸨ x , xs ⸩) ⸩ ⸩ ≡ x ∶ A := by
  apply TC.fstβ (B := Σ̶ (List A) (FoldTy ⇡ A ⇡ B ⇡ C))
  tc [fold_rec_app_typed]

theorem fold_up_tail (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0)
    (hx : Δ ∣ Γ ⊢ x ∶ A) (hxs : Δ ∣ Γ ⊢ xs ∶ List A) :
    Δ ∣ Γ ⊢ pr₂ ⸨ pr₁ ⸨ x , xs ⸩ , ⸨ pr₂ ⸨ x , xs ⸩ , Δ[1].recursor (foldMotive B C) foldMethod A (pr₂ ⸨ x , xs ⸩) ⸩ ⸩
      ≡ ⸨ pr₂ ⸨ x , xs ⸩ , Δ[1].recursor (foldMotive B C) foldMethod A (pr₂ ⸨ x , xs ⸩) ⸩ ∶ Σ̶ (List A) (FoldTy ⇡ A ⇡ B ⇡ C) := by
  apply TC.sndβ
  tc [fold_rec_app_typed]

theorem fold_up_rec (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0)
    (hx : Δ ∣ Γ ⊢ x ∶ A) (hxs : Δ ∣ Γ ⊢ xs ∶ List A) :
    Δ ∣ Γ ⊢ pr₂ ⸨ pr₂ ⸨ x , xs ⸩ , Δ[1].recursor (foldMotive B C) foldMethod A (pr₂ ⸨ x , xs ⸩) ⸩ ≡ Δ[1].recursor (foldMotive B C) foldMethod A (pr₂ ⸨ x , xs ⸩) ∶ FoldTy A B C := by
  apply TC.sndβ
  tc [fold_rec_app_typed]

theorem fold_congr (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0)
    (hf : Δ ∣ Γ ⊢ f ∶ Π̶ A (Π̶ ⇡ B ⇡ ⇡ C)) (hb : Δ ∣ Γ ⊢ b ∶ C) (hxs : Δ ∣ Γ ⊢ xs ≡ xs' ∶ List A) :
    Δ ∣ Γ ⊢ fold A B C f b xs ≡ fold A B C f b xs' ∶ Hyp B C := by
  tc [fold_rec_typed hA hB hC]

public theorem fold_nil (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0)
    (hf : Δ ∣ Γ ⊢ f ∶ Π̶ A (Π̶ ⇡ B ⇡ ⇡ C)) (hb : Δ ∣ Γ ⊢ b ∶ C) :
    Δ ∣ Γ ⊢ fold A B C f b nil ≡ const b ∶ Hyp B C := by
  apply TC.head_step (τ := C) (υ := Hyp ⇡ B ⇡ C)
  case hf =>
    apply TC.head_step (τ := Π̶ A (Π̶ ⇡ B ⇡ ⇡ C)) (υ := Π̶ ⇡ C (Hyp ⇡ ⇡ B ⇡ ⇡ C))
    case hf =>
      apply TC.iota
      tc
    tc
  tc

public theorem fold_cons (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0)
    (hf : Δ ∣ Γ ⊢ f ∶ Π̶ A (Π̶ ⇡ B ⇡ ⇡ C)) (hb : Δ ∣ Γ ⊢ b ∶ C) (hx : Δ ∣ Γ ⊢ x ∶ A)
    (hxs : Δ ∣ Γ ⊢ xs ∶ List A) :
    Δ ∣ Γ ⊢ fold A B C f b (lcons x xs) ≡ push (f x) (fold A B C f b xs) ∶ Hyp B C := by
  apply TC.head_step (τ := C) (υ := Hyp ⇡ B ⇡ C)
  case hf =>
    apply TC.head_step (τ := Π̶ A (Π̶ ⇡ B ⇡ ⇡ C)) (υ := Π̶ ⇡ C (Hyp ⇡ ⇡ B ⇡ ⇡ C))
    case hf =>
      apply TC.iota
      tc [fold_rec_app_typed, fold_up_head, fold_up_tail]
    tc [fold_rec_app_typed, fold_up_head, fold_up_tail]
  tc [fold_rec_app_typed, fold_congr, fold_up_head, fold_up_tail]

-- dimap : (B → B′) → (A′ → A) → A ↬ B → A′ ↬ B′,
-- with ι (dimap f g h) k = f (ι h (λ x. g (k (dimap f g x)))).
-- The maps are taken after the hyperfunction, since the method must work at every index.
@[expose]
public def dimapMotive (A' B' : Tm 2 n) : Tm 2 (n + 2) :=
  Π̶ (Π̶ (pr₂ # 1) ⇡ ⇡ ⇡ B') (Π̶ (Π̶ ⇡ ⇡ ⇡ A' (pr₁ # 3)) (Hyp ⇡ ⇡ ⇡ ⇡ A' ⇡ ⇡ ⇡ ⇡ B'))

motive_lemmas dimapMotive : dimapMotive A' B' in 2

@[expose]
public def dimapMethod : Fin 1 → Tm 2 (n + 2)
  | 0 => ƛ (ƛ (Next (ƛ (# 2 (# 3 (ƛ (# 2 (# 1 (pr₂ # 0 # 3 # 2)))))))))

@[expose]
public def dimap (A B A' B' f g h : Tm 2 n) : Tm 2 n :=
  Δ[0].recursor (dimapMotive A' B') dimapMethod ⸨ A , B ⸩ h f g

recursor_lemmas dimap : Δ[0] _ dimapMethod with dimapMotive A' B' in 2
term_lemmas dimap : dimap A B A' B' f g h in 2

@[expose]
public def DimapTy (A B A' B' : Tm 2 n) : Tm 2 n :=
  Π̶ (Π̶ B ⇡ B') (Π̶ (Π̶ ⇡ A' ⇡ ⇡ A) (Hyp ⇡ ⇡ A' ⇡ ⇡ B'))

term_lemmas dimapTy : DimapTy A B A' B' in 2

theorem dimap_rec_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hA' : Δ ∣ Γ ⊢ A' ∶ 𝓤 0)
    (hB' : Δ ∣ Γ ⊢ B' ∶ 𝓤 0) :
    Δ ∣ Γ ⊢ Δ[0].recursor (dimapMotive A' B') dimapMethod ⸨ A , B ⸩ ∶ Π̶ (Hyp A B) (DimapTy ⇡ A ⇡ B ⇡ A' ⇡ B') := by
  apply TC.recursor
  tc

public theorem dimap_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hA' : Δ ∣ Γ ⊢ A' ∶ 𝓤 0)
    (hB' : Δ ∣ Γ ⊢ B' ∶ 𝓤 0) (hf : Δ ∣ Γ ⊢ f ∶ Π̶ B ⇡ B') (hg : Δ ∣ Γ ⊢ g ∶ Π̶ A' ⇡ A)
    (hh : Δ ∣ Γ ⊢ h ∶ Hyp A B) : Δ ∣ Γ ⊢ dimap A B A' B' f g h ∶ Hyp A' B' := by
  tc [dimap_rec_typed hA hB hA' hB']

@[expose]
public def DimapTotal (A B A' B' : Tm 2 n) : Tm 2 n := Δ[0].total (dimapMotive A' B') ⸨ A , B ⸩

term_lemmas dimapTotal : DimapTotal A B A' B' in 2

theorem dimap_rec_app_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hA' : Δ ∣ Γ ⊢ A' ∶ 𝓤 0)
    (hB' : Δ ∣ Γ ⊢ B' ∶ 𝓤 0) (hh : Δ ∣ Γ ⊢ h ∶ Hyp A B) :
    Δ ∣ Γ ⊢ Δ[0].recursor (dimapMotive A' B') dimapMethod ⸨ A , B ⸩ h ∶ DimapTy A B A' B' := by
  tc [dimap_rec_typed hA hB hA' hB']

theorem dimap_proj (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hA' : Δ ∣ Γ ⊢ A' ∶ 𝓤 0)
    (hB' : Δ ∣ Γ ⊢ B' ∶ 𝓤 0) (hF : Δ ∣ Γ ∷ Hyp A B ⊢ F ∶ Π̶ ⇡ B ⇡ ⇡ B')
    (hG : Δ ∣ Γ ∷ Hyp A B ⊢ G ∶ Π̶ ⇡ A' ⇡ ⇡ A) :
    Δ ∣ Γ ∷ Hyp A B ⊢ pr₂ ⸨ # 0 , Δ[0].recursor (dimapMotive ⇡ A' ⇡ B') dimapMethod ⸨ ⇡ A , ⇡ B ⸩ # 0 ⸩ F G ≡ Δ[0].recursor (dimapMotive ⇡ A' ⇡ B') dimapMethod ⸨ ⇡ A , ⇡ B ⸩ # 0 F G ∶ Hyp ⇡ A' ⇡ B' := by
  tc [dimap_rec_app_typed hA.weaken hB.weaken hA'.weaken]

theorem dimap_pass (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hA' : Δ ∣ Γ ⊢ A' ∶ 𝓤 0)
    (hB' : Δ ∣ Γ ⊢ B' ∶ 𝓤 0)
    (hb : Δ ∣ Γ ∷ Π̶ (Hyp A' B') ⇡ A' ∷ Hyp ⇡ A ⇡ B ∷ DimapTotal ⇡ ⇡ A ⇡ ⇡ B ⇡ ⇡ A' ⇡ ⇡ B' ⊢ b ∶ ⇡ T) :
    Δ ∣ Γ ∷ Π̶ (Hyp A' B') ⇡ A' ∷ Hyp ⇡ A ⇡ B ⊢ (ƛ b) ⸨ # 0 , Δ[0].recursor (dimapMotive ⇡ ⇡ A' ⇡ ⇡ B') dimapMethod ⸨ ⇡ ⇡ A , ⇡ ⇡ B ⸩ # 0 ⸩
      ≡ b [/ ⸨ # 0 , Δ[0].recursor (dimapMotive ⇡ ⇡ A' ⇡ ⇡ B') dimapMethod ⸨ ⇡ ⇡ A , ⇡ ⇡ B ⸩ # 0 ⸩ ] ∶ T := by
  refine TC.lamβ_self ?_ hb
  tc [dimap_rec_app_typed]

theorem dimap_up (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hA' : Δ ∣ Γ ⊢ A' ∶ 𝓤 0)
    (hB' : Δ ∣ Γ ⊢ B' ∶ 𝓤 0) (hu : Δ ∣ Γ ⊢ u ∶ Unfolded A B)
    (hK : Δ ∣ Γ ∷ Π̶ (Hyp A' B') ⇡ A' ⊢ K ∶ Π̶ (DimapTotal ⇡ A ⇡ B ⇡ A' ⇡ B') ⇡ ⇡ A) :
    Δ ∣ Γ ∷ Π̶ (Hyp A' B') ⇡ A' ⊢ (ƛ (⇡ ⇡ u (ƛ (# 1 ⸨ # 0 , Δ[0].recursor (dimapMotive ⇡ ⇡ ⇡ A' ⇡ ⇡ ⇡ B') dimapMethod ⸨ ⇡ ⇡ ⇡ A , ⇡ ⇡ ⇡ B ⸩ # 0 ⸩)))) K
      ≡ ⇡ u (ƛ (⇡ K ⸨ # 0 , Δ[0].recursor (dimapMotive ⇡ ⇡ A' ⇡ ⇡ B') dimapMethod ⸨ ⇡ ⇡ A , ⇡ ⇡ B ⸩ # 0 ⸩)) ∶ ⇡ B := by
  apply TC.lamβ (τ := Π̶ (DimapTotal ⇡ A ⇡ B ⇡ A' ⇡ B') ⇡ ⇡ A)
  tc [dimap_rec_app_typed]

theorem dimap_rec_next (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hA' : Δ ∣ Γ ⊢ A' ∶ 𝓤 0)
    (hB' : Δ ∣ Γ ⊢ B' ∶ 𝓤 0) (hu : Δ ∣ Γ ⊢ u ∶ Unfolded A B) :
    Δ ∣ Γ ⊢ Δ[0].recursor (dimapMotive A' B') dimapMethod ⸨ A , B ⸩ (Next u)
      ≡ ƛ (ƛ (Next (ƛ (# 2 (⇡ ⇡ ⇡ u (ƛ (# 2 (# 1
          (Δ[0].recursor (dimapMotive ⇡ ⇡ ⇡ ⇡ A' ⇡ ⇡ ⇡ ⇡ B') dimapMethod ⸨ ⇡ ⇡ ⇡ ⇡ A , ⇡ ⇡ ⇡ ⇡ B ⸩ # 0 # 3 # 2)))))))))
      ∶ DimapTy A B A' B' := by
  apply TC.iota
  tc [dimap_typed, dimap_up, dimap_pass, dimap_proj]

public theorem dimap_next (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hA' : Δ ∣ Γ ⊢ A' ∶ 𝓤 0)
    (hB' : Δ ∣ Γ ⊢ B' ∶ 𝓤 0) (hf : Δ ∣ Γ ⊢ f ∶ Π̶ B ⇡ B') (hg : Δ ∣ Γ ⊢ g ∶ Π̶ A' ⇡ A)
    (hu : Δ ∣ Γ ⊢ u ∶ Unfolded A B) :
    Δ ∣ Γ ⊢ dimap A B A' B' f g (Next u)
      ≡ Next (ƛ (⇡ f (⇡ u (ƛ (⇡ ⇡ g (# 1 (dimap ⇡ ⇡ A ⇡ ⇡ B ⇡ ⇡ A' ⇡ ⇡ B' ⇡ ⇡ f ⇡ ⇡ g # 0))))))) ∶ Hyp A' B' := by
  apply TC.head_step (τ := Π̶ A' ⇡ A) (υ := Hyp ⇡ A' ⇡ B')
  case hf =>
    apply TC.head_step (τ := Π̶ B ⇡ B') (υ := Π̶ (Π̶ ⇡ A' ⇡ ⇡ A) (Hyp ⇡ ⇡ A' ⇡ ⇡ B'))
    case hf => tc [dimap_typed, dimap_rec_next]
    tc [dimap_typed]
  tc [dimap_typed]

-- lmap : (B → C) → A ↬ B → A ↬ C and rmap : (A → B) → B ↬ C → A ↬ C as instances of dimap
@[expose]
public def lmap (A B B' f h : Tm 2 n) : Tm 2 n := dimap A B A B' f (ƛ (# 0)) h

@[expose]
public def rmap (A B A' g h : Tm 2 n) : Tm 2 n := dimap A B A' B (ƛ (# 0)) g h

term_lemmas lmap : lmap A B B' f h in 2
term_lemmas rmap : rmap A B A' g h in 2

public theorem lmap_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hB' : Δ ∣ Γ ⊢ B' ∶ 𝓤 0)
    (hf : Δ ∣ Γ ⊢ f ∶ Π̶ B ⇡ B') (hh : Δ ∣ Γ ⊢ h ∶ Hyp A B) : Δ ∣ Γ ⊢ lmap A B B' f h ∶ Hyp A B' := by
  tc [dimap_typed]

public theorem rmap_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hA' : Δ ∣ Γ ⊢ A' ∶ 𝓤 0)
    (hg : Δ ∣ Γ ⊢ g ∶ Π̶ A' ⇡ A) (hh : Δ ∣ Γ ⊢ h ∶ Hyp A B) : Δ ∣ Γ ⊢ rmap A B A' g h ∶ Hyp A' B := by
  tc [dimap_typed]

public theorem lmap_next (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hB' : Δ ∣ Γ ⊢ B' ∶ 𝓤 0)
    (hf : Δ ∣ Γ ⊢ f ∶ Π̶ B ⇡ B') (hu : Δ ∣ Γ ⊢ u ∶ Unfolded A B) :
    Δ ∣ Γ ⊢ lmap A B B' f (Next u) ≡ Next (ƛ (⇡ f (⇡ u (ƛ (# 1 (lmap ⇡ ⇡ A ⇡ ⇡ B ⇡ ⇡ B' ⇡ ⇡ f # 0)))))) ∶ Hyp A B' := by
  tc [dimap_typed, dimap_next]

public theorem rmap_next (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hA' : Δ ∣ Γ ⊢ A' ∶ 𝓤 0)
    (hg : Δ ∣ Γ ⊢ g ∶ Π̶ A' ⇡ A) (hu : Δ ∣ Γ ⊢ u ∶ Unfolded A B) :
    Δ ∣ Γ ⊢ rmap A B A' g (Next u) ≡ Next (ƛ (⇡ u (ƛ (⇡ ⇡ g (# 1 (rmap ⇡ ⇡ A ⇡ ⇡ B ⇡ ⇡ A' ⇡ ⇡ g # 0)))))) ∶ Hyp A' B := by
  tc [dimap_typed, dimap_next]

-- _#_ : B ↬ C → A ↬ B → A ↬ C, with ι (f # g) k = ι f (λ h. ι g (λ x. k (h # x))).
-- Recursion on f; the second hyperfunction is taken after it.
@[expose]
public def compMotive (A : Tm 2 n) : Tm 2 (n + 2) := Π̶ (Hyp ⇡ ⇡ A (pr₁ # 1)) (Hyp ⇡ ⇡ ⇡ A (pr₂ # 2))

motive_lemmas compMotive : compMotive A in 2

@[expose]
public def compMethod (A : Tm 2 n) : Fin 1 → Tm 2 (n + 2)
  | 0 => ƛ (Next (ƛ (# 2 (ƛ (unfold ⇡ ⇡ ⇡ ⇡ ⇡ A (pr₁ # 4) # 2 (ƛ (# 2 (pr₂ # 1 # 0))))))))

recursor_lemmas comp : Δ[0] _ compMethod A with compMotive A in 2

@[expose]
public def comp (A B C f g : Tm 2 n) : Tm 2 n := Δ[0].recursor (compMotive A) (compMethod A) ⸨ B , C ⸩ f g

term_lemmas comp : comp A B C f g in 2

@[expose]
public def CompTy (A B C : Tm 2 n) : Tm 2 n := Π̶ (Hyp A B) (Hyp ⇡ A ⇡ C)

term_lemmas compTy : CompTy A B C in 2

theorem comp_rec_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0) :
    Δ ∣ Γ ⊢ Δ[0].recursor (compMotive A) (compMethod A) ⸨ B , C ⸩ ∶ Π̶ (Hyp B C) (CompTy ⇡ A ⇡ B ⇡ C) := by
  apply TC.recursor
  tc [unfold_typed]

public theorem comp_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0)
    (hf : Δ ∣ Γ ⊢ f ∶ Hyp B C) (hg : Δ ∣ Γ ⊢ g ∶ Hyp A B) : Δ ∣ Γ ⊢ comp A B C f g ∶ Hyp A C := by
  tc [comp_rec_typed]

@[expose]
public def CompTotal (A B C : Tm 2 n) : Tm 2 n := Δ[0].total (compMotive A) ⸨ B , C ⸩

term_lemmas compTotal : CompTotal A B C in 2

theorem comp_rec_app_typed (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0)
    (hY : Δ ∣ Γ ⊢ Y ∶ Hyp B C) : Δ ∣ Γ ⊢ Δ[0].recursor (compMotive A) (compMethod A) ⸨ B , C ⸩ Y ∶ CompTy A B C := by
  tc [comp_rec_typed]

theorem comp_proj (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0)
    (hY : Δ ∣ Γ ⊢ Y ∶ Hyp B C) (hX : Δ ∣ Γ ⊢ X ∶ Hyp A B) :
    Δ ∣ Γ ⊢ pr₂ ⸨ Y , Δ[0].recursor (compMotive A) (compMethod A) ⸨ B , C ⸩ Y ⸩ X ≡ Δ[0].recursor (compMotive A) (compMethod A) ⸨ B , C ⸩ Y X ∶ Hyp A C := by
  tc [comp_rec_app_typed]

theorem comp_pass (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0)
    (hY : Δ ∣ Γ ⊢ Y ∶ Hyp B C) (hb : Δ ∣ Γ ∷ CompTotal A B C ⊢ b ∶ ⇡ T) :
    Δ ∣ Γ ⊢ (ƛ b) ⸨ Y , Δ[0].recursor (compMotive A) (compMethod A) ⸨ B , C ⸩ Y ⸩ ≡ b [/ ⸨ Y , Δ[0].recursor (compMotive A) (compMethod A) ⸨ B , C ⸩ Y ⸩ ] ∶ T := by
  refine TC.lamβ_self ?_ hb
  tc [comp_rec_app_typed]

theorem comp_up (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0)
    (hu : Δ ∣ Γ ⊢ u ∶ Unfolded B C) (hK : Δ ∣ Γ ⊢ K ∶ Π̶ (CompTotal A B C) ⇡ B) :
    Δ ∣ Γ ⊢ (ƛ (⇡ u (ƛ (# 1 ⸨ # 0 , Δ[0].recursor (compMotive ⇡ ⇡ A) (compMethod ⇡ ⇡ A) ⸨ ⇡ ⇡ B , ⇡ ⇡ C ⸩ # 0 ⸩)))) K
      ≡ u (ƛ (⇡ K ⸨ # 0 , Δ[0].recursor (compMotive ⇡ A) (compMethod ⇡ A) ⸨ ⇡ B , ⇡ C ⸩ # 0 ⸩)) ∶ C := by
  apply TC.lamβ (τ := Π̶ (CompTotal A B C) ⇡ B)
  tc [comp_rec_app_typed]

theorem comp_rec_next (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0)
    (hu : Δ ∣ Γ ⊢ u ∶ Unfolded B C) :
    Δ ∣ Γ ⊢ Δ[0].recursor (compMotive A) (compMethod A) ⸨ B , C ⸩ (Next u)
      ≡ ƛ (Next (ƛ (⇡ ⇡ u (ƛ (unfold ⇡ ⇡ ⇡ A ⇡ ⇡ ⇡ B # 2 (ƛ (# 2
          (Δ[0].recursor (compMotive ⇡ ⇡ ⇡ ⇡ A) (compMethod ⇡ ⇡ ⇡ ⇡ A) ⸨ ⇡ ⇡ ⇡ ⇡ B , ⇡ ⇡ ⇡ ⇡ C ⸩ # 1 # 0))))))))
      ∶ CompTy A B C := by
  apply TC.iota
  tc [unfold_congr, comp_typed, comp_up, comp_pass, comp_proj]

public theorem comp_next (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 0) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 0) (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 0)
    (hu : Δ ∣ Γ ⊢ u ∶ Unfolded B C) (hg : Δ ∣ Γ ⊢ g ∶ Hyp A B) :
    Δ ∣ Γ ⊢ comp A B C (Next u) g
      ≡ Next (ƛ (⇡ u (ƛ (unfold ⇡ ⇡ A ⇡ ⇡ B ⇡ ⇡ g (ƛ (# 2 (comp ⇡ ⇡ ⇡ A ⇡ ⇡ ⇡ B ⇡ ⇡ ⇡ C # 1 # 0)))))))
      ∶ Hyp A C := by
  apply TC.head_step (τ := Hyp A B) (υ := Hyp ⇡ A ⇡ C)
  case hf => tc [unfold_typed, comp_typed, comp_rec_next]
  tc [unfold_typed, comp_typed]

end Hyperfunctions
