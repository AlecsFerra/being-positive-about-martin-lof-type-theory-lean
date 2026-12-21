module

public import PositiveTT.Syntax.Signature

public abbrev Ctx (s : Nat) := Env (Tm s)

section

set_option hygiene false

notation:40 Γ:41 "∋" x:41 "∶" τ:41 => LookupCtx Γ x τ

notation:40 Δ:41 "∣" Γ:41 "⊢" t:41 "≡" t':41 "∶" τ:41 => DefEq Δ Γ t t' τ

notation:40 Δ:41 "∣" Γ:41 "⊢" t:41 "∶" τ:41 => DefEq Δ Γ t t τ

notation:40 "⊢" Δ:41 => WfSig Δ

notation:40 Δ:41 "⊢" Γ:41 => WfCtx Δ Γ

public inductive LookupCtx : Ctx s n → Fin n → Tm s n → Prop where
| here  : Γ ∷ τ ∋ 0 ∶ ⇡ τ
| there : Γ ∋ n ∶ τ → Γ ∷ υ ∋ n.succ ∶ ⇡ τ

public inductive DefEq : Sig s → Ctx s n → Tm s n → Tm s n → Tm s n → Prop where
| symm :
    Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ
    -------------------
 → Δ ∣ Γ ⊢ t₂ ≡ t₁ ∶ τ
| trans :
    Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ
 → Δ ∣ Γ ⊢ t₂ ≡ t₃ ∶ τ
    -------------------
 → Δ ∣ Γ ⊢ t₁ ≡ t₃ ∶ τ
| conv :
    Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ₁
 → Δ ∣ Γ ⊢ τ₁ ≡ τ₂ ∶ 𝓤 ℓ
    ---------------------
 → Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ₂
| cumul :
    Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ 𝓤 ℓ
 → ℓ ≤ ℓ'
    ----------------------
 → Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ 𝓤 ℓ'
| var :
    Γ ∋ x ∶ τ
    ---------------
 → Δ ∣ Γ ⊢ # x ∶ τ
| u :
    -----------------------
    Δ ∣ Γ ⊢ 𝓤 ℓ ∶ 𝓤 (ℓ + 1)
| top :
    ---------------
    Δ ∣ Γ ⊢ ⊤̶ ∶ 𝓤 0
| star :
    -------------
    Δ ∣ Γ ⊢ ⋆ ∶ ⊤̶
| topElim :
    Δ ∣ Γ ∷ ⊤̶ ⊢ C ∶ 𝓤 ℓ
 → Δ ∣ Γ ⊢ d₁ ≡ d₂ ∶ C [/ ⋆ ]
 → Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ ⊤̶
    -----------------------------------------------------------
 → Δ ∣ Γ ⊢ Tm.topElim d₁ t₁ ≡ Tm.topElim d₂ t₂ ∶ C [/ t₁ ]
| topβ :
    Δ ∣ Γ ∷ ⊤̶ ⊢ C ∶ 𝓤 ℓ
 → Δ ∣ Γ ⊢ d ∶ C [/ ⋆ ]
    ---------------------------------------
 → Δ ∣ Γ ⊢ Tm.topElim d ⋆ ≡ d ∶ C [/ ⋆ ]
| topη :
    Δ ∣ Γ ⊢ t ∶ ⊤̶
    -----------------
 → Δ ∣ Γ ⊢ t ≡ ⋆ ∶ ⊤̶
| pi :
    Δ ∣ Γ ⊢ τ₁ ≡ τ₂ ∶ 𝓤 ℓ₁
 → Δ ∣ Γ ∷ τ₁ ⊢ υ₁ ≡ υ₂ ∶ 𝓤 ℓ₂
    -----------------------------------------
 → Δ ∣ Γ ⊢ Π̶ τ₁ υ₁ ≡ Π̶ τ₂ υ₂ ∶ 𝓤 (max ℓ₁ ℓ₂)
| lam :
    Δ ∣ Γ ∷ τ ⊢ υ ∶ 𝓤 ℓ'
 → Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ
 → Δ ∣ Γ ∷ τ ⊢ t₁ ≡ t₂ ∶ υ
    ------------------------------
 → Δ ∣ Γ ⊢ ƛ t₁ ≡ ƛ t₂ ∶ Π̶ τ υ
| app :
    Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ Π̶ τ υ
 → Δ ∣ Γ ⊢ m₁ ≡ m₂ ∶ τ
    ---------------------------------
 → Δ ∣ Γ ⊢ t₁ m₁ ≡ t₂ m₂ ∶ υ [/ m₁ ]
| lamβ :
    Δ ∣ Γ ∷ τ ⊢ t ∶ υ
 → Δ ∣ Γ ⊢ m ∶ τ
    -------------------------------------
 → Δ ∣ Γ ⊢ (ƛ t) m ≡ t [/ m ] ∶ υ [/ m ]
| lamη :
    Δ ∣ Γ ⊢ t ∶ Π̶ τ υ
    -------------------------------
 → Δ ∣ Γ ⊢ t ≡ ƛ (⇡ t # 0) ∶ Π̶ τ υ
| sigma :
    Δ ∣ Γ ⊢ τ₁ ≡ τ₂ ∶ 𝓤 ℓ₁
 → Δ ∣ Γ ∷ τ₁ ⊢ υ₁ ≡ υ₂ ∶ 𝓤 ℓ₂
    -----------------------------------------
 → Δ ∣ Γ ⊢ Σ̶ τ₁ υ₁ ≡ Σ̶ τ₂ υ₂ ∶ 𝓤 (max ℓ₁ ℓ₂)
| pair :
    Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ
 → Δ ∣ Γ ∷ τ ⊢ υ ∶ 𝓤 ℓ'
 → Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ τ
 → Δ ∣ Γ ⊢ b₁ ≡ b₂ ∶ υ [/ a₁ ]
    -----------------------------------------
 → Δ ∣ Γ ⊢ ⸨ a₁ , b₁ ⸩ ≡ ⸨ a₂ , b₂ ⸩ ∶ Σ̶ τ υ
| fst :
    Δ ∣ Γ ⊢ p₁ ≡ p₂ ∶ Σ̶ τ υ
    ---------------------------
 → Δ ∣ Γ ⊢ pr₁ p₁ ≡ pr₁ p₂ ∶ τ
| snd :
    Δ ∣ Γ ⊢ p₁ ≡ p₂ ∶ Σ̶ τ υ
    ---------------------------------------
 → Δ ∣ Γ ⊢ pr₂ p₁ ≡ pr₂ p₂ ∶ υ [/ pr₁ p₁ ]
| fstβ :
    Δ ∣ Γ ⊢ a ∶ τ
 → Δ ∣ Γ ⊢ b ∶ υ [/ a ]
    -----------------------------
 → Δ ∣ Γ ⊢ pr₁ ⸨ a , b ⸩ ≡ a ∶ τ
| sndβ :
    Δ ∣ Γ ⊢ a ∶ τ
 → Δ ∣ Γ ⊢ b ∶ υ [/ a ]
    ------------------------------------
 → Δ ∣ Γ ⊢ pr₂ ⸨ a , b ⸩ ≡ b ∶ υ [/ a ]
| pairη :
    Δ ∣ Γ ⊢ p ∶ Σ̶ τ υ
    -------------------------------------
 → Δ ∣ Γ ⊢ p ≡ ⸨ pr₁ p , pr₂ p ⸩ ∶ Σ̶ τ υ
| id :
    Δ ∣ Γ ⊢ τ₁ ≡ τ₂ ∶ 𝓤 ℓ
 → Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ τ₁
 → Δ ∣ Γ ⊢ b₁ ≡ b₂ ∶ τ₁
    ---------------------------------------
 → Δ ∣ Γ ⊢ Id τ₁ a₁ b₁ ≡ Id τ₂ a₂ b₂ ∶ 𝓤 ℓ
| refl :
    Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ
 → Δ ∣ Γ ⊢ a ∶ τ
    ---------------------------------
 → Δ ∣ Γ ⊢ refl ≡ refl ∶ Id τ a a
| j {a : Tm s n} :
    Δ ∣ Γ ∷ τ ∷ Id ⇡ τ ⇡ a # 0 ⊢ C ∶ 𝓤 ℓ
 → Δ ∣ Γ ⊢ d₁ ≡ d₂ ∶ C [/ a , refl ]
 → Δ ∣ Γ ⊢ p₁ ≡ p₂ ∶ Id τ a b
    ----------------------------------------
 → Δ ∣ Γ ⊢ J d₁ p₁ ≡ J d₂ p₂ ∶ C [/ b , p₁ ]
| jβ :
    Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ
 → Δ ∣ Γ ⊢ a ∶ τ
 → Δ ∣ Γ ∷ τ ∷ Id ⇡ τ ⇡ a # 0 ⊢ C ∶ 𝓤 ℓ'
 → Δ ∣ Γ ⊢ d ∶ C [/ a , refl ]
    ------------------------------------------
 → Δ ∣ Γ ⊢ J d refl ≡ d ∶ C [/ a , refl ]
| mu :
    Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ Δ[c].indexTy
    --------------------------------------
 → Δ ∣ Γ ⊢ μ c a₁ ≡ μ c a₂ ∶ 𝓤 Δ[c].level
| ctor {Δ : Sig s} {Γ : Ctx s n} {c : Fin s} {k : Fin Δ[c].arity} :
    Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy
 → Δ ∣ Γ ⊢ t ≡ t' ∶ Δ[c].body k [/ ƛ (μ c # 0) , j ]
    --------------------------------------------------------------
 → Δ ∣ Γ ⊢ Tm.ctor c k t ≡ Tm.ctor c k t' ∶ μ c j
| elim {Δ : Sig s} {Γ : Ctx s n} {c : Fin s} {e₁ e₂ : Fin Δ[c].arity → Tm s (n + 2)} :
    Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ
 → (∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ e₁ k ≡ e₂ k ∶ Δ[c].methodTy k P)
 → Δ ∣ Γ ⊢ j₁ ≡ j₂ ∶ Δ[c].indexTy
 → Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ μ c j₁
    ---------------------------------------------------------------------------------------
 → Δ ∣ Γ ⊢ Tm.elim c Δ[c].arity e₁ j₁ t₁ ≡ Tm.elim c Δ[c].arity e₂ j₂ t₂ ∶ P [/ j₁ , t₁ ]
| ctorβ {Δ : Sig s} {Γ : Ctx s n} {c : Fin s} {k : Fin Δ[c].arity}
    {e : Fin Δ[c].arity → Tm s (n + 2)} :
    Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ
 → (∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ e k ∶ Δ[c].methodTy k P)
 → Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy
 → Δ ∣ Γ ⊢ u ∶ Δ[c].body k [/ ƛ (μ c # 0) , j ]
    --------------------------------------------------------------------------------------------------------------
 → Δ ∣ Γ ⊢ Tm.elim c Δ[c].arity e j (Tm.ctor c k u) ≡ e k [/ j , Δ[c].up k e j u ] ∶ P [/ j , Tm.ctor c k u ]
| elimη :
    Δ ∣ Γ ⊢ t ∶ μ c j
    -------------------------------------------------------------------------------------------------------------
 → Δ ∣ Γ ⊢ Tm.elim c Δ[c].arity (fun k => Tm.ctor c k (Δ[c].down k # 1 # 0)) j t ≡ t ∶ μ c j

public inductive WfBody (Δ : Sig s) (I : Tm s 0) (ℓ : Nat) :
    Polarity → {m : Nat} → Ctx s m → Tm s (m + 1) → Prop where
| const {p : Polarity} {Γ : Ctx s m} {A : Tm s m} :
    Δ ∣ Γ ⊢ A ∶ 𝓤 ℓ
 → WfBody Δ I ℓ p Γ (A.rename Ren.castSucc)
| recur {Γ : Ctx s m} {a : Tm s m} :
    Δ ∣ Γ ⊢ a ∶ I.ofClosed
 → WfBody Δ I ℓ ⁺ Γ ((# (Fin.last m)) (a.rename Ren.castSucc))
| piDep {p : Polarity} {Γ : Ctx s m} {A : Tm s m} {B : Tm s (m + 2)} :
    Δ ∣ Γ ⊢ A ∶ 𝓤 ℓ
 → WfBody Δ I ℓ p (Γ ∷ A) B
 → WfBody Δ I ℓ p Γ (Π̶ (A.rename Ren.castSucc) B)
| sigmaDep {p : Polarity} {Γ : Ctx s m} {A : Tm s m} {B : Tm s (m + 2)} :
    Δ ∣ Γ ⊢ A ∶ 𝓤 ℓ
 → WfBody Δ I ℓ p (Γ ∷ A) B
 → WfBody Δ I ℓ p Γ (Σ̶ (A.rename Ren.castSucc) B)
| piArr {p : Polarity} {Γ : Ctx s m} {B₁ B₂ : Tm s (m + 1)} :
    WfBody Δ I ℓ p.flip Γ B₁
 → WfBody Δ I ℓ p Γ B₂
 → WfBody Δ I ℓ p Γ (Π̶ B₁ (⇡ B₂))
| sigmaProd {p : Polarity} {Γ : Ctx s m} {B₁ B₂ : Tm s (m + 1)} :
    WfBody Δ I ℓ p Γ B₁
 → WfBody Δ I ℓ p Γ B₂
 → WfBody Δ I ℓ p Γ (Σ̶ B₁ (⇡ B₂))

public inductive WfSig : Sig s → Prop where
| empty :
    ---
    ⊢ ∅
| decl {B : Fin a → Tm s 2} :
    ⊢ Δ → (Δ ∣ ∅ ⊢ I ∶ 𝓤 ℓ)
 → (∀ k, WfBody Δ I ℓ ⁺ (∅ ∷ I) (B k))
    -----------------------------------
 → ⊢ Δ ∷ ⟨ℓ, I, a, B⟩

public inductive WfCtx (Δ : Sig s) : {n : Nat} → Ctx s n → Prop where
| nil : Δ ⊢ ∅
| cons : Δ ⊢ Γ → (Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ) → Δ ⊢ Γ ∷ τ
