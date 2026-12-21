module

public import PositiveTT.Typing.Substitution
public import PositiveTT.Tactic.TcAttr
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

public theorem DefEq.family_typed (Γ : Ctx s n) (c : Fin s) :
    Δ ∣ Γ ∷ Δ[c].indexTy ⊢ μ c # 0 ∶ 𝓤 Δ[c].level :=
  DefEq.mu (by simpa using DefEq.var (.here (τ := Δ[c].indexTy)))

public theorem DefEq.fst_pair (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 ℓ) (ha : Δ ∣ Γ ⊢ a ∶ A) (hb : Δ ∣ Γ ⊢ b ∶ B) :
    Δ ∣ Γ ⊢ pr₁ ⸨ a , b ⸩[ ⇡ B ] ≡ a ∶ A :=
  DefEq.fstβ hB.weaken ha (by simpa [Tm.subst1] using hb)

public theorem DefEq.snd_pair (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 ℓ) (ha : Δ ∣ Γ ⊢ a ∶ A) (hb : Δ ∣ Γ ⊢ b ∶ B) :
    Δ ∣ Γ ⊢ pr₂ ⸨ a , b ⸩[ ⇡ B ] ≡ b ∶ B := by
  simpa [Tm.subst1] using DefEq.sndβ hB.weaken ha (by simpa [Tm.subst1] using hb)

public theorem Tm.weakenUnder2_vars (P : Tm s (n + 2)) : P.weakenUnder2 [/ # 1 , # 0 ] = P := by
  rw [Tm.subst2, Tm.weakenUnder2, Tm.rename_subst]
  conv_rhs => rw [← Tm.subst_id P]
  refine congrArg (fun σ => P.subst σ) (funext fun i => ?_)
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl

public theorem Ren.WellTyped.succ_succ (τ : Tm s n) (υ : Tm s (n + 1)) :
    Ren.WellTyped (Ren.succ.comp Ren.succ) Γ (Γ ∷ τ ∷ υ) := by
  intro x A hl
  simpa [Tm.weaken] using LookupCtx.there (LookupCtx.there hl)

public theorem DefEq.recursor_body_typed {Γ : Ctx s n} {e : Fin Δ[c].arity → Tm s (n + 2)}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ])
      ⊢ e k ∶ Δ[c].methodTy k P) :
    Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0
      ⊢ Tm.elim c Δ[c].arity P.weakenUnder2 (fun k => (e k).weakenUnder2) # 1 # 0 ∶ P := by
  have hr₁ : Ren.WellTyped (Ren.succ.comp Ren.succ).lift (Γ ∷ Δ[c].indexTy)
      (Γ ∷ Δ[c].indexTy ∷ μ c # 0 ∷ Δ[c].indexTy) :=
    Ren.WellTyped.lift_eq (Ren.WellTyped.succ_succ _ _) (by simp [Tm.rename_eq_subst])
  have hr₂ : Ren.WellTyped (Ren.succ.comp Ren.succ).lift.lift (Γ ∷ Δ[c].indexTy ∷ μ c # 0)
      (Γ ∷ Δ[c].indexTy ∷ μ c # 0 ∷ Δ[c].indexTy ∷ μ c # 0) :=
    Ren.WellTyped.lift_eq hr₁ rfl
  have hP' : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ∷ Δ[c].indexTy ∷ μ c # 0
      ⊢ P.weakenUnder2 ∶ 𝓤 ℓ := by
    simpa [Tm.weakenUnder2] using hP.rename hr₂
  have hA : ∀ k, (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]).rename (Ren.succ.comp Ren.succ).lift
      = Δ[c].body k [/ ⇡ (Δ[c].total P.weakenUnder2) , # 0 ] := by
    intro k
    simp [Tm.rename_eq_subst, Subst.ren_lift, Tm.weakenUnder2]
  have he' : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ∷ Δ[c].indexTy
      ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P.weakenUnder2) , # 0 ])
      ⊢ (e k).weakenUnder2 ∶ Δ[c].methodTy k P.weakenUnder2 := by
    intro k
    simpa [Tm.weakenUnder2, Tm.rename_eq_subst, Subst.ren_lift] using
      (he k).rename (Ren.WellTyped.lift_eq hr₁ (hA k))
  have hj : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ # 1 ∶ Δ[c].indexTy := by
    simpa using DefEq.var (.there (.here (τ := Δ[c].indexTy)))
  have h := DefEq.elim hP' he' hj (DefEq.var .here)
  rwa [Tm.weakenUnder2_vars] at h

public theorem DefEq.recursor_typed {Γ : Ctx s n} {e : Fin Δ[c].arity → Tm s (n + 2)}
    (hI : Δ ∣ Γ ⊢ Δ[c].indexTy ∶ 𝓤 ℓI)
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ])
      ⊢ e k ∶ Δ[c].methodTy k P) :
    Δ ∣ Γ ⊢ Δ[c].recursor P e ∶ Π̶ Δ[c].indexTy (Π̶ (μ c # 0) P) := by
  have hμ := DefEq.family_typed (Δ := Δ) Γ c
  exact DefEq.lam (.pi hμ hP) hI (DefEq.lam hP hμ (DefEq.recursor_body_typed hP he))

public theorem DefEq.recursor_app {Γ : Ctx s n} {e : Fin Δ[c].arity → Tm s (n + 2)}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ])
      ⊢ e k ∶ Δ[c].methodTy k P)
    (hi : Δ ∣ Γ ⊢ i ∶ Δ[c].indexTy) (ht : Δ ∣ Γ ⊢ t ∶ μ c i) :
    Δ ∣ Γ ⊢ Δ[c].recursor P e i t ≡ Tm.elim c Δ[c].arity P e i t
      ∶ P [/ i , t ] := by
  have hbody := DefEq.recursor_body_typed hP he
  have hβi := DefEq.lamβ (DefEq.lam hP (DefEq.family_typed Γ c) hbody) hi
  have hθ : Subst.WellTyped Δ (Subst.single i).lift (Γ ∷ Δ[c].indexTy ∷ μ c # 0)
      (Γ ∷ μ c i) :=
    Subst.WellTyped.lift_eq (Subst.WellTyped.single hi) rfl
  have hβt := DefEq.lamβ (hbody.subst hθ) ht
  have happ := DefEq.app hβi ht
  rw [Tm.recursor_body, Tm.subst_lift_subst1] at hβt
  rw [Tm.subst_lift_subst1] at happ
  exact happ.trans hβt

public theorem DefEq.recursor_ctor {Γ : Ctx s n} {e : Fin Δ[c].arity → Tm s (n + 2)}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ])
      ⊢ e k ∶ Δ[c].methodTy k P)
    (hi : Δ ∣ Γ ⊢ i ∶ Δ[c].indexTy)
    (ha : Δ ∣ Γ ⊢ a ∶ Δ[c].body k [/ Δ[c].family , i ]) :
    Δ ∣ Γ ⊢ Δ[c].recursor P e i (Tm.ctor c k i a)
      ≡ e k [/ i , Δ[c].up k P e i a ] ∶ P [/ i , Tm.ctor c k i a ] :=
  (DefEq.recursor_app hP he hi (DefEq.ctor hi ha)).trans (DefEq.ctorβ hP he hi ha)

namespace TC

@[expose] public def Conv (Δ : Sig s) (Γ : Ctx s n) (A B : Tm s n) : Prop :=
  A = B ∨ (∃ ℓ, Δ ∣ Γ ⊢ A ≡ B ∶ 𝓤 ℓ) ∨ ∃ a b, A = 𝓤 a ∧ B = 𝓤 b ∧ a ≤ b

public theorem Conv.of_eq (h : A = B) : Conv Δ Γ A B := .inl h

public theorem Conv.of_defEq (h : Δ ∣ Γ ⊢ A ≡ B ∶ 𝓤 ℓ) : Conv Δ Γ A B := .inr (.inl ⟨ℓ, h⟩)

public theorem Conv.of_le (h : a ≤ b) : Conv Δ Γ (𝓤 a) (𝓤 b) := .inr (.inr ⟨a, b, rfl, rfl, h⟩)

public theorem Conv.cast (e : Conv Δ Γ τ T) (h : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ) : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ T :=
  match e with
  | .inl e => e ▸ h
  | .inr (.inl ⟨_, c⟩) => h.conv c
  | .inr (.inr ⟨_, _, ea, eb, l⟩) => eb ▸ (ea ▸ h).cumul l

public theorem retype (h : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ) (e : Conv Δ Γ τ T) : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ T :=
  e.cast h

public theorem var (h : Γ ∋ x ∶ τ) (e : Conv Δ Γ τ T) : Δ ∣ Γ ⊢ # x ∶ T := e.cast (DefEq.var h)

public theorem univ (e : Conv Δ Γ (𝓤 (ℓ + 1)) T) : Δ ∣ Γ ⊢ 𝓤 ℓ ∶ T := e.cast DefEq.u

public theorem top (e : Conv Δ Γ (𝓤 0) T) : Δ ∣ Γ ⊢ ⊤̶ ∶ T := e.cast DefEq.top

public theorem star (e : Conv Δ Γ ⊤̶ T) : Δ ∣ Γ ⊢ ⋆ ∶ T := e.cast DefEq.star

public theorem pi (h₁ : Δ ∣ Γ ⊢ τ₁ ≡ τ₂ ∶ 𝓤 ℓ₁) (h₂ : Δ ∣ Γ ∷ τ₁ ⊢ υ₁ ≡ υ₂ ∶ 𝓤 ℓ₂)
    (e : Conv Δ Γ (𝓤 (max ℓ₁ ℓ₂)) T) : Δ ∣ Γ ⊢ Π̶ τ₁ υ₁ ≡ Π̶ τ₂ υ₂ ∶ T :=
  e.cast (DefEq.pi h₁ h₂)

public theorem sigma (h₁ : Δ ∣ Γ ⊢ τ₁ ≡ τ₂ ∶ 𝓤 ℓ₁) (h₂ : Δ ∣ Γ ∷ τ₁ ⊢ υ₁ ≡ υ₂ ∶ 𝓤 ℓ₂)
    (e : Conv Δ Γ (𝓤 (max ℓ₁ ℓ₂)) T) : Δ ∣ Γ ⊢ Σ̶ τ₁ υ₁ ≡ Σ̶ τ₂ υ₂ ∶ T :=
  e.cast (DefEq.sigma h₁ h₂)

public theorem id (hτ : Δ ∣ Γ ⊢ τ₁ ≡ τ₂ ∶ 𝓤 ℓ) (ha : Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ τ₁)
    (hb : Δ ∣ Γ ⊢ b₁ ≡ b₂ ∶ τ₁) (e : Conv Δ Γ (𝓤 ℓ) T) : Δ ∣ Γ ⊢ Id τ₁ a₁ b₁ ≡ Id τ₂ a₂ b₂ ∶ T :=
  e.cast (DefEq.id hτ ha hb)

public theorem mu (h : Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ Δ[c].indexTy) (e : Conv Δ Γ (𝓤 Δ[c].level) T) :
    Δ ∣ Γ ⊢ μ c a₁ ≡ μ c a₂ ∶ T :=
  e.cast (DefEq.mu h)

public theorem lam (hτ : Δ ∣ Γ ⊢ τ₁ ≡ τ₂ ∶ 𝓤 ℓ) (ht : Δ ∣ Γ ∷ τ₁ ⊢ t₁ ≡ t₂ ∶ υ)
    (hυ : Δ ∣ Γ ∷ τ₁ ⊢ υ ∶ 𝓤 ℓ') (e : Conv Δ Γ (Π̶ τ₁ υ) T) : Δ ∣ Γ ⊢ ƛ τ₁ t₁ ≡ ƛ τ₂ t₂ ∶ T :=
  e.cast (DefEq.lam hυ hτ ht)

public theorem app (hf : Δ ∣ Γ ⊢ f₁ ≡ f₂ ∶ Π̶ τ υ) (ha : Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ τ)
    (e : Conv Δ Γ (υ [/ a₁ ]) T) : Δ ∣ Γ ⊢ f₁ a₁ ≡ f₂ a₂ ∶ T :=
  e.cast (DefEq.app hf ha)

public theorem pair (ha : Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ τ) (hτ : Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ)
    (hυ : Δ ∣ Γ ∷ τ ⊢ υ₁ ≡ υ₂ ∶ 𝓤 ℓ') (hb : Δ ∣ Γ ⊢ b₁ ≡ b₂ ∶ υ₁ [/ a₁ ])
    (e : Conv Δ Γ (Σ̶ τ υ₁) T) : Δ ∣ Γ ⊢ ⸨ a₁ , b₁ ⸩[ υ₁ ] ≡ ⸨ a₂ , b₂ ⸩[ υ₂ ] ∶ T :=
  e.cast (DefEq.pair hτ hυ ha hb)

public theorem fst (hp : Δ ∣ Γ ⊢ p₁ ≡ p₂ ∶ Σ̶ τ υ) (e : Conv Δ Γ τ T) :
    Δ ∣ Γ ⊢ pr₁ p₁ ≡ pr₁ p₂ ∶ T :=
  e.cast (DefEq.fst hp)

public theorem snd (hp : Δ ∣ Γ ⊢ p₁ ≡ p₂ ∶ Σ̶ τ υ) (e : Conv Δ Γ (υ [/ pr₁ p₁ ]) T) :
    Δ ∣ Γ ⊢ pr₂ p₁ ≡ pr₂ p₂ ∶ T :=
  e.cast (DefEq.snd hp)

public theorem idIntro (hτ : Δ ∣ Γ ⊢ τ₁ ≡ τ₂ ∶ 𝓤 ℓ) (ha : Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ τ₁)
    (e : Conv Δ Γ (Id τ₁ a₁ a₁) T) : Δ ∣ Γ ⊢ Tm.refl τ₁ a₁ ≡ Tm.refl τ₂ a₂ ∶ T :=
  e.cast (DefEq.refl hτ ha)

public theorem idElim {a : Tm s n} (hp : Δ ∣ Γ ⊢ p₁ ≡ p₂ ∶ Id τ a b)
    (hC : Δ ∣ Γ ∷ τ ∷ Id ⇡ τ ⇡ a # 0 ⊢ C₁ ≡ C₂ ∶ 𝓤 ℓ)
    (hd : Δ ∣ Γ ⊢ d₁ ≡ d₂ ∶ C₁ [/ a , Tm.refl τ a ]) (e : Conv Δ Γ (C₁ [/ b , p₁ ]) T) :
    Δ ∣ Γ ⊢ J C₁ d₁ p₁ ≡ J C₂ d₂ p₂ ∶ T :=
  e.cast (DefEq.j hC hd hp)

public theorem topElim (ht : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ ⊤̶) (hC : Δ ∣ Γ ∷ ⊤̶ ⊢ C₁ ≡ C₂ ∶ 𝓤 ℓ)
    (hd : Δ ∣ Γ ⊢ d₁ ≡ d₂ ∶ C₁ [/ ⋆ ]) (e : Conv Δ Γ (C₁ [/ t₁ ]) T) :
    Δ ∣ Γ ⊢ Tm.topElim C₁ d₁ t₁ ≡ Tm.topElim C₂ d₂ t₂ ∶ T :=
  e.cast (DefEq.topElim hC hd ht)

public theorem ctor (hk : k < Δ[c].arity) (hj : Δ ∣ Γ ⊢ j ≡ j' ∶ Δ[c].indexTy)
    (ht : Δ ∣ Γ ⊢ t ≡ t' ∶ Δ[c].body ⟨k, hk⟩ [/ Δ[c].family , j ]) (e : Conv Δ Γ (μ c j) T) :
    Δ ∣ Γ ⊢ Tm.ctor c k j t ≡ Tm.ctor c k j' t' ∶ T :=
  e.cast (DefEq.ctor (k := ⟨k, hk⟩) hj ht)

public theorem elim {Γ : Ctx s n} {e₁ e₂ : Fin Δ[c].arity → Tm s (n + 2)}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P₁ ≡ P₂ ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P₁) , # 0 ])
      ⊢ e₁ k ≡ e₂ k ∶ Δ[c].methodTy k P₁)
    (hj : Δ ∣ Γ ⊢ j₁ ≡ j₂ ∶ Δ[c].indexTy) (ht : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ μ c j₁)
    (e : Conv Δ Γ (P₁ [/ j₁ , t₁ ]) T) :
    Δ ∣ Γ ⊢ Tm.elim c Δ[c].arity P₁ e₁ j₁ t₁ ≡ Tm.elim c Δ[c].arity P₂ e₂ j₂ t₂ ∶ T :=
  e.cast (DefEq.elim hP he hj ht)

public theorem recursor {Γ : Ctx s n} {e : Fin Δ[c].arity → Tm s (n + 2)}
    (hI : Δ ∣ Γ ⊢ Δ[c].indexTy ∶ 𝓤 ℓI) (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ])
      ⊢ e k ∶ Δ[c].methodTy k P)
    (e' : Conv Δ Γ (Π̶ Δ[c].indexTy (Π̶ (μ c # 0) P)) T) : Δ ∣ Γ ⊢ Δ[c].recursor P e ∶ T :=
  e'.cast (DefEq.recursor_typed hI hP he)

public theorem weaken (h : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ) (e : Conv Δ (Γ ∷ υ) (⇡ τ) T) :
    Δ ∣ Γ ∷ υ ⊢ ⇡ t₁ ≡ ⇡ t₂ ∶ T :=
  e.cast (DefEq.weaken h)

public theorem rename (hr : Ren.WellTyped r Γ Γ') (h : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ)
    (e : Conv Δ Γ' (τ.rename r) T) : Δ ∣ Γ' ⊢ t₁.rename r ≡ t₂.rename r ∶ T :=
  e.cast (DefEq.rename h hr)

public theorem family (hI : Δ ∣ Γ ⊢ Δ[c].indexTy ∶ 𝓤 ℓ)
    (e : Conv Δ Γ (Π̶ Δ[c].indexTy (𝓤 Δ[c].level)) T) : Δ ∣ Γ ⊢ Δ[c].family ∶ T :=
  e.cast (DefEq.lam DefEq.u hI (DefEq.family_typed Γ c))

public theorem total (hI : Δ ∣ Γ ⊢ Δ[c].indexTy ∶ 𝓤 ℓ)
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ')
    (e : Conv Δ Γ (Π̶ Δ[c].indexTy (𝓤 (max Δ[c].level ℓ'))) T) : Δ ∣ Γ ⊢ Δ[c].total P ∶ T :=
  e.cast (DefEq.lam DefEq.u hI (DefEq.sigma (DefEq.family_typed Γ c) hP))

public theorem motive (hI : Δ ∣ Γ ⊢ Δ[c].indexTy ∶ 𝓤 ℓ)
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ')
    (e : Conv Δ Γ (Π̶ Δ[c].indexTy (Π̶ (μ c # 0) (𝓤 ℓ'))) T) : Δ ∣ Γ ⊢ Δ[c].motive P ∶ T :=
  e.cast (DefEq.lam (DefEq.pi (DefEq.family_typed Γ c) DefEq.u) hI
    (DefEq.lam DefEq.u (DefEq.family_typed Γ c) hP))

public theorem familyβ (hi : Δ ∣ Γ ⊢ i ∶ Δ[c].indexTy) (e : Conv Δ Γ (𝓤 Δ[c].level) T)
    (h : Δ ∣ Γ ⊢ μ c i ≡ t ∶ T) : Δ ∣ Γ ⊢ Δ[c].family i ≡ t ∶ T := by
  refine (e.cast ?_).trans h
  simpa [Decl.family, Tm.subst1] using DefEq.lamβ (DefEq.family_typed Γ c) hi

public theorem totalβ (hi : Δ ∣ Γ ⊢ i ∶ Δ[c].indexTy)
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ')
    (e : Conv Δ Γ (𝓤 (max Δ[c].level ℓ')) T)
    (h : Δ ∣ Γ ⊢ (Σ̶ (μ c # 0) P) [/ i ] ≡ t ∶ T) : Δ ∣ Γ ⊢ Δ[c].total P i ≡ t ∶ T := by
  refine (e.cast ?_).trans h
  simpa [Decl.total, Tm.subst1] using DefEq.lamβ (DefEq.sigma (DefEq.family_typed Γ c) hP) hi

public theorem motiveβ (hi : Δ ∣ Γ ⊢ i ∶ Δ[c].indexTy) (hx : Δ ∣ Γ ⊢ x ∶ μ c i)
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ') (e : Conv Δ Γ (𝓤 ℓ') T)
    (h : Δ ∣ Γ ⊢ P [/ i , x ] ≡ t ∶ T) : Δ ∣ Γ ⊢ Δ[c].motive P i x ≡ t ∶ T := by
  have hl := DefEq.lam DefEq.u (DefEq.family_typed Γ c) hP
  have h₁ := DefEq.lamβ hl hi
  have h₂ := DefEq.app h₁ hx
  have hθ : Subst.WellTyped Δ (Subst.single i).lift (Γ ∷ Δ[c].indexTy ∷ μ c # 0) (Γ ∷ μ c i) :=
    Subst.WellTyped.lift_eq (Subst.WellTyped.single hi) rfl
  have h₃ := DefEq.lamβ (hP.subst hθ) hx
  rw [Tm.subst_lift_subst1] at h₃
  refine (e.cast ?_).trans h
  simpa [Decl.motive, Tm.subst2, Tm.subst1, Subst.double, Subst.single] using h₂.trans h₃

public theorem lamβ (hm : Δ ∣ Γ ⊢ m ∶ τ) (hb : Δ ∣ Γ ∷ τ ⊢ b ∶ B) (e : Conv Δ Γ (B [/ m ]) T)
    (h : Δ ∣ Γ ⊢ b [/ m ] ≡ t ∶ T) : Δ ∣ Γ ⊢ (ƛ τ b) m ≡ t ∶ T :=
  (e.cast (DefEq.lamβ hb hm)).trans h

public theorem fstβ (ha : Δ ∣ Γ ⊢ a ∶ τ) (hυ : Δ ∣ Γ ∷ τ ⊢ υ ∶ 𝓤 ℓ) (hb : Δ ∣ Γ ⊢ b ∶ υ [/ a ])
    (e : Conv Δ Γ τ T) (h : Δ ∣ Γ ⊢ a ≡ t ∶ T) : Δ ∣ Γ ⊢ pr₁ ⸨ a , b ⸩[ υ ] ≡ t ∶ T :=
  (e.cast (DefEq.fstβ hυ ha hb)).trans h

public theorem sndβ (ha : Δ ∣ Γ ⊢ a ∶ τ) (hυ : Δ ∣ Γ ∷ τ ⊢ υ ∶ 𝓤 ℓ) (hb : Δ ∣ Γ ⊢ b ∶ υ [/ a ])
    (e : Conv Δ Γ (υ [/ a ]) T) (h : Δ ∣ Γ ⊢ b ≡ t ∶ T) : Δ ∣ Γ ⊢ pr₂ ⸨ a , b ⸩[ υ ] ≡ t ∶ T :=
  (e.cast (DefEq.sndβ hυ ha hb)).trans h

public theorem idElimβ (hτ : Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ) (ha : Δ ∣ Γ ⊢ a ∶ τ)
    (hC : Δ ∣ Γ ∷ τ ∷ Id ⇡ τ ⇡ a # 0 ⊢ C ∶ 𝓤 ℓ') (hd : Δ ∣ Γ ⊢ d ∶ C [/ a , Tm.refl τ a ])
    (e : Conv Δ Γ (C [/ a , Tm.refl τ a ]) T) (h : Δ ∣ Γ ⊢ d ≡ t ∶ T) :
    Δ ∣ Γ ⊢ J C d (Tm.refl τ a) ≡ t ∶ T :=
  (e.cast (DefEq.jβ hτ ha hC hd)).trans h

public theorem topβ (hC : Δ ∣ Γ ∷ ⊤̶ ⊢ C ∶ 𝓤 ℓ) (hd : Δ ∣ Γ ⊢ d ∶ C [/ ⋆ ])
    (e : Conv Δ Γ (C [/ ⋆ ]) T) (h : Δ ∣ Γ ⊢ d ≡ t ∶ T) : Δ ∣ Γ ⊢ Tm.topElim C d ⋆ ≡ t ∶ T :=
  (e.cast (DefEq.topβ hC hd)).trans h

public theorem elimβ {Γ : Ctx s n} {e : Fin Δ[c].arity → Tm s (n + 2)} (hk : k < Δ[c].arity)
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ])
      ⊢ e k ∶ Δ[c].methodTy k P)
    (hj : Δ ∣ Γ ⊢ j ≡ j' ∶ Δ[c].indexTy) (hu : Δ ∣ Γ ⊢ u ∶ Δ[c].body ⟨k, hk⟩ [/ Δ[c].family , j ])
    (e' : Conv Δ Γ (P [/ j , Tm.ctor c k j u ]) T)
    (h : Δ ∣ Γ ⊢ e ⟨k, hk⟩ [/ j , Δ[c].up ⟨k, hk⟩ P e j u ] ≡ t ∶ T) :
    Δ ∣ Γ ⊢ Tm.elim c Δ[c].arity P e j (Tm.ctor c k j' u) ≡ t ∶ T := by
  have hc := DefEq.ctor (k := ⟨k, hk⟩) hj hu
  have hP' := hP
  have h₁ := DefEq.elim hP' (fun k => he k) hj.wf_left hc
  exact (e'.cast (h₁.symm.trans (DefEq.ctorβ (k := ⟨k, hk⟩) hP he hj.wf_left hu))).trans h

public theorem recursorβ {Γ : Ctx s n} {e : Fin Δ[c].arity → Tm s (n + 2)}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ])
      ⊢ e k ∶ Δ[c].methodTy k P)
    (hi : Δ ∣ Γ ⊢ i ∶ Δ[c].indexTy) (ht : Δ ∣ Γ ⊢ t ∶ μ c i) (e' : Conv Δ Γ (P [/ i , t ]) T)
    (h : Δ ∣ Γ ⊢ Tm.elim c Δ[c].arity P e i t ≡ r ∶ T) : Δ ∣ Γ ⊢ Δ[c].recursor P e i t ≡ r ∶ T :=
  (e'.cast (DefEq.recursor_app hP he hi ht)).trans h

public theorem app_step (hf : Δ ∣ Γ ⊢ f ≡ f' ∶ Π̶ τ υ) (ha : Δ ∣ Γ ⊢ a ∶ τ)
    (e : Conv Δ Γ (υ [/ a ]) T) (h : Δ ∣ Γ ⊢ f' a ≡ t ∶ T) : Δ ∣ Γ ⊢ f a ≡ t ∶ T :=
  (e.cast (DefEq.app hf ha)).trans h

public theorem fst_step (hp : Δ ∣ Γ ⊢ p ≡ p' ∶ Σ̶ τ υ) (e : Conv Δ Γ τ T)
    (h : Δ ∣ Γ ⊢ pr₁ p' ≡ t ∶ T) : Δ ∣ Γ ⊢ pr₁ p ≡ t ∶ T :=
  (e.cast (DefEq.fst hp)).trans h

public theorem snd_step (hp : Δ ∣ Γ ⊢ p ≡ p' ∶ Σ̶ τ υ) (e : Conv Δ Γ (υ [/ pr₁ p ]) T)
    (h : Δ ∣ Γ ⊢ pr₂ p' ≡ t ∶ T) : Δ ∣ Γ ⊢ pr₂ p ≡ t ∶ T :=
  (e.cast (DefEq.snd hp)).trans h

public theorem idElim_step {a : Tm s n} (hp : Δ ∣ Γ ⊢ p ≡ p' ∶ Id τ a b)
    (hC : Δ ∣ Γ ∷ τ ∷ Id ⇡ τ ⇡ a # 0 ⊢ C ∶ 𝓤 ℓ) (hd : Δ ∣ Γ ⊢ d ∶ C [/ a , Tm.refl τ a ])
    (e : Conv Δ Γ (C [/ b , p ]) T) (h : Δ ∣ Γ ⊢ J C d p' ≡ t ∶ T) : Δ ∣ Γ ⊢ J C d p ≡ t ∶ T :=
  (e.cast (DefEq.j hC hd hp)).trans h

public theorem topElim_step (ht : Δ ∣ Γ ⊢ t ≡ t' ∶ ⊤̶) (hC : Δ ∣ Γ ∷ ⊤̶ ⊢ C ∶ 𝓤 ℓ)
    (hd : Δ ∣ Γ ⊢ d ∶ C [/ ⋆ ]) (e : Conv Δ Γ (C [/ t ]) T)
    (h : Δ ∣ Γ ⊢ Tm.topElim C d t' ≡ r ∶ T) : Δ ∣ Γ ⊢ Tm.topElim C d t ≡ r ∶ T :=
  (e.cast (DefEq.topElim hC hd ht)).trans h

public theorem elim_step {Γ : Ctx s n} {e : Fin Δ[c].arity → Tm s (n + 2)}
    (ht : Δ ∣ Γ ⊢ t ≡ t' ∶ μ c j) (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ])
      ⊢ e k ∶ Δ[c].methodTy k P)
    (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy) (e' : Conv Δ Γ (P [/ j , t ]) T)
    (h : Δ ∣ Γ ⊢ Tm.elim c Δ[c].arity P e j t' ≡ r ∶ T) :
    Δ ∣ Γ ⊢ Tm.elim c Δ[c].arity P e j t ≡ r ∶ T :=
  (e'.cast (DefEq.elim hP he hj ht)).trans h

public theorem reduceType (e : Δ ∣ Γ ⊢ T ≡ T' ∶ 𝓤 ℓ) (h : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ T') :
    Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ T :=
  h.conv e.symm

public theorem ctxReduce (hτ : Δ ∣ Γ ⊢ τ ≡ τ' ∶ 𝓤 ℓ) (h : Δ ∣ Γ ∷ τ' ⊢ t₁ ≡ t₂ ∶ T) :
    Δ ∣ Γ ∷ τ ⊢ t₁ ≡ t₂ ∶ T :=
  DefEq.ctx_conv h hτ

public theorem compute (h : Δ ∣ Γ ⊢ t₁ ≡ s ∶ τ) (e : Conv Δ Γ τ T) (h' : Δ ∣ Γ ⊢ s ≡ t₂ ∶ T) :
    Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ T :=
  (e.cast h).trans h'

public theorem left (h : Δ ∣ Γ ⊢ t ≡ s ∶ τ) (e : Conv Δ Γ τ T) : Δ ∣ Γ ⊢ t ∶ T :=
  e.cast h.wf_left

public theorem right (h : Δ ∣ Γ ⊢ s ≡ t ∶ τ) (e : Conv Δ Γ τ T) : Δ ∣ Γ ⊢ t ∶ T :=
  e.cast h.wf_right

public theorem eta (hf : Δ ∣ Γ ⊢ f ∶ Π̶ τ υ) (hτ : Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ) (hυ : Δ ∣ Γ ∷ τ ⊢ υ ∶ 𝓤 ℓ')
    (h : Δ ∣ Γ ∷ τ ⊢ t ≡ ⇡ f # 0 ∶ υ) (e : Conv Δ Γ (Π̶ τ υ) T) : Δ ∣ Γ ⊢ ƛ τ t ≡ f ∶ T :=
  e.cast ((DefEq.lam hυ hτ h).trans (DefEq.lamη hf).symm)

public theorem top_eta (h₁ : Δ ∣ Γ ⊢ t₁ ∶ ⊤̶) (h₂ : Δ ∣ Γ ⊢ t₂ ∶ ⊤̶) (e : Conv Δ Γ ⊤̶ T) :
    Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ T :=
  e.cast ((DefEq.topη h₁).trans (DefEq.topη h₂).symm)

public theorem pair_eta (hp : Δ ∣ Γ ⊢ p ∶ Σ̶ τ υ) (h : Δ ∣ Γ ⊢ ⸨ pr₁ p , pr₂ p ⸩[ υ ] ≡ q ∶ Σ̶ τ υ)
    (e : Conv Δ Γ (Σ̶ τ υ) T) : Δ ∣ Γ ⊢ p ≡ q ∶ T :=
  e.cast ((DefEq.pairη hp).trans h)

public theorem ren_succ : Ren.WellTyped Ren.succ Γ (Γ ∷ υ) := fun h => LookupCtx.there h

public theorem ren_comp (h₁ : Ren.WellTyped r₁ Γ Γ') (h₂ : Ren.WellTyped r₂ Γ' Γ'') :
    Ren.WellTyped (r₁.comp r₂) Γ Γ'' := fun h => by
  simpa [Tm.rename_rename] using h₂ (h₁ h)

@[tc_subst] public theorem rename_succ (t : Tm s n) : t.rename Ren.succ = ⇡ t := rfl

@[tc_subst] public theorem rename_comp_succ (t : Tm s n) (r : Ren n m) :
    t.rename (r.comp Ren.succ) = ⇡ (t.rename r) :=
  (Tm.rename_rename t r Ren.succ).symm

end TC
