module

public import PositiveTT.Typing.Substitution
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

namespace TC

@[expose] public def Conv (Δ : Sig s) (Γ : Ctx s n) (A B : Tm s n) : Prop :=
  A = B ∨ ∃ ℓ, Δ ∣ Γ ⊢ A ≡ B ∶ 𝓤 ℓ

public theorem Conv.cast (e : Conv Δ Γ τ T) (h : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ) : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ T :=
  match e with
  | .inl e => e ▸ h
  | .inr ⟨_, c⟩ => h.conv c

public theorem var (h : Γ ∋ x ∶ τ) (e : Conv Δ Γ τ T) : Δ ∣ Γ ⊢ # x ∶ T := e.cast (DefEq.var h)

public theorem conv_red (e : Δ ∣ Γ ⊢ T ≡ T' ∶ 𝓤 ℓ) (h : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ T') :
    Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ T :=
  DefEq.conv h e.symm

public theorem u (l : ℓ + 1 ≤ ℓ') : Δ ∣ Γ ⊢ 𝓤 ℓ ∶ 𝓤 ℓ' := DefEq.cumul DefEq.u l

public theorem top : Δ ∣ Γ ⊢ ⊤̶ ∶ 𝓤 ℓ := DefEq.cumul DefEq.top (Nat.zero_le _)

public theorem pi (h₁ : Δ ∣ Γ ⊢ τ₁ ≡ τ₂ ∶ 𝓤 ℓ₁) (h₂ : Δ ∣ Γ ∷ τ₁ ⊢ υ₁ ≡ υ₂ ∶ 𝓤 ℓ₂) (l₁ : ℓ₁ ≤ ℓ)
    (l₂ : ℓ₂ ≤ ℓ) : Δ ∣ Γ ⊢ Π̶ τ₁ υ₁ ≡ Π̶ τ₂ υ₂ ∶ 𝓤 ℓ :=
  DefEq.cumul (DefEq.pi h₁ h₂) (Nat.max_le.2 ⟨l₁, l₂⟩)

public theorem sigma (h₁ : Δ ∣ Γ ⊢ τ₁ ≡ τ₂ ∶ 𝓤 ℓ₁) (h₂ : Δ ∣ Γ ∷ τ₁ ⊢ υ₁ ≡ υ₂ ∶ 𝓤 ℓ₂)
    (l₁ : ℓ₁ ≤ ℓ) (l₂ : ℓ₂ ≤ ℓ) : Δ ∣ Γ ⊢ Σ̶ τ₁ υ₁ ≡ Σ̶ τ₂ υ₂ ∶ 𝓤 ℓ :=
  DefEq.cumul (DefEq.sigma h₁ h₂) (Nat.max_le.2 ⟨l₁, l₂⟩)

public theorem id (hτ : Δ ∣ Γ ⊢ τ₁ ≡ τ₂ ∶ 𝓤 ℓ₁) (ha : Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ τ₁)
    (hb : Δ ∣ Γ ⊢ b₁ ≡ b₂ ∶ τ₁) (l : ℓ₁ ≤ ℓ) : Δ ∣ Γ ⊢ Id τ₁ a₁ b₁ ≡ Id τ₂ a₂ b₂ ∶ 𝓤 ℓ :=
  DefEq.cumul (DefEq.id hτ ha hb) l

public theorem mu (h : Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ Δ[c].indexTy) (l : Δ[c].level ≤ ℓ) :
    Δ ∣ Γ ⊢ μ c a₁ ≡ μ c a₂ ∶ 𝓤 ℓ :=
  DefEq.cumul (DefEq.mu h) l

public theorem lam (hτ : Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ) (ht : Δ ∣ Γ ∷ τ ⊢ t₁ ≡ t₂ ∶ υ)
    (hυ : Δ ∣ Γ ∷ τ ⊢ υ ∶ 𝓤 ℓ') : Δ ∣ Γ ⊢ ƛ t₁ ≡ ƛ t₂ ∶ Π̶ τ υ :=
  DefEq.lam hυ hτ ht

public theorem app (hf : Δ ∣ Γ ⊢ f₁ ≡ f₂ ∶ Π̶ τ υ) (ha : Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ τ)
    (e : Conv Δ Γ (υ [/ a₁ ]) T) : Δ ∣ Γ ⊢ f₁ a₁ ≡ f₂ a₂ ∶ T :=
  e.cast (DefEq.app hf ha)

public theorem pair (hτ : Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ) (hυ : Δ ∣ Γ ∷ τ ⊢ υ ∶ 𝓤 ℓ') (ha : Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ τ)
    (hb : Δ ∣ Γ ⊢ b₁ ≡ b₂ ∶ υ [/ a₁ ]) : Δ ∣ Γ ⊢ ⸨ a₁ , b₁ ⸩ ≡ ⸨ a₂ , b₂ ⸩ ∶ Σ̶ τ υ :=
  DefEq.pair hτ hυ ha hb

public theorem pair_nd (ha : Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ τ) (hb : Δ ∣ Γ ⊢ b₁ ≡ b₂ ∶ B)
    (hτ : Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ) (hB : Δ ∣ Γ ⊢ B ∶ 𝓤 ℓ') :
    Δ ∣ Γ ⊢ ⸨ a₁ , b₁ ⸩ ≡ ⸨ a₂ , b₂ ⸩ ∶ Σ̶ τ ⇡ B :=
  DefEq.pair hτ hB.weaken ha (by simpa [Tm.subst1] using hb)

public theorem fst (hp : Δ ∣ Γ ⊢ p₁ ≡ p₂ ∶ Σ̶ τ υ) (e : Conv Δ Γ τ T) :
    Δ ∣ Γ ⊢ pr₁ p₁ ≡ pr₁ p₂ ∶ T :=
  e.cast (DefEq.fst hp)

public theorem snd (hp : Δ ∣ Γ ⊢ p₁ ≡ p₂ ∶ Σ̶ τ υ) (e : Conv Δ Γ (υ [/ pr₁ p₁ ]) T) :
    Δ ∣ Γ ⊢ pr₂ p₁ ≡ pr₂ p₂ ∶ T :=
  e.cast (DefEq.snd hp)

public theorem weaken (h : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ) (e : Conv Δ (Γ ∷ υ) (⇡ τ) T) :
    Δ ∣ Γ ∷ υ ⊢ ⇡ t₁ ≡ ⇡ t₂ ∶ T :=
  e.cast (DefEq.weaken h)

public theorem rename (hr : Ren.WellTyped r Γ Γ') (h : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ)
    (e : Conv Δ Γ' (τ.rename r) T) : Δ ∣ Γ' ⊢ t₁.rename r ≡ t₂.rename r ∶ T :=
  e.cast (DefEq.rename h hr)

public theorem ctor (hk : k < Δ[c].arity) (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy)
    (ht : Δ ∣ Γ ⊢ t ≡ t' ∶ Δ[c].body ⟨k, hk⟩ [/ ƛ (μ c # 0) , j ]) :
    Δ ∣ Γ ⊢ Tm.ctor c k t ≡ Tm.ctor c k t' ∶ μ c j :=
  DefEq.ctor (k := ⟨k, hk⟩) hj ht

public theorem wf_decl {B : Fin a → Tm s 2} (hΔ : ⊢ Δ) (hI : Δ ∣ ∅ ⊢ I ∶ 𝓤 ℓ)
    (hB : ∀ k, Δ ∣ ∅ ∷ Π̶ I (𝓤 ℓ) ∷ ⇡ I ⊢ B k ∶ 𝓤 ℓ) (hpos : ∀ k, (B k).VarPositive 1) :
    ⊢ (Δ ∷ ⟨ℓ, I, a, B⟩) :=
  WfSig.decl hΔ le_rfl hI hB (fun _ => le_rfl) hpos

public theorem fstβ (ha : Δ ∣ Γ ⊢ a ∶ T) (hb : Δ ∣ Γ ⊢ b ∶ B) (h : Δ ∣ Γ ⊢ a ≡ t ∶ T) :
    Δ ∣ Γ ⊢ pr₁ ⸨ a , b ⸩ ≡ t ∶ T := by
  refine DefEq.trans ?_ h
  simpa using DefEq.fstβ (υ := ⇡ B) ha (by simpa using hb)

public theorem sndβ (ha : Δ ∣ Γ ⊢ a ∶ A) (hb : Δ ∣ Γ ⊢ b ∶ T) (h : Δ ∣ Γ ⊢ b ≡ t ∶ T) :
    Δ ∣ Γ ⊢ pr₂ ⸨ a , b ⸩ ≡ t ∶ T := by
  refine DefEq.trans ?_ h
  simpa using DefEq.sndβ (υ := ⇡ T) ha (by simpa using hb)

public theorem lamβ (hm : Δ ∣ Γ ⊢ m ∶ τ) (hb : Δ ∣ Γ ∷ τ ⊢ b ∶ B) (e : Conv Δ Γ (B [/ m ]) T)
    (h : Δ ∣ Γ ⊢ b [/ m ] ≡ t ∶ T) : Δ ∣ Γ ⊢ (ƛ b) m ≡ t ∶ T :=
  (e.cast (DefEq.lamβ hb hm)).trans h

public theorem lamβ_check (hm : Δ ∣ Γ ⊢ m ∶ τ) (hb : Δ ∣ Γ ∷ τ ⊢ b ∶ ⇡ T)
    (h : Δ ∣ Γ ⊢ b [/ m ] ≡ t ∶ T) : Δ ∣ Γ ⊢ (ƛ b) m ≡ t ∶ T := by
  refine DefEq.trans ?_ h
  simpa [Tm.subst1] using DefEq.lamβ hb hm

public theorem top_eta (h₁ : Δ ∣ Γ ⊢ t₁ ∶ ⊤̶) (h₂ : Δ ∣ Γ ⊢ t₂ ∶ ⊤̶) : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ ⊤̶ :=
  (DefEq.topη h₁).trans (DefEq.topη h₂).symm

public theorem refl_conv (hτ : Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ) (ha : Δ ∣ Γ ⊢ a ∶ τ) (e : Δ ∣ Γ ⊢ a ≡ b ∶ τ) :
    Δ ∣ Γ ⊢ refl ≡ refl ∶ Id τ a b :=
  DefEq.conv (DefEq.refl hτ ha) (DefEq.id hτ ha e)

public theorem head_step (hf : Δ ∣ Γ ⊢ f ≡ f' ∶ Π̶ τ υ) (ha : Δ ∣ Γ ⊢ a ∶ τ)
    (e : Conv Δ Γ (υ [/ a ]) T) (h : Δ ∣ Γ ⊢ f' a ≡ t ∶ T) : Δ ∣ Γ ⊢ f a ≡ t ∶ T :=
  (e.cast (DefEq.app hf ha)).trans h

public theorem familyβ (ha : Δ ∣ Γ ⊢ a ∶ Δ[c].indexTy) (l : Δ[c].level ≤ ℓ)
    (h : Δ ∣ Γ ⊢ μ c a ≡ t ∶ 𝓤 ℓ) : Δ ∣ Γ ⊢ (ƛ (μ c # 0)) a ≡ t ∶ 𝓤 ℓ :=
  (DefEq.cumul (DefEq.lamβ (DefEq.mu (by simpa using DefEq.var (.here (τ := Δ[c].indexTy)))) ha) l).trans h

public theorem fst_step (hp : Δ ∣ Γ ⊢ p ≡ p' ∶ Σ̶ τ υ) (e : Conv Δ Γ τ T)
    (h : Δ ∣ Γ ⊢ pr₁ p' ≡ t ∶ T) : Δ ∣ Γ ⊢ pr₁ p ≡ t ∶ T :=
  (e.cast (DefEq.fst hp)).trans h

public theorem snd_step (hp : Δ ∣ Γ ⊢ p ≡ p' ∶ Σ̶ τ υ) (e : Conv Δ Γ (υ [/ pr₁ p ]) T)
    (h : Δ ∣ Γ ⊢ pr₂ p' ≡ t ∶ T) : Δ ∣ Γ ⊢ pr₂ p ≡ t ∶ T :=
  (e.cast (DefEq.snd hp)).trans h

public theorem compute (h : Δ ∣ Γ ⊢ t₁ ≡ s ∶ τ) (e : Conv Δ Γ τ T) (h' : Δ ∣ Γ ⊢ s ≡ t₂ ∶ T) :
    Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ T :=
  (e.cast h).trans h'

public theorem cast (h : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ) (e : τ = T) : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ T := e ▸ h

public theorem result (h : Δ ∣ Γ ⊢ s ≡ t ∶ τ) (e : Conv Δ Γ τ T) : Δ ∣ Γ ⊢ t ≡ t ∶ T :=
  e.cast h.symm.wf_left

public theorem contract (h : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ T) : Δ ∣ Γ ⊢ t₁ ∶ T := h.wf_left

public theorem eta (hτ : Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ) (hυ : Δ ∣ Γ ∷ τ ⊢ υ ∶ 𝓤 ℓ') (hf : Δ ∣ Γ ⊢ f ∶ Π̶ τ υ)
    (h : Δ ∣ Γ ∷ τ ⊢ t ≡ ⇡ f # 0 ∶ υ) : Δ ∣ Γ ⊢ ƛ t ≡ f ∶ Π̶ τ υ :=
  (DefEq.lam hυ hτ h).trans (DefEq.lamη hf).symm

public theorem ren_succ : Ren.WellTyped Ren.succ Γ (Γ ∷ υ) := fun h => LookupCtx.there h

public theorem ren_comp (h₁ : Ren.WellTyped r₁ Γ Γ') (h₂ : Ren.WellTyped r₂ Γ' Γ'') :
    Ren.WellTyped (r₁.comp r₂) Γ Γ'' := fun h => by
  simpa [Tm.rename_rename] using h₂ (h₁ h)

public theorem rename_succ (t : Tm s n) : t.rename Ren.succ = ⇡ t := rfl

public theorem rename_comp_succ (t : Tm s n) (r : Ren n m) :
    t.rename (r.comp Ren.succ) = ⇡ (t.rename r) :=
  (Tm.rename_rename t r Ren.succ).symm

end TC

public theorem DefEq.family_typed (Γ : Ctx s n) (c : Fin s) :
    Δ ∣ Γ ∷ Δ[c].indexTy ⊢ μ c # 0 ∶ 𝓤 Δ[c].level :=
  DefEq.mu (by simpa using DefEq.var (.here (τ := Δ[c].indexTy)))

public theorem DefEq.fst_pair (ha : Δ ∣ Γ ⊢ a ∶ A) (hb : Δ ∣ Γ ⊢ b ∶ B) :
    Δ ∣ Γ ⊢ pr₁ ⸨ a , b ⸩ ≡ a ∶ A := by
  simpa using DefEq.fstβ (υ := ⇡ B) ha (by simpa using hb)

public theorem DefEq.snd_pair (ha : Δ ∣ Γ ⊢ a ∶ A) (hb : Δ ∣ Γ ⊢ b ∶ B) :
    Δ ∣ Γ ⊢ pr₂ ⸨ a , b ⸩ ≡ b ∶ B := by
  simpa using DefEq.sndβ (υ := ⇡ B) ha (by simpa using hb)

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
      ⊢ Tm.elim c Δ[c].arity (fun k => (e k).weakenUnder2) # 1 # 0 ∶ P := by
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
    Δ ∣ Γ ⊢ Δ[c].recursor e ∶ Π̶ Δ[c].indexTy (Π̶ (μ c # 0) P) := by
  have hμ := DefEq.family_typed (Δ := Δ) Γ c
  exact DefEq.lam (.pi hμ hP) hI (DefEq.lam hP hμ (DefEq.recursor_body_typed hP he))

public theorem DefEq.recursor_app {Γ : Ctx s n} {e : Fin Δ[c].arity → Tm s (n + 2)}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ])
      ⊢ e k ∶ Δ[c].methodTy k P)
    (hi : Δ ∣ Γ ⊢ i ∶ Δ[c].indexTy) (ht : Δ ∣ Γ ⊢ t ∶ μ c i) :
    Δ ∣ Γ ⊢ Δ[c].recursor e i t ≡ Tm.elim c Δ[c].arity e i t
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
    (ha : Δ ∣ Γ ⊢ a ∶ Δ[c].body k [/ ƛ (μ c # 0) , i ]) :
    Δ ∣ Γ ⊢ Δ[c].recursor e i (Tm.ctor c k a)
      ≡ e k [/ i , Δ[c].up k e i a ] ∶ P [/ i , Tm.ctor c k a ] :=
  (DefEq.recursor_app hP he hi (DefEq.ctor hi ha)).trans (DefEq.ctorβ hP he hi ha)

namespace TC

public theorem lamβ_self (hm : Δ ∣ Γ ⊢ m ∶ τ) (hb : Δ ∣ Γ ∷ τ ⊢ b ∶ ⇡ T) :
    Δ ∣ Γ ⊢ (ƛ b) m ≡ b [/ m ] ∶ T := by
  simpa [Tm.subst1] using DefEq.lamβ hb hm

public theorem refl_any : Δ ∣ Γ ⊢ refl ∶ Id ⊤̶ ⋆ ⋆ := DefEq.refl DefEq.top DefEq.star

public theorem elim {Γ : Ctx s n} {e₁ e₂ : Fin Δ[c].arity → Tm s (n + 2)}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ])
      ⊢ e₁ k ≡ e₂ k ∶ Δ[c].methodTy k P)
    (hj : Δ ∣ Γ ⊢ j₁ ≡ j₂ ∶ Δ[c].indexTy) (ht : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ μ c j₁)
    (hT : Δ ∣ Γ ⊢ P [/ j₁ , t₁ ] ≡ T ∶ 𝓤 ℓ') :
    Δ ∣ Γ ⊢ Tm.elim c Δ[c].arity e₁ j₁ t₁ ≡ Tm.elim c Δ[c].arity e₂ j₂ t₂ ∶ T :=
  (DefEq.elim hP he hj ht).conv hT

public theorem elimβ {Γ : Ctx s n} {e : Fin Δ[c].arity → Tm s (n + 2)} (hk : k < Δ[c].arity)
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ e k ∶ Δ[c].methodTy k P)
    (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy) (hu : Δ ∣ Γ ⊢ a ∶ Δ[c].body ⟨k, hk⟩ [/ ƛ (μ c # 0) , j ])
    (hT : Δ ∣ Γ ⊢ P [/ j , Tm.ctor c k a ] ≡ T ∶ 𝓤 ℓ')
    (h : Δ ∣ Γ ⊢ e ⟨k, hk⟩ [/ j , Δ[c].up ⟨k, hk⟩ e j a ] ≡ t ∶ T) :
    Δ ∣ Γ ⊢ Tm.elim c Δ[c].arity e j (Tm.ctor c k a) ≡ t ∶ T :=
  ((DefEq.ctorβ (k := ⟨k, hk⟩) hP he hj hu).conv hT).trans h

public theorem recursor_fn {Γ : Ctx s n} {e : Fin Δ[c].arity → Tm s (n + 2)}
    (hI : Δ ∣ Γ ⊢ Δ[c].indexTy ∶ 𝓤 ℓI) (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ e k ∶ Δ[c].methodTy k P)
    (hT : Δ ∣ Γ ⊢ Π̶ Δ[c].indexTy (Π̶ (μ c # 0) P) ≡ T ∶ 𝓤 ℓ') :
    Δ ∣ Γ ⊢ Δ[c].recursor e ∶ T :=
  (DefEq.recursor_typed hI hP he).conv hT

public theorem recursor {Γ : Ctx s n} {e : Fin Δ[c].arity → Tm s (n + 2)}
    (hI : Δ ∣ Γ ⊢ Δ[c].indexTy ∶ 𝓤 ℓI) (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ e k ∶ Δ[c].methodTy k P)
    (hi : Δ ∣ Γ ⊢ i ∶ Δ[c].indexTy) (hT : Δ ∣ Γ ⊢ Π̶ (μ c # 0) P [/ i ] ≡ T ∶ 𝓤 ℓ') :
    Δ ∣ Γ ⊢ Δ[c].recursor e i ∶ T :=
  (DefEq.app (DefEq.recursor_typed hI hP he) hi).conv hT

public theorem iota {Γ : Ctx s n} {e : Fin Δ[c].arity → Tm s (n + 2)} (hk : k < Δ[c].arity)
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ])
      ⊢ e k ∶ Δ[c].methodTy k P)
    (hi : Δ ∣ Γ ⊢ i ∶ Δ[c].indexTy) (ha : Δ ∣ Γ ⊢ a ∶ Δ[c].body ⟨k, hk⟩ [/ ƛ (μ c # 0) , i ])
    (hT : Δ ∣ Γ ⊢ P [/ i , Tm.ctor c k a ] ≡ T ∶ 𝓤 ℓ)
    (h : Δ ∣ Γ ⊢ e ⟨k, hk⟩ [/ i , Δ[c].up ⟨k, hk⟩ e i a ] ≡ t ∶ T) :
    Δ ∣ Γ ⊢ Δ[c].recursor e i (Tm.ctor c k a) ≡ t ∶ T :=
  ((DefEq.recursor_ctor (k := ⟨k, hk⟩) hP he hi ha).conv hT).trans h

end TC
