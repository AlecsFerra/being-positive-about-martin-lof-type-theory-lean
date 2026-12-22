module

public import PositiveTT.Typing.Typing
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

@[expose]
public def Ren.WellTyped (r : Ren n m) (Γ : Ctx s n) (Γ' : Ctx s m) : Prop :=
  ∀ {x : Fin n} {τ : Tm s n}, (Γ ∋ x ∶ τ) → (Γ' ∋ r x ∶ τ.rename r)

public theorem Ren.WellTyped.lift (hr : Ren.WellTyped r Γ Γ') :
    Ren.WellTyped (Ren.lift r) (Γ ∷ τ) (Γ' ∷ τ.rename r) := by
  intro x _ hlook
  rcases hlook.inv rfl with ⟨rfl, rfl⟩ | ⟨j, τ', rfl, rfl, hj⟩
  · simpa using LookupCtx.here
  · simpa using LookupCtx.there (hr hj)

public theorem Ren.WellTyped.comp (h₁ : Ren.WellTyped r₁ Γ Γ') (h₂ : Ren.WellTyped r₂ Γ' Γ'') :
    Ren.WellTyped (r₁.comp r₂) Γ Γ'' := fun h => by
  simpa [Tm.rename_rename] using h₂ (h₁ h)

public theorem Ren.WellTyped.lift_eq (hr : Ren.WellTyped r Γ Γ') (h : τ.rename r = τ') :
    Ren.WellTyped r.lift (Γ ∷ τ) (Γ' ∷ τ') := h ▸ hr.lift

public def Subst.WellTyped (Δ : Sig s) (σ : Subst n m s) (Γ : Ctx s n) (Γ' : Ctx s m) : Prop :=
  ∀ {x : Fin n} {τ : Tm s n}, (Γ ∋ x ∶ τ) → (Δ ∣ Γ' ⊢ σ x ∶ τ.subst σ)

public theorem Subst.WellTyped.intro (h : ∀ x τ, Γ ∋ x ∶ τ → Δ ∣ Γ' ⊢ σ x ∶ τ.subst σ) :
    Subst.WellTyped Δ σ Γ Γ' :=
  fun hx => h _ _ hx

theorem DefEq.subst_of_lift {P : ∀ {n m : Nat}, Subst n m s → Ctx s n → Ctx s m → Prop}
    (hvar : ∀ {n m : Nat} {σ : Subst n m s} {Γ : Ctx s n} {Γ' : Ctx s m},
      P σ Γ Γ' → Subst.WellTyped Δ σ Γ Γ')
    (hlift : ∀ {n m : Nat} {σ : Subst n m s} {Γ : Ctx s n} {Γ' : Ctx s m} {τ : Tm s n}
      {τ' : Tm s m}, P σ Γ Γ' → τ.subst σ = τ' → P σ.lift (Γ ∷ τ) (Γ' ∷ τ'))
    (heq : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ) (hσ : P σ Γ Γ') :
    Δ ∣ Γ' ⊢ t₁.subst σ ≡ t₂.subst σ ∶ τ.subst σ := match heq with
  | .var hlook => hvar hσ hlook
  | .u => .u
  | .top => .top
  | .star => .star
  | .topElim hC hd ht => by
      have hC' := DefEq.subst_of_lift hvar hlift hC (hlift hσ rfl)
      have hd' := DefEq.subst_of_lift hvar hlift hd hσ
      have ht' := DefEq.subst_of_lift hvar hlift ht hσ
      simp at hd' ht' ⊢
      exact DefEq.topElim hC' hd' ht'
  | .topβ hC hd => by
      have hC' := DefEq.subst_of_lift hvar hlift hC (hlift hσ rfl)
      have hd' := DefEq.subst_of_lift hvar hlift hd hσ
      simp at hd' ⊢
      exact DefEq.topβ hC' hd'
  | .topη ht => .topη (DefEq.subst_of_lift hvar hlift ht hσ)
  | .symm h => .symm (DefEq.subst_of_lift hvar hlift h hσ)
  | .trans h₁ h₂ =>
      .trans (DefEq.subst_of_lift hvar hlift h₁ hσ) (DefEq.subst_of_lift hvar hlift h₂ hσ)
  | .conv h hτσ =>
      .conv (DefEq.subst_of_lift hvar hlift h hσ) (DefEq.subst_of_lift hvar hlift hτσ hσ)
  | .cumul h hle => .cumul (DefEq.subst_of_lift hvar hlift h hσ) hle
  | .pi hτ hυ =>
      .pi (DefEq.subst_of_lift hvar hlift hτ hσ) (DefEq.subst_of_lift hvar hlift hυ (hlift hσ rfl))
  | .lam hυ hτ ht =>
      .lam (DefEq.subst_of_lift hvar hlift hυ (hlift hσ rfl)) (DefEq.subst_of_lift hvar hlift hτ hσ)
        (DefEq.subst_of_lift hvar hlift ht (hlift hσ rfl))
  | .app ht hm => by
      simpa using DefEq.app (DefEq.subst_of_lift hvar hlift ht hσ)
        (DefEq.subst_of_lift hvar hlift hm hσ)
  | .lamβ ht hm => by
      simpa using DefEq.lamβ (DefEq.subst_of_lift hvar hlift ht (hlift hσ rfl))
        (DefEq.subst_of_lift hvar hlift hm hσ)
  | .lamη ht => by
      simpa using DefEq.lamη (DefEq.subst_of_lift hvar hlift ht hσ)
  | .sigma hτ hυ =>
      .sigma (DefEq.subst_of_lift hvar hlift hτ hσ)
        (DefEq.subst_of_lift hvar hlift hυ (hlift hσ rfl))
  | .pair hτ hυ ha hb => by
      have hb' := DefEq.subst_of_lift hvar hlift hb hσ
      simp at hb' ⊢
      exact .pair (DefEq.subst_of_lift hvar hlift hτ hσ)
        (DefEq.subst_of_lift hvar hlift hυ (hlift hσ rfl))
        (DefEq.subst_of_lift hvar hlift ha hσ) hb'
  | .fstβ ha hb => by
      have hb' := DefEq.subst_of_lift hvar hlift hb hσ
      simp at hb'
      exact .fstβ (DefEq.subst_of_lift hvar hlift ha hσ) hb'
  | .sndβ ha hb => by
      have hb' := DefEq.subst_of_lift hvar hlift hb hσ
      simp at hb' ⊢
      exact .sndβ (DefEq.subst_of_lift hvar hlift ha hσ) hb'
  | .fst hp => .fst (DefEq.subst_of_lift hvar hlift hp hσ)
  | .snd hp => by
      simpa using DefEq.snd (DefEq.subst_of_lift hvar hlift hp hσ)
  | .pairη hp => .pairη (DefEq.subst_of_lift hvar hlift hp hσ)
  | .id hτ ha hb =>
      .id (DefEq.subst_of_lift hvar hlift hτ hσ) (DefEq.subst_of_lift hvar hlift ha hσ)
        (DefEq.subst_of_lift hvar hlift hb hσ)
  | .refl hτ ha =>
      .refl (DefEq.subst_of_lift hvar hlift hτ hσ) (DefEq.subst_of_lift hvar hlift ha hσ)
  | .j hC hd hp => by
      have hC' := DefEq.subst_of_lift hvar hlift hC (hlift (hlift hσ rfl) rfl)
      have hd' := DefEq.subst_of_lift hvar hlift hd hσ
      simp at hC' hd' ⊢
      exact DefEq.j hC' hd' (DefEq.subst_of_lift hvar hlift hp hσ)
  | .jβ hτ ha hC hd => by
      have hC' := DefEq.subst_of_lift hvar hlift hC (hlift (hlift hσ rfl) rfl)
      have hd' := DefEq.subst_of_lift hvar hlift hd hσ
      simp at hC' hd' ⊢
      exact DefEq.jβ (DefEq.subst_of_lift hvar hlift hτ hσ) (DefEq.subst_of_lift hvar hlift ha hσ)
        hC' hd'
  | .mu ha => by
      have ha' := DefEq.subst_of_lift hvar hlift ha hσ
      simp at ha' ⊢
      exact DefEq.mu ha'
  | .ctor hj h => by
      have hj' := DefEq.subst_of_lift hvar hlift hj hσ
      have h' := DefEq.subst_of_lift hvar hlift h hσ
      simp at hj' h' ⊢
      exact DefEq.ctor hj' h'
  | .elim (c := c) (P := P) (e₁ := e₁) (e₂ := e₂) (ℓ := ℓ) hP he hj ht => by
      have hP' : Δ ∣ Γ' ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P.subst σ.lift.lift ∶ 𝓤 ℓ :=
        DefEq.subst_of_lift hvar hlift hP (hlift (hlift hσ (by simp)) (by simp))
      have he' : ∀ k,
          Δ ∣ Γ' ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total (P.subst σ.lift.lift)) , # 0 ]) ⊢ (e₁ k).subst σ.lift.lift ≡ (e₂ k).subst σ.lift.lift ∶ (Δ[c].methodTy k P).subst σ.lift.lift := fun k =>
        DefEq.subst_of_lift hvar hlift (he k) (hlift (hlift hσ (by simp)) (by simp))
      have hj' := DefEq.subst_of_lift hvar hlift hj hσ
      have ht' := DefEq.subst_of_lift hvar hlift ht hσ
      simp at he' hj' ht' ⊢
      exact DefEq.elim hP' he' hj' ht'
  | .ctorβ (c := c) (P := P) (e := e) (ℓ := ℓ) hP he hj hu => by
      have hP' : Δ ∣ Γ' ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P.subst σ.lift.lift ∶ 𝓤 ℓ :=
        DefEq.subst_of_lift hvar hlift hP (hlift (hlift hσ (by simp)) (by simp))
      have he' : ∀ k,
          Δ ∣ Γ' ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total (P.subst σ.lift.lift)) , # 0 ]) ⊢ (e k).subst σ.lift.lift ∶ (Δ[c].methodTy k P).subst σ.lift.lift := fun k =>
        DefEq.subst_of_lift hvar hlift (he k) (hlift (hlift hσ (by simp)) (by simp))
      have hj' := DefEq.subst_of_lift hvar hlift hj hσ
      have hu' := DefEq.subst_of_lift hvar hlift hu hσ
      simp at he' hj' hu' ⊢
      exact DefEq.ctorβ hP' he' hj' hu'
  | .elimη ht => by
      have ht' := DefEq.subst_of_lift hvar hlift ht hσ
      simp at ht' ⊢
      exact DefEq.elimη ht'

public theorem DefEq.rename (heq : Δ ∣ Γ ⊢ t ≡ t' ∶ τ) (hr : Ren.WellTyped r Γ Γ') :
    Δ ∣ Γ' ⊢ t.rename r ≡ t'.rename r ∶ τ.rename r := by
  simp [Tm.rename_eq_subst]
  refine DefEq.subst_of_lift (P := fun σ Γ Γ' => ∃ r, σ = Subst.ren r ∧ Ren.WellTyped r Γ Γ')
    ?_ ?_ heq ⟨r, rfl, hr⟩
  · rintro _ _ _ _ _ ⟨r, rfl, hr⟩ x τ hlook
    simpa [Tm.rename_eq_subst] using DefEq.var (hr hlook)
  · rintro _ _ _ _ _ _ _ ⟨r, rfl, hr⟩ rfl
    exact ⟨r.lift, (Subst.ren_lift r).symm, hr.lift_eq (Tm.rename_eq_subst ..)⟩

public theorem DefEq.weaken (heq : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ) : Δ ∣ Γ ∷ υ ⊢ ⇡ t₁ ≡ ⇡ t₂ ∶ ⇡ τ :=
  DefEq.rename heq LookupCtx.there

public theorem Subst.WellTyped.lift (hσ : Subst.WellTyped Δ σ Γ Γ') :
    Subst.WellTyped Δ (Subst.lift σ) (Γ ∷ τ) (Γ' ∷ τ.subst σ) := by
  intro x _ hlook
  rcases hlook.inv rfl with ⟨rfl, rfl⟩ | ⟨j, τ', rfl, rfl, hj⟩
  · rw [Subst.lift_zero, Tm.weaken_subst]
    exact DefEq.var LookupCtx.here
  · rw [Subst.lift_succ, Tm.weaken_subst]
    exact DefEq.weaken (hσ hj)

public theorem Subst.WellTyped.lift_eq (hσ : Subst.WellTyped Δ σ Γ Γ')
    (h : τ.subst σ = τ') : Subst.WellTyped Δ σ.lift (Γ ∷ τ) (Γ' ∷ τ') := by
  subst h
  exact hσ.lift

public theorem DefEq.subst (heq : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ) (hσ : Subst.WellTyped Δ σ Γ Γ') :
    Δ ∣ Γ' ⊢ t₁.subst σ ≡ t₂.subst σ ∶ τ.subst σ :=
  DefEq.subst_of_lift (P := Subst.WellTyped Δ) (fun h => h) (fun h e => h.lift_eq e) heq hσ

public theorem Subst.WellTyped.single (hu : Δ ∣ Γ ⊢ u ∶ τ) :
    Subst.WellTyped Δ (Subst.single u) (Γ ∷ τ) Γ := by
  intro x _ hlook
  rcases hlook.inv rfl with ⟨rfl, rfl⟩ | ⟨j, τ', rfl, rfl, hj⟩
  · simpa using hu
  · simpa using DefEq.var hj

public theorem DefEq.subst1 (heq : Δ ∣ Γ ∷ τ ⊢ t₁ ≡ t₂ ∶ υ) (hv : Δ ∣ Γ ⊢ v ∶ τ) :
    Δ ∣ Γ ⊢ t₁ [/ v ] ≡ t₂ [/ v ] ∶ υ [/ v ] :=
  DefEq.subst heq (Subst.WellTyped.single hv)

public theorem Subst.WellTyped.double (hj : Δ ∣ Γ ⊢ j ∶ τ) (hu : Δ ∣ Γ ⊢ u ∶ υ [/ j ]) :
    Subst.WellTyped Δ (Subst.double j u) (Γ ∷ τ ∷ υ) Γ := by
  intro x _ hlook
  rcases hlook.inv rfl with ⟨rfl, rfl⟩ | ⟨i, τ', rfl, rfl, hi⟩
  · simpa [Subst.single, Tm.subst1] using hu
  · rcases hi.inv rfl with ⟨rfl, rfl⟩ | ⟨i', τ'', rfl, rfl, hi'⟩
    · simpa using hj
    · simpa using DefEq.var hi'

public theorem DefEq.subst2 (heq : Δ ∣ Γ ∷ τ ∷ υ ⊢ t₁ ≡ t₂ ∶ ω) (ha : Δ ∣ Γ ⊢ a ∶ τ)
    (hb : Δ ∣ Γ ⊢ b ∶ υ [/ a ]) : Δ ∣ Γ ⊢ t₁ [/ a , b ] ≡ t₂ [/ a , b ] ∶ ω [/ a , b ] :=
  DefEq.subst heq (Subst.WellTyped.double ha hb)

public theorem Subst.WellTyped.nil : Subst.WellTyped Δ σ ∅ Γ := fun h => nomatch h

public theorem Subst.WellTyped.extend (hσ : Subst.WellTyped Δ σ Ξ Γ) (hu : Δ ∣ Γ ⊢ u ∶ K.subst σ) :
    Subst.WellTyped Δ (σ.extend u) (Ξ ∷ K) Γ := by
  intro x _ hlook
  rcases hlook.inv rfl with ⟨rfl, rfl⟩ | ⟨j, τ', rfl, rfl, hj⟩
  · simpa [Tm.weaken_subst_extend] using hu
  · simpa [Tm.weaken_subst_extend] using hσ hj

@[expose]
public def Subst.tail (τ : Subst (k + 1) m s) : Subst k m s := fun x => τ x.succ

@[simp]
public theorem Subst.tail_apply (τ : Subst (k + 1) m s) (x : Fin k) : τ.tail x = τ x.succ := rfl

public theorem Subst.extend_tail (τ : Subst (k + 1) m s) : τ.tail.extend (τ 0) = τ := by
  funext x
  induction x using Fin.cases <;> rfl

public theorem Tm.weaken_subst_tail (t : Tm s k) (τ : Subst (k + 1) m s) :
    (⇡ t).subst τ = t.subst τ.tail := by
  rw [← Subst.extend_tail τ, Tm.weaken_subst_extend, Subst.extend_tail]

public theorem Subst.WellTyped.tail (h : Subst.WellTyped Δ τ (Ξ ∷ K) Ψ) :
    Subst.WellTyped Δ τ.tail Ξ Ψ :=
  fun hx => by simpa [Tm.weaken_subst_tail] using h hx.there

public theorem Subst.WellTyped.head (h : Subst.WellTyped Δ τ (Ξ ∷ K) Ψ) :
    Δ ∣ Ψ ⊢ τ 0 ∶ K.subst τ.tail := by
  simpa [Tm.weaken_subst_tail] using h LookupCtx.here

public theorem Subst.WellTyped.id : Subst.WellTyped Δ Subst.id Γ Γ :=
  fun hx => by simpa using DefEq.var hx

public theorem Subst.WellTyped.weaken (hσ : Subst.WellTyped Δ σ Γ Γ') :
    Subst.WellTyped Δ σ.weaken Γ (Γ' ∷ υ) :=
  fun hx => by simpa [Tm.weaken] using DefEq.weaken (υ := υ) (hσ hx)

public theorem Subst.WellTyped.lift_conv (hσ : Subst.WellTyped Δ σ Γ Γ')
    (h : Δ ∣ Γ' ∷ τ' ⊢ # 0 ∶ ⇡ (τ.subst σ)) : Subst.WellTyped Δ σ.lift (Γ ∷ τ) (Γ' ∷ τ') := by
  intro x _ hlook
  rcases hlook.inv rfl with ⟨rfl, rfl⟩ | ⟨j, τ'', rfl, rfl, hj⟩
  · rw [Subst.lift_zero, Tm.weaken_subst]
    exact h
  · rw [Subst.lift_succ, Tm.weaken_subst]
    exact DefEq.weaken (hσ hj)
