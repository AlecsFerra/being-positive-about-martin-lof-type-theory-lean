module

public import PositiveTT.Typing.Typing
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties

public inductive LookupCtx.Inv (Γ : Ctx s n) (τ : Tm s n) (i : Fin (n + 1))
    (υ : Tm s (n + 1)) : Prop where
| here (hi : i = 0) (hυ : υ = τ.weaken)
| there (j : Fin n) (τ' : Tm s n) (hi : i = j.succ) (hυ : υ = τ'.weaken) (hj : Γ ∋ j ∶ τ')

public theorem LookupCtx.inv (h : Γ₀ ∋ i ∶ υ) (hΓ : Γ₀ = Γ ∷ τ) : LookupCtx.Inv Γ τ i υ := by
  cases h with
  | here =>
    obtain ⟨rfl, rfl⟩ := Env.cons_inj hΓ
    exact .here rfl rfl
  | there hj =>
    obtain ⟨rfl, rfl⟩ := Env.cons_inj hΓ
    exact .there _ _ rfl rfl hj

public theorem DefEq.wf_left (h : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ) : Δ ∣ Γ ⊢ t₁ ∶ τ :=
  h.trans h.symm

public theorem DefEq.wf_right (h : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ) : Δ ∣ Γ ⊢ t₂ ∶ τ :=
  h.symm.trans h

@[expose]
public def Ren.WellTyped (r : Ren n m) (Γ : Ctx s n) (Γ' : Ctx s m) : Prop :=
  ∀ {x : Fin n} {τ : Tm s n}, (Γ ∋ x ∶ τ) → (Γ' ∋ r x ∶ τ.rename r)

public theorem Ren.WellTyped.lift (hr : Ren.WellTyped r Γ Γ') :
    Ren.WellTyped (Ren.lift r) (Γ ∷ τ) (Γ' ∷ τ.rename r) := by
  intro x _ hlook
  rcases hlook.inv rfl with ⟨rfl, rfl⟩ | ⟨j, τ', rfl, rfl, hj⟩
  · simpa using LookupCtx.here
  · simpa using LookupCtx.there (hr hj)

public theorem Ren.WellTyped.lift_eq (hr : Ren.WellTyped r Γ Γ') (h : τ.rename r = τ') :
    Ren.WellTyped r.lift (Γ ∷ τ) (Γ' ∷ τ') := h ▸ hr.lift

public theorem Ren.WellTyped.id : Ren.WellTyped Ren.id Γ Γ := by
  intro x τ hlook
  simpa using hlook

public theorem Ren.WellTyped.succ : Ren.WellTyped Ren.succ Γ (Γ ∷ υ) :=
  LookupCtx.there

public theorem Ren.WellTyped.comp (h₁ : Ren.WellTyped r₁ Γ Γ') (h₂ : Ren.WellTyped r₂ Γ' Γ'') :
    Ren.WellTyped (r₁.comp r₂) Γ Γ'' := by
  intro x τ hlook
  simpa [Tm.rename_rename] using h₂ (h₁ hlook)

public theorem Ren.WellTyped.elim0 {Γ : Ctx s n} : Ren.WellTyped Ren.elim0 (∅ : Ctx s 0) Γ := by
  intro x _ _
  exact x.elim0

public theorem Ren.WellTyped.succ_succ (τ : Tm s n) (υ : Tm s (n + 1)) :
    Ren.WellTyped (Ren.succ.comp Ren.succ) Γ (Γ ∷ τ ∷ υ) :=
  Ren.WellTyped.succ.comp Ren.WellTyped.succ

@[expose]
public def Subst.WellTyped (Δ : Sig s) (σ : Subst n m s) (Γ : Ctx s n) (Γ' : Ctx s m) : Prop :=
  ∀ {x : Fin n} {τ : Tm s n}, (Γ ∋ x ∶ τ) → (Δ ∣ Γ' ⊢ σ x ∶ τ.subst σ)

theorem DefEq.subst_of_lift {Δ : Sig s}
    {P : ∀ {n m : Nat}, Subst n m s → Ctx s n → Ctx s m → Prop}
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
      have he' : ∀ k, Δ ∣ Γ' ∷ Δ[c].indexTy
          ∷ (Δ[c].body k [/ ⇡ (Δ[c].total (P.subst σ.lift.lift)) , # 0 ])
          ⊢ (e₁ k).subst σ.lift.lift ≡ (e₂ k).subst σ.lift.lift
          ∶ (Δ[c].methodTy k P).subst σ.lift.lift := fun k =>
        DefEq.subst_of_lift hvar hlift (he k) (hlift (hlift hσ (by simp)) (by simp))
      have hj' := DefEq.subst_of_lift hvar hlift hj hσ
      have ht' := DefEq.subst_of_lift hvar hlift ht hσ
      simp at he' hj' ht' ⊢
      exact DefEq.elim hP' he' hj' ht'
  | .ctorβ (c := c) (P := P) (e := e) (ℓ := ℓ) hP he hj hu => by
      have hP' : Δ ∣ Γ' ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P.subst σ.lift.lift ∶ 𝓤 ℓ :=
        DefEq.subst_of_lift hvar hlift hP (hlift (hlift hσ (by simp)) (by simp))
      have he' : ∀ k, Δ ∣ Γ' ∷ Δ[c].indexTy
          ∷ (Δ[c].body k [/ ⇡ (Δ[c].total (P.subst σ.lift.lift)) , # 0 ])
          ⊢ (e k).subst σ.lift.lift ∶ (Δ[c].methodTy k P).subst σ.lift.lift := fun k =>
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

public theorem Subst.WellTyped.id {Δ : Sig s} {Γ : Ctx s n} :
    Subst.WellTyped Δ Subst.id Γ Γ := by
  intro x τ hlook
  simpa using DefEq.var hlook

public theorem Subst.WellTyped.nil {Δ : Sig s} {Γ : Ctx s n} :
    Subst.WellTyped Δ Subst.nil (∅ : Ctx s 0) Γ := by
  intro x _ _
  exact x.elim0

public theorem Subst.WellTyped.ofRen {Δ : Sig s} {Γ : Ctx s n} {Γ' : Ctx s m} {r : Ren n m}
    (hr : Ren.WellTyped r Γ Γ') :
    Subst.WellTyped Δ (Subst.ren r) Γ Γ' := by
  intro x τ hlook
  rw [← Tm.rename_eq_subst]
  exact DefEq.var (hr hlook)

public theorem Subst.WellTyped.extend {Δ : Sig s} {Γ : Ctx s n} {Γ' : Ctx s m}
    {σ : Subst n m s} {τ : Tm s n} {u : Tm s m}
    (hσ : Subst.WellTyped Δ σ Γ Γ') (hu : Δ ∣ Γ' ⊢ u ∶ τ.subst σ) :
    Subst.WellTyped Δ (σ.extend u) (Γ ∷ τ) Γ' := by
  intro x _ hlook
  rcases hlook.inv rfl with ⟨rfl, rfl⟩ | ⟨j, τ', rfl, rfl, hj⟩
  · simpa using hu
  · simpa using hσ hj

public theorem Subst.WellTyped.weaken {Δ : Sig s} {Γ : Ctx s n} {Γ' : Ctx s m}
    {σ : Subst n m s} {υ : Tm s m}
    (hσ : Subst.WellTyped Δ σ Γ Γ') :
    Subst.WellTyped Δ σ.weaken Γ (Γ' ∷ υ) := by
  intro x τ hlook
  have h := (hσ hlook).weaken (υ := υ)
  rwa [Tm.weaken, Tm.subst_rename, Subst.comp_ren_succ] at h

public theorem DefEq.subst1_congr {Δ : Sig s} {Γ : Ctx s n}
    {A u₁ u₂ : Tm s n} {Υ M₁ M₂ : Tm s (n + 1)} {ℓ k : Nat}
    (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 ℓ) (hΥ : Δ ∣ Γ ∷ A ⊢ Υ ∶ 𝓤 k)
    (hM : Δ ∣ Γ ∷ A ⊢ M₁ ≡ M₂ ∶ Υ) (hu : Δ ∣ Γ ⊢ u₁ ≡ u₂ ∶ A) :
    Δ ∣ Γ ⊢ M₁ [/ u₁ ] ≡ M₂ [/ u₂ ] ∶ Υ [/ u₁ ] := by
  have h1 : Δ ∣ Γ ⊢ (ƛ M₁) u₁ ≡ M₁ [/ u₁ ] ∶ Υ [/ u₁ ] :=
    DefEq.lamβ hM.wf_left hu.wf_left
  have h2 : Δ ∣ Γ ⊢ (ƛ M₁) u₁ ≡ (ƛ M₂) u₂ ∶ Υ [/ u₁ ] :=
    DefEq.app (DefEq.lam hΥ hA hM) hu
  have h3 : Δ ∣ Γ ⊢ (ƛ M₂) u₂ ≡ M₂ [/ u₂ ] ∶ Υ [/ u₂ ] :=
    DefEq.lamβ hM.wf_right hu.wf_right
  have hΥeq : Δ ∣ Γ ⊢ Υ [/ u₂ ] ≡ Υ [/ u₁ ] ∶ 𝓤 k := by
    have h4 : Δ ∣ Γ ⊢ (ƛ Υ) u₂ ≡ (ƛ Υ) u₁ ∶ 𝓤 k :=
      DefEq.app (DefEq.lam DefEq.u hA hΥ) hu.symm
    exact (DefEq.lamβ hΥ hu.wf_right).symm.trans (h4.trans (DefEq.lamβ hΥ hu.wf_left))
  exact h1.symm.trans (h2.trans (h3.conv hΥeq))

public theorem DefEq.subst2_congr {Δ : Sig s} {Γ : Ctx s n}
    {A a₁ a₂ b₁ b₂ : Tm s n} {B : Tm s (n + 1)} {C M₁ M₂ : Tm s (n + 2)} {ℓ₁ ℓ₂ k : Nat}
    (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 ℓ₁) (hB : Δ ∣ Γ ∷ A ⊢ B ∶ 𝓤 ℓ₂) (hC : Δ ∣ Γ ∷ A ∷ B ⊢ C ∶ 𝓤 k)
    (hM : Δ ∣ Γ ∷ A ∷ B ⊢ M₁ ≡ M₂ ∶ C)
    (ha : Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ A) (hb : Δ ∣ Γ ⊢ b₁ ≡ b₂ ∶ B [/ a₁ ]) :
    Δ ∣ Γ ⊢ M₁ [/ a₁ , b₁ ] ≡ M₂ [/ a₂ , b₂ ] ∶ C [/ a₁ , b₁ ] := by
  have hBeq : Δ ∣ Γ ⊢ B [/ a₁ ] ≡ B [/ a₂ ] ∶ 𝓤 ℓ₂ :=
    DefEq.subst1_congr hA DefEq.u hB ha
  have hb₂ : Δ ∣ Γ ⊢ b₂ ∶ B [/ a₂ ] := hb.wf_right.conv hBeq
  have hlam : Δ ∣ Γ ⊢ ƛ (M₁.subst (Subst.single a₁).lift) ≡ ƛ (M₂.subst (Subst.single a₂).lift)
      ∶ Π̶ (B [/ a₁ ]) (C.subst (Subst.single a₁).lift) := by
    simpa [Tm.subst1] using DefEq.subst1_congr hA (DefEq.pi hB hC) (DefEq.lam hC hB hM) ha
  have happ : Δ ∣ Γ ⊢ (ƛ (M₁.subst (Subst.single a₁).lift)) b₁
      ≡ (ƛ (M₂.subst (Subst.single a₂).lift)) b₂ ∶ C [/ a₁ , b₁ ] := by
    simpa [Tm.subst_lift_subst1, Tm.subst2, Subst.double, Subst.single] using DefEq.app hlam hb
  have hlhs : Δ ∣ Γ ⊢ (ƛ (M₁.subst (Subst.single a₁).lift)) b₁ ≡ M₁ [/ a₁ , b₁ ]
      ∶ C [/ a₁ , b₁ ] := by
    simpa [Tm.subst_lift_subst1, Tm.subst2, Subst.double, Subst.single] using
      DefEq.lamβ (hM.wf_left.subst (Subst.WellTyped.lift (Subst.WellTyped.single ha.wf_left)))
        hb.wf_left
  have hrhs : Δ ∣ Γ ⊢ (ƛ (M₂.subst (Subst.single a₂).lift)) b₂ ≡ M₂ [/ a₂ , b₂ ]
      ∶ C [/ a₂ , b₂ ] := by
    simpa [Tm.subst_lift_subst1, Tm.subst2, Subst.double, Subst.single] using
      DefEq.lamβ (hM.wf_right.subst (Subst.WellTyped.lift (Subst.WellTyped.single ha.wf_right)))
        hb₂
  have hCeq : Δ ∣ Γ ⊢ C [/ a₂ , b₂ ] ≡ C [/ a₁ , b₁ ] ∶ 𝓤 k := by
    have hClam : Δ ∣ Γ ⊢ ƛ (C.subst (Subst.single a₂).lift) ≡ ƛ (C.subst (Subst.single a₁).lift)
        ∶ Π̶ (B [/ a₂ ]) (𝓤 k) := by
      simpa [Tm.subst1] using DefEq.subst1_congr hA (DefEq.pi hB DefEq.u)
        (DefEq.lam DefEq.u hB hC) ha.symm
    have hCapp : Δ ∣ Γ ⊢ (ƛ (C.subst (Subst.single a₂).lift)) b₂
        ≡ (ƛ (C.subst (Subst.single a₁).lift)) b₁ ∶ 𝓤 k :=
      DefEq.app hClam (hb.symm.conv hBeq)
    have hClhs : Δ ∣ Γ ⊢ (ƛ (C.subst (Subst.single a₂).lift)) b₂ ≡ C [/ a₂ , b₂ ] ∶ 𝓤 k := by
      have h := DefEq.lamβ
        (hC.subst (Subst.WellTyped.lift (Subst.WellTyped.single ha.wf_right))) hb₂
      rw [Tm.subst_lift_subst1] at h
      simpa [Tm.subst2, Subst.double, Subst.single, Tm.subst1] using h
    have hCrhs : Δ ∣ Γ ⊢ (ƛ (C.subst (Subst.single a₁).lift)) b₁ ≡ C [/ a₁ , b₁ ] ∶ 𝓤 k := by
      have h := DefEq.lamβ
        (hC.subst (Subst.WellTyped.lift (Subst.WellTyped.single ha.wf_left))) hb.wf_left
      rw [Tm.subst_lift_subst1] at h
      simpa [Tm.subst2, Subst.double, Subst.single, Tm.subst1] using h
    exact hClhs.symm.trans (hCapp.trans hCrhs)
  exact hlhs.symm.trans (happ.trans (hrhs.conv hCeq))
