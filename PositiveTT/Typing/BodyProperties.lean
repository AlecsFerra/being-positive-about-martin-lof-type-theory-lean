module

public import PositiveTT.Typing.TypingProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Syntax.SignatureProperties

-- ============================================================================
-- Section 1: Typing Helpers
-- ============================================================================

section Helpers

private theorem DefEq.weaken_fam {Δ : Sig s} {Γ : Ctx s n} {I : Tm s 0} {F₁ F₂ τ : Tm s n} {k : Nat}
    (hF : Δ ∣ Γ ⊢ F₁ ≡ F₂ ∶ Π̶ I.ofClosed (𝓤 k)) :
    Δ ∣ Γ ∷ τ ⊢ ⇡ F₁ ≡ ⇡ F₂ ∶ Π̶ I.ofClosed (𝓤 k) := by
  have h := hF.weaken (υ := τ)
  rwa [Tm.weaken, Tm.rename, Tm.ofClosed_rename, Tm.rename] at h

private theorem DefEq.app_weaken_zero {Δ : Sig s} {Γ : Ctx s n} {A t : Tm s n} {B : Tm s (n + 1)}
    (ht : Δ ∣ Γ ⊢ t ∶ Π̶ A B) :
    Δ ∣ Γ ∷ A ⊢ ⇡ t # 0 ∶ B := by
  have h := DefEq.app (ht.weaken (υ := A)) (DefEq.var LookupCtx.here)
  rwa [Tm.rename_succ_lift_subst1_zero] at h

private theorem DefEq.app_weaken_pi_arr {Δ : Sig s} {Γ : Ctx s n} {A B τ t : Tm s n}
    {u₁ u₂ : Tm s (n + 1)}
    (ht : Δ ∣ Γ ⊢ t ∶ Π̶ A (⇡ B)) (hu : Δ ∣ Γ ∷ τ ⊢ u₁ ≡ u₂ ∶ ⇡ A) :
    Δ ∣ Γ ∷ τ ⊢ ⇡ t u₁ ≡ ⇡ t u₂ ∶ ⇡ B := by
  have h := ht.weaken (υ := τ)
  change Δ ∣ Γ ∷ τ ⊢ ⇡ t ∶ Π̶ (⇡ A) ((⇡ B).rename Ren.succ.lift) at h
  rw [Tm.weaken_rename] at h
  have happ := DefEq.app h hu
  rwa [Tm.weaken_subst1] at happ

private theorem DefEq.var_here {Δ : Sig s} {Γ : Ctx s n} {τ : Tm s n} {υ : Tm s (n + 1)}
    (h : ⇡ τ = υ := by simp) : Δ ∣ Γ ∷ τ ⊢ # 0 ∶ υ :=
  h ▸ DefEq.var LookupCtx.here

private theorem DefEq.lamβ_weaken_zero {Δ : Sig s} {Γ : Ctx s n} {A : Tm s n} {M B : Tm s (n + 1)}
    (hM : Δ ∣ Γ ∷ A ⊢ M ∶ B) :
    Δ ∣ Γ ∷ A ⊢ ⇡ (ƛ M) # 0 ≡ M ∶ B := by
  have h := DefEq.lamβ (hM.rename (Ren.WellTyped.lift (r := Ren.succ) LookupCtx.there))
    (DefEq.var LookupCtx.here)
  rwa [Tm.rename_succ_lift_subst1_zero, Tm.rename_succ_lift_subst1_zero] at h

private theorem DefEq.lamβ_weaken_app {Δ : Sig s} {Γ : Ctx s n} {A D : Tm s n} {M B u : Tm s (n + 1)}
    (hM : Δ ∣ Γ ∷ A ⊢ M ∶ B) (hu : Δ ∣ Γ ∷ D ⊢ u ∶ ⇡ A) :
    Δ ∣ Γ ∷ D ⊢ ⇡ (ƛ M) u ≡ M [// u ] ∶ B [// u ] := by
  have h := DefEq.lamβ (hM.rename (Ren.WellTyped.lift (r := Ren.succ) LookupCtx.there)) hu
  rwa [Tm.rename_succ_lift_subst1, Tm.rename_succ_lift_subst1] at h

end Helpers

-- ============================================================================
-- Section 2: Closure of WfBody under X-Free Substitution
-- ============================================================================

section WfBodySubst

public theorem WfBody.subst {Δ : Sig s} {I : Tm s 0} {ℓ : Nat} {p : Polarity}
    {Γ : Ctx s m} {Γ' : Ctx s n} {σ : Subst m n s} {B : Tm s (m + 1)}
    (hB : WfBody Δ I ℓ p Γ B) (hσ : Subst.WellTyped Δ σ Γ Γ') :
    WfBody Δ I ℓ p Γ' (B.subst σ.liftLast) := by
  induction hB generalizing n with
  | const hA =>
    rw [Tm.rename_castSucc_subst_liftLast]
    exact WfBody.const (hA.subst hσ)
  | recur ha =>
    simp only [Tm.subst, Subst.liftLast_last, Tm.rename_castSucc_subst_liftLast]
    have ha' := ha.subst hσ
    rw [Tm.ofClosed_subst] at ha'
    exact WfBody.recur ha'
  | piDep hA _ ih =>
    simp only [Tm.subst, Tm.rename_castSucc_subst_liftLast, Subst.liftLast_lift]
    exact WfBody.piDep (hA.subst hσ) (ih hσ.lift)
  | sigmaDep hA _ ih =>
    simp only [Tm.subst, Tm.rename_castSucc_subst_liftLast, Subst.liftLast_lift]
    exact WfBody.sigmaDep (hA.subst hσ) (ih hσ.lift)
  | piArr _ _ ih₁ ih₂ =>
    simp only [Tm.subst, Tm.weaken_subst]
    exact WfBody.piArr (ih₁ hσ) (ih₂ hσ)
  | sigmaProd _ _ ih₁ ih₂ =>
    simp only [Tm.subst, Tm.weaken_subst]
    exact WfBody.sigmaProd (ih₁ hσ) (ih₂ hσ)

end WfBodySubst

-- ============================================================================
-- Section 3: Universe-Polymorphic Formation & Family Congruence
-- ============================================================================

section Formation

public theorem WfBody.formation {Δ : Sig s} {I : Tm s 0} {ℓ k : Nat} {p : Polarity}
    {Γ : Ctx s m} {Γ' : Ctx s n} {σ : Subst m n s} {B : Tm s (m + 1)} {F₁ F₂ : Tm s n}
    (hB : WfBody Δ I ℓ p Γ B) (hle : ℓ ≤ k)
    (hσ : Subst.WellTyped Δ σ Γ Γ')
    (hF : Δ ∣ Γ' ⊢ F₁ ≡ F₂ ∶ Π̶ I.ofClosed (𝓤 k)) :
    Δ ∣ Γ' ⊢ B.subst (σ.snoc F₁) ≡ B.subst (σ.snoc F₂) ∶ 𝓤 k := by
  induction hB generalizing n with
  | const hA =>
    rw [Tm.rename_castSucc_subst_snoc, Tm.rename_castSucc_subst_snoc]
    exact DefEq.cumul (hA.subst hσ) hle
  | recur ha =>
    simp only [Tm.subst, Subst.snoc_last, Tm.rename_castSucc_subst_snoc]
    have ha' := ha.subst hσ
    rw [Tm.ofClosed_subst] at ha'
    exact DefEq.app hF ha'
  | piDep hA _ ih =>
    simp only [Tm.subst, Tm.rename_castSucc_subst_snoc, Subst.snoc_lift]
    have hpi := DefEq.pi (hA.subst hσ) (ih hσ.lift hF.weaken_fam)
    rwa [Nat.max_eq_right hle] at hpi
  | sigmaDep hA _ ih =>
    simp only [Tm.subst, Tm.rename_castSucc_subst_snoc, Subst.snoc_lift]
    have hsig := DefEq.sigma (hA.subst hσ) (ih hσ.lift hF.weaken_fam)
    rwa [Nat.max_eq_right hle] at hsig
  | piArr _ _ ih₁ ih₂ =>
    simp only [Tm.subst, Tm.weaken_subst]
    have hpi := DefEq.pi (ih₁ hσ hF) ((ih₂ hσ hF).weaken (υ := _))
    rwa [Nat.max_self] at hpi
  | sigmaProd _ _ ih₁ ih₂ =>
    simp only [Tm.subst, Tm.weaken_subst]
    have hsig := DefEq.sigma (ih₁ hσ hF) ((ih₂ hσ hF).weaken (υ := _))
    rwa [Nat.max_self] at hsig

private theorem WfBody.formation_select {Δ : Sig s} {I : Tm s 0} {ℓ k₁ k₂ : Nat} {p q : Polarity}
    {Γ : Ctx s m} {Γ' : Ctx s n} {σ : Subst m n s} {B : Tm s (m + 1)} {F₁ F₂ : Tm s n}
    (hB : WfBody Δ I ℓ p Γ B) (hk₁ : ℓ ≤ k₁) (hk₂ : ℓ ≤ k₂)
    (hσ : Subst.WellTyped Δ σ Γ Γ')
    (hF₁ : Δ ∣ Γ' ⊢ F₁ ∶ Π̶ I.ofClosed (𝓤 k₁))
    (hF₂ : Δ ∣ Γ' ⊢ F₂ ∶ Π̶ I.ofClosed (𝓤 k₂)) :
    Δ ∣ Γ' ⊢ B.subst (σ.snoc (q.select F₁ F₂)) ∶ 𝓤 (q.select k₁ k₂) := by
  cases q with
  | pos => exact hB.formation hk₁ hσ hF₁
  | neg => exact hB.formation hk₂ hσ hF₂

public theorem WfBody.inst_congr {Δ : Sig s} {I : Tm s 0} {ℓ k : Nat} {p : Polarity}
    {Γ : Ctx s m} {B : Tm s (m + 1)} {F₁ F₂ : Tm s m}
    (hB : WfBody Δ I ℓ p Γ B) (hle : ℓ ≤ k)
    (hF : Δ ∣ Γ ⊢ F₁ ≡ F₂ ∶ Π̶ I.ofClosed (𝓤 k)) :
    Δ ∣ Γ ⊢ B.subst (Subst.id.snoc F₁) ≡ B.subst (Subst.id.snoc F₂) ∶ 𝓤 k :=
  hB.formation hle Subst.WellTyped.id hF

public theorem WfBody.inst_typed {Δ : Sig s} {I : Tm s 0} {ℓ k : Nat} {p : Polarity}
    {Γ : Ctx s m} {B : Tm s (m + 1)} {F : Tm s m}
    (hB : WfBody Δ I ℓ p Γ B) (hle : ℓ ≤ k)
    (hF : Δ ∣ Γ ⊢ F ∶ Π̶ I.ofClosed (𝓤 k)) :
    Δ ∣ Γ ⊢ B.subst (Subst.id.snoc F) ∶ 𝓤 k :=
  hB.inst_congr hle hF

end Formation

-- ============================================================================
-- Section 4: Polarized Functorial Action
-- ============================================================================

section FunctorialAction

@[expose]
public def FamMap.EqOn (Δ : Sig s) (I : Tm s 0) (F_X F_Y : Tm s n) (Γ : Ctx s n)
    (f₁ f₂ : FamMap s n) : Prop :=
  Δ ∣ Γ ∷ I.ofClosed ∷ (⇡ F_X) # 0
    ⊢ f₁.weaken.weaken.apply # 1 # 0 ≡ f₂.weaken.weaken.apply # 1 # 0 ∶ (⇡ ⇡ F_Y) # 1

public abbrev FamMap.WellTyped (Δ : Sig s) (I : Tm s 0) (F_X F_Y : Tm s n) (Γ : Ctx s n)
    (f : FamMap s n) : Prop :=
  FamMap.EqOn Δ I F_X F_Y Γ f f

public theorem FamMap.EqOn.apply {Δ : Sig s} {I : Tm s 0} {F_X F_Y : Tm s n}
    {Γ : Ctx s n} {f₁ f₂ : FamMap s n}
    (heq : FamMap.EqOn Δ I F_X F_Y Γ f₁ f₂)
    {a u : Tm s n} (ha : Δ ∣ Γ ⊢ a ∶ I.ofClosed) (hu : Δ ∣ Γ ⊢ u ∶ F_X a) :
    Δ ∣ Γ ⊢ f₁.apply a u ≡ f₂.apply a u ∶ F_Y a := by
  have h := DefEq.subst2 heq ha (by simpa [Tm.subst1] using hu)
  rw [Tm.subst2, Tm.subst2, Tm.subst2, FamMap.apply_subst, FamMap.apply_subst,
    FamMap.weaken_weaken_subst_double, FamMap.weaken_weaken_subst_double] at h
  simpa [Subst.double] using h

public theorem FamMap.EqOn.weaken {Δ : Sig s} {I : Tm s 0} {F_X F_Y τ : Tm s n}
    {Γ : Ctx s n} {f₁ f₂ : FamMap s n}
    (heq : FamMap.EqOn Δ I F_X F_Y Γ f₁ f₂) :
    FamMap.EqOn Δ I (⇡ F_X) (⇡ F_Y) (Γ ∷ τ) f₁.weaken f₂.weaken := by
  have hr₁ : Ren.WellTyped Ren.succ.lift (Γ ∷ I.ofClosed) (Γ ∷ τ ∷ I.ofClosed) :=
    Ren.WellTyped.succ.lift_eq (Tm.ofClosed_rename I Ren.succ)
  have hr₂ : Ren.WellTyped Ren.succ.lift.lift (Γ ∷ I.ofClosed ∷ (⇡ F_X) # 0)
      (Γ ∷ τ ∷ I.ofClosed ∷ (⇡ ⇡ F_X) # 0) :=
    hr₁.lift_eq (by simp [Tm.weaken_rename]; rfl)
  have h := heq.rename hr₂
  simp only [Tm.rename, FamMap.apply_rename, FamMap.weaken_rename, FamMap.rename_succ,
    Tm.weaken_rename] at h
  exact h

public theorem FamMap.EqOn.wf_left {Δ : Sig s} {I : Tm s 0} {F_X F_Y : Tm s n}
    {Γ : Ctx s n} {f₁ f₂ : FamMap s n}
    (heq : FamMap.EqOn Δ I F_X F_Y Γ f₁ f₂) :
    FamMap.WellTyped Δ I F_X F_Y Γ f₁ :=
  DefEq.wf_left heq

public theorem FamMap.EqOn.wf_right {Δ : Sig s} {I : Tm s 0} {F_X F_Y : Tm s n}
    {Γ : Ctx s n} {f₁ f₂ : FamMap s n}
    (heq : FamMap.EqOn Δ I F_X F_Y Γ f₁ f₂) :
    FamMap.WellTyped Δ I F_X F_Y Γ f₂ :=
  DefEq.wf_right heq

public theorem FamMap.WellTyped.weaken {Δ : Sig s} {I : Tm s 0} {F_X F_Y τ : Tm s n}
    {Γ : Ctx s n} {f : FamMap s n}
    (hf : FamMap.WellTyped Δ I F_X F_Y Γ f) :
    FamMap.WellTyped Δ I (⇡ F_X) (⇡ F_Y) (Γ ∷ τ) f.weaken :=
  FamMap.EqOn.weaken hf

public theorem FamMap.WellTyped.id {Δ : Sig s} {I : Tm s 0} {F : Tm s n} {Γ : Ctx s n} :
    FamMap.WellTyped Δ I F F Γ .id := by
  simpa [FamMap.WellTyped, FamMap.EqOn, Tm.weaken] using
    DefEq.var (Δ := Δ) (LookupCtx.here (Γ := Γ ∷ I.ofClosed) (τ := (⇡ F) # 0))

public theorem FamMap.WellTyped.comp {Δ : Sig s} {I : Tm s 0} {F_X F_Y F_Z : Tm s n}
    {Γ : Ctx s n} {f g : FamMap s n}
    (hg : FamMap.WellTyped Δ I F_Y F_Z Γ g) (hf : FamMap.WellTyped Δ I F_X F_Y Γ f) :
    FamMap.WellTyped Δ I F_X F_Z Γ (g.comp f) := by
  have h1 : Δ ∣ Γ ∷ I.ofClosed ∷ (⇡ F_X) # 0 ⊢ # 1 ∶ I.ofClosed := by
    have hv := DefEq.var (Δ := Δ) (LookupCtx.there (υ := (⇡ F_X) # 0) (.here (Γ := Γ) (τ := I.ofClosed)))
    rwa [Tm.ofClosed_weaken, Tm.ofClosed_weaken] at hv
  exact hg.weaken.weaken.apply h1 hf

private theorem act_eq_of_strengthenLast? {Δ : Sig s} {Γ' : Ctx s n} {σ : Subst m n s}
    {B : Tm s (m + 1)} {B₀ : Tm s m} {F₁ F₂ t : Tm s n} {p : Polarity} {f₁ f₂ : FamMap s n}
    (h : B.strengthenLast? = some B₀)
    (ht : Δ ∣ Γ' ⊢ t ∶ B.subst (σ.snoc F₁)) :
    Δ ∣ Γ' ⊢ B.act p σ f₁ t ≡ B.act p σ f₂ t ∶ B.subst (σ.snoc F₂) := by
  rw [Tm.act_of_strengthenLast? h, Tm.act_of_strengthenLast? h,
    Tm.subst_snoc_of_strengthenLast? h]
  rwa [Tm.subst_snoc_of_strengthenLast? h] at ht

private theorem act_comp_of_strengthenLast? {Δ : Sig s} {Γ' : Ctx s n} {σ : Subst m n s}
    {B : Tm s (m + 1)} {B₀ : Tm s m} {F₁ F₂ t : Tm s n} {p : Polarity} {f₁ f₂ f₃ : FamMap s n}
    (h : B.strengthenLast? = some B₀)
    (ht : Δ ∣ Γ' ⊢ t ∶ B.subst (σ.snoc F₁)) :
    Δ ∣ Γ' ⊢ B.act p σ f₂ (B.act p σ f₁ t) ≡ B.act p σ f₃ t ∶ B.subst (σ.snoc F₂) := by
  rw [Tm.act_of_strengthenLast? h, Tm.act_of_strengthenLast? h,
    Tm.act_of_strengthenLast? h, Tm.subst_snoc_of_strengthenLast? h]
  rwa [Tm.subst_snoc_of_strengthenLast? h] at ht

private theorem act_arg_congr_of {Δ : Sig s} {I : Tm s 0} {ℓ k₁ k₂ : Nat} {p : Polarity}
    {Γ : Ctx s m} {Γ' : Ctx s n} {σ : Subst m n s} {B : Tm s (m + 1)}
    {F_X F_Y t₁ t₂ : Tm s n} {f : FamMap s n}
    (hB : WfBody Δ I ℓ p Γ B) (hk₁ : ℓ ≤ k₁) (hk₂ : ℓ ≤ k₂)
    (hσ : Subst.WellTyped Δ σ Γ Γ')
    (hFX : Δ ∣ Γ' ⊢ F_X ∶ Π̶ I.ofClosed (𝓤 k₁))
    (hFY : Δ ∣ Γ' ⊢ F_Y ∶ Π̶ I.ofClosed (𝓤 k₂))
    (hact : Δ ∣ Γ' ∷ B.subst (σ.snoc (p.select F_X F_Y))
      ⊢ B.act p σ.weaken f.weaken # 0 ∶ B.subst (σ.weaken.snoc (p.select (⇡ F_Y) (⇡ F_X))))
    (ht : Δ ∣ Γ' ⊢ t₁ ≡ t₂ ∶ B.subst (σ.snoc (p.select F_X F_Y))) :
    Δ ∣ Γ' ⊢ B.act p σ f t₁ ≡ B.act p σ f t₂ ∶ B.subst (σ.snoc (p.select F_Y F_X)) := by
  have hDom := hB.formation_select (q := p) hk₁ hk₂ hσ hFX hFY
  have hCod := (hB.formation_select (q := p) hk₂ hk₁ hσ hFY hFX).weaken
    (υ := B.subst (σ.snoc (p.select F_X F_Y)))
  have hact' : Δ ∣ Γ' ∷ B.subst (σ.snoc (p.select F_X F_Y))
      ⊢ B.act p σ.weaken f.weaken # 0 ∶ ⇡ (B.subst (σ.snoc (p.select F_Y F_X))) := by
    simpa using hact
  simpa [Tm.subst1] using DefEq.subst1_congr hDom hCod hact' ht

public theorem WfBody.act_map_congr {Δ : Sig s} {I : Tm s 0} {ℓ k₁ k₂ : Nat} {p : Polarity}
    {Γ : Ctx s m} {Γ' : Ctx s n} {σ : Subst m n s} {B : Tm s (m + 1)}
    {F_X F_Y t : Tm s n} {f₁ f₂ : FamMap s n}
    (hB : WfBody Δ I ℓ p Γ B)
    (hk₁ : ℓ ≤ k₁) (hk₂ : ℓ ≤ k₂)
    (hσ : Subst.WellTyped Δ σ Γ Γ')
    (hFX : Δ ∣ Γ' ⊢ F_X ∶ Π̶ I.ofClosed (𝓤 k₁))
    (hFY : Δ ∣ Γ' ⊢ F_Y ∶ Π̶ I.ofClosed (𝓤 k₂))
    (heq : FamMap.EqOn Δ I F_X F_Y Γ' f₁ f₂)
    (ht : Δ ∣ Γ' ⊢ t ∶ B.subst (σ.snoc (p.select F_X F_Y))) :
    Δ ∣ Γ' ⊢ B.act p σ f₁ t ≡ B.act p σ f₂ t ∶ B.subst (σ.snoc (p.select F_Y F_X)) := by
  induction hB generalizing n with
  | const _ =>
    exact act_eq_of_strengthenLast? (Tm.strengthenLast?_rename_castSucc _) ht
  | recur ha =>
    simp only [Polarity.select_pos, Tm.subst, Subst.snoc_last, Tm.rename_castSucc_subst_snoc] at ht ⊢
    simp only [Tm.act_app_var, beq_self_eq_true, ↓reduceIte, Tm.strengthenLast?_rename_castSucc]
    have ha' := ha.subst hσ
    rw [Tm.ofClosed_subst] at ha'
    exact heq.apply ha' ht
  | @piDep _ p _ A B hA hB ih =>
    cases hstr : (Π̶ (A.rename Ren.castSucc) B).strengthenLast? with
    | some _ => exact act_eq_of_strengthenLast? hstr ht
    | none =>
      simp only [Tm.act_pi, ← Tm.strengthenLast?_pi_isNone, hstr, Option.isNone_none, ↓reduceIte,
        Tm.act_rename_castSucc]
      simp only [Tm.subst, Tm.rename_castSucc_subst_snoc, Subst.snoc_lift,
        Polarity.select_weaken] at ht ⊢
      have hA' := hA.subst hσ
      have hFX' := hFX.weaken_fam (τ := A.subst σ)
      have hFY' := hFY.weaken_fam (τ := A.subst σ)
      have hCod := hB.formation_select (q := p) hk₂ hk₁ hσ.lift hFY' hFX'
      have hbody := ih hσ.lift hFX' hFY' heq.weaken (DefEq.app_weaken_zero ht)
      exact DefEq.lam hCod hA' hbody
  | @sigmaDep _ p _ A B hA hB ih =>
    cases hstr : (Σ̶ (A.rename Ren.castSucc) B).strengthenLast? with
    | some _ => exact act_eq_of_strengthenLast? hstr ht
    | none =>
      simp only [Tm.act_sigma, ← Tm.strengthenLast?_sigma_isNone, hstr, Option.isNone_none,
        ↓reduceIte, Tm.act_rename_castSucc]
      simp only [Tm.subst, Tm.rename_castSucc_subst_snoc, Subst.snoc_lift,
        Polarity.select_weaken] at ht ⊢
      have hA' := hA.subst hσ
      have hCod := hB.formation_select (q := p) hk₂ hk₁ hσ.lift
        (hFY.weaken_fam (τ := A.subst σ)) (hFX.weaken_fam (τ := A.subst σ))
      have h1 : Δ ∣ Γ' ⊢ pr₁ t ∶ A.subst σ := DefEq.fst ht
      have h2 : Δ ∣ Γ' ⊢ pr₂ t ∶ B.subst ((σ.extend (pr₁ t)).snoc (p.select F_X F_Y)) := by
        simpa using DefEq.snd ht
      have hbody := ih (hσ.extend h1) hFX hFY heq h2
      exact DefEq.pair hA' hCod h1 (by simpa using hbody)
  | @piArr _ p _ B₁ B₂ h₁ h₂ ih₁ ih₂ =>
    cases hstr : (Π̶ B₁ (⇡ B₂)).strengthenLast? with
    | some _ => exact act_eq_of_strengthenLast? hstr ht
    | none =>
      simp only [Tm.act_pi, ← Tm.strengthenLast?_pi_isNone, hstr, Option.isNone_none, ↓reduceIte,
        Tm.act_weaken_lift]
      simp only [Tm.subst, Tm.weaken_subst] at ht
      simp only [Tm.subst, Tm.weaken_subst, Tm.subst_snoc_weaken, Polarity.select_weaken]
      let Dom := B₁.subst (σ.snoc (p.select F_Y F_X))
      have hDom := h₁.formation_select (q := p) hk₂ hk₁ hσ hFY hFX
      have hFX' := hFX.weaken_fam (τ := Dom)
      have hFY' := hFY.weaken_fam (τ := Dom)
      have hCod := h₂.formation_select (q := p) hk₂ hk₁ hσ.weaken hFY' hFX'
      have harg := ih₁ hσ.weaken hFX' hFY' heq.weaken (DefEq.var_here (by simp [Dom]))
      have happ : Δ ∣ Γ' ∷ Dom ⊢ ⇡ t (B₁.act p.flip σ.weaken f₁.weaken # 0)
          ≡ ⇡ t (B₁.act p.flip σ.weaken f₂.weaken # 0)
          ∶ B₂.subst (σ.weaken.snoc (p.select (⇡ F_X) (⇡ F_Y))) := by
        simpa using DefEq.app_weaken_pi_arr ht (by simpa using harg)
      have hact₂ := ih₂ (Subst.WellTyped.weaken hσ.weaken) hFX'.weaken_fam hFY'.weaken_fam
        heq.wf_left.weaken.weaken
        (DefEq.var_here (τ := B₂.subst (σ.weaken.snoc (p.select (⇡ F_X) (⇡ F_Y)))))
      have hstep1 := act_arg_congr_of h₂ hk₁ hk₂ hσ.weaken hFX' hFY' hact₂ happ
      have hstep2 := ih₂ hσ.weaken hFX' hFY' heq.weaken happ.wf_right
      exact DefEq.lam hCod hDom (hstep1.trans hstep2)
  | @sigmaProd _ p _ B₁ B₂ h₁ h₂ ih₁ ih₂ =>
    cases hstr : (Σ̶ B₁ (⇡ B₂)).strengthenLast? with
    | some _ => exact act_eq_of_strengthenLast? hstr ht
    | none =>
      simp only [Tm.act_sigma, ← Tm.strengthenLast?_sigma_isNone, hstr, Option.isNone_none,
        ↓reduceIte, Tm.act_weaken_extend]
      simp only [Tm.subst, Tm.weaken_subst] at ht ⊢
      have hDom := h₁.formation_select (q := p) hk₂ hk₁ hσ hFY hFX
      have hCod := (h₂.formation_select (q := p) hk₂ hk₁ hσ hFY hFX).weaken
        (υ := B₁.subst (σ.snoc (p.select F_Y F_X)))
      have h1 := ih₁ hσ hFX hFY heq (DefEq.fst ht)
      have h2 := ih₂ hσ hFX hFY heq (by simpa using DefEq.snd ht)
      exact DefEq.pair hDom hCod h1 (by simpa using h2)

public theorem WfBody.act_typed {Δ : Sig s} {I : Tm s 0} {ℓ k₁ k₂ : Nat} {p : Polarity}
    {Γ : Ctx s m} {Γ' : Ctx s n} {σ : Subst m n s} {B : Tm s (m + 1)}
    {F_X F_Y t : Tm s n} {f : FamMap s n}
    (hB : WfBody Δ I ℓ p Γ B)
    (hk₁ : ℓ ≤ k₁) (hk₂ : ℓ ≤ k₂)
    (hσ : Subst.WellTyped Δ σ Γ Γ')
    (hFX : Δ ∣ Γ' ⊢ F_X ∶ Π̶ I.ofClosed (𝓤 k₁))
    (hFY : Δ ∣ Γ' ⊢ F_Y ∶ Π̶ I.ofClosed (𝓤 k₂))
    (hf : FamMap.WellTyped Δ I F_X F_Y Γ' f)
    (ht : Δ ∣ Γ' ⊢ t ∶ B.subst (σ.snoc (p.select F_X F_Y))) :
    Δ ∣ Γ' ⊢ B.act p σ f t ∶ B.subst (σ.snoc (p.select F_Y F_X)) :=
  hB.act_map_congr hk₁ hk₂ hσ hFX hFY hf ht

public theorem WfBody.act_arg_congr {Δ : Sig s} {I : Tm s 0} {ℓ k₁ k₂ : Nat} {p : Polarity}
    {Γ : Ctx s m} {Γ' : Ctx s n} {σ : Subst m n s} {B : Tm s (m + 1)}
    {F_X F_Y t₁ t₂ : Tm s n} {f : FamMap s n}
    (hB : WfBody Δ I ℓ p Γ B)
    (hk₁ : ℓ ≤ k₁) (hk₂ : ℓ ≤ k₂)
    (hσ : Subst.WellTyped Δ σ Γ Γ')
    (hFX : Δ ∣ Γ' ⊢ F_X ∶ Π̶ I.ofClosed (𝓤 k₁))
    (hFY : Δ ∣ Γ' ⊢ F_Y ∶ Π̶ I.ofClosed (𝓤 k₂))
    (hf : FamMap.WellTyped Δ I F_X F_Y Γ' f)
    (ht : Δ ∣ Γ' ⊢ t₁ ≡ t₂ ∶ B.subst (σ.snoc (p.select F_X F_Y))) :
    Δ ∣ Γ' ⊢ B.act p σ f t₁ ≡ B.act p σ f t₂ ∶ B.subst (σ.snoc (p.select F_Y F_X)) :=
  act_arg_congr_of hB hk₁ hk₂ hσ hFX hFY
    (hB.act_typed hk₁ hk₂ hσ.weaken hFX.weaken_fam hFY.weaken_fam hf.weaken DefEq.var_here) ht

public theorem WfBody.act_id {Δ : Sig s} {I : Tm s 0} {ℓ k : Nat} {p : Polarity}
    {Γ : Ctx s m} {Γ' : Ctx s n} {σ : Subst m n s} {B : Tm s (m + 1)}
    {F t : Tm s n}
    (hB : WfBody Δ I ℓ p Γ B) (hk : ℓ ≤ k)
    (hσ : Subst.WellTyped Δ σ Γ Γ')
    (hF : Δ ∣ Γ' ⊢ F ∶ Π̶ I.ofClosed (𝓤 k))
    (ht : Δ ∣ Γ' ⊢ t ∶ B.subst (σ.snoc F)) :
    Δ ∣ Γ' ⊢ B.act p σ .id t ≡ t ∶ B.subst (σ.snoc F) := by
  induction hB generalizing n with
  | const _ =>
    rw [Tm.act_rename_castSucc]
    exact ht
  | recur _ =>
    simp only [Tm.act_app_var, beq_self_eq_true, ↓reduceIte, Tm.strengthenLast?_rename_castSucc,
      FamMap.apply]
    exact ht
  | @piDep _ p _ A B hA hB ih =>
    cases hstr : (Π̶ (A.rename Ren.castSucc) B).strengthenLast? with
    | some _ =>
      rw [Tm.act_of_strengthenLast? hstr]
      exact ht
    | none =>
      simp only [Tm.act_pi, ← Tm.strengthenLast?_pi_isNone, hstr, Option.isNone_none, ↓reduceIte,
        Tm.act_rename_castSucc, FamMap.weaken]
      simp only [Tm.subst, Tm.rename_castSucc_subst_snoc, Subst.snoc_lift] at ht ⊢
      have hA' := hA.subst hσ
      have hF' := hF.weaken_fam (τ := A.subst σ)
      have hCod := hB.formation hk hσ.lift hF'
      have hbody := ih hσ.lift hF' (DefEq.app_weaken_zero ht)
      exact (DefEq.lam hCod hA' hbody).trans (DefEq.lamη ht).symm
  | @sigmaDep _ p _ A B hA hB ih =>
    cases hstr : (Σ̶ (A.rename Ren.castSucc) B).strengthenLast? with
    | some _ =>
      rw [Tm.act_of_strengthenLast? hstr]
      exact ht
    | none =>
      simp only [Tm.act_sigma, ← Tm.strengthenLast?_sigma_isNone, hstr, Option.isNone_none,
        ↓reduceIte, Tm.act_rename_castSucc]
      simp only [Tm.subst, Tm.rename_castSucc_subst_snoc, Subst.snoc_lift] at ht ⊢
      have hA' := hA.subst hσ
      have hCod := hB.formation hk hσ.lift (hF.weaken_fam (τ := A.subst σ))
      have h1 : Δ ∣ Γ' ⊢ pr₁ t ∶ A.subst σ := DefEq.fst ht
      have h2 : Δ ∣ Γ' ⊢ pr₂ t ∶ B.subst ((σ.extend (pr₁ t)).snoc F) := by
        simpa [Tm.subst_snoc_lift_subst1] using DefEq.snd ht
      have hbody := ih (hσ.extend h1) hF h2
      rw [← Tm.subst_snoc_lift_subst1] at hbody
      exact (DefEq.pair hA' hCod h1 hbody).trans (DefEq.pairη ht).symm
  | @piArr _ p _ B₁ B₂ h₁ h₂ ih₁ ih₂ =>
    cases hstr : (Π̶ B₁ (⇡ B₂)).strengthenLast? with
    | some _ =>
      rw [Tm.act_of_strengthenLast? hstr]
      exact ht
    | none =>
      simp only [Tm.act_pi, ← Tm.strengthenLast?_pi_isNone, hstr, Option.isNone_none, ↓reduceIte,
        Tm.act_weaken_lift, FamMap.weaken]
      simp only [Tm.subst, Tm.weaken_subst] at ht
      simp only [Tm.subst, Tm.weaken_subst, Tm.subst_snoc_weaken]
      let Dom := B₁.subst (σ.snoc F)
      have hDom := h₁.formation hk hσ hF
      have hF' := hF.weaken_fam (τ := Dom)
      have hCod := h₂.formation hk hσ.weaken hF'
      have harg := ih₁ hσ.weaken hF' (DefEq.var_here (by simp [Dom]))
      have happ : Δ ∣ Γ' ∷ Dom ⊢ ⇡ t (B₁.act p.flip σ.weaken .id # 0)
          ≡ ⇡ t # 0 ∶ B₂.subst (σ.weaken.snoc (⇡ F)) := by
        simpa using DefEq.app_weaken_pi_arr ht (by simpa using harg)
      have hbody := (ih₂ hσ.weaken hF' happ.wf_left).trans happ
      exact (DefEq.lam hCod hDom hbody).trans (DefEq.symm (by simpa using DefEq.lamη ht))
  | @sigmaProd _ p _ B₁ B₂ h₁ h₂ ih₁ ih₂ =>
    cases hstr : (Σ̶ B₁ (⇡ B₂)).strengthenLast? with
    | some _ =>
      rw [Tm.act_of_strengthenLast? hstr]
      exact ht
    | none =>
      simp only [Tm.act_sigma, ← Tm.strengthenLast?_sigma_isNone, hstr, Option.isNone_none,
        ↓reduceIte, Tm.act_weaken_extend]
      simp only [Tm.subst, Tm.weaken_subst] at ht ⊢
      have hDom := h₁.formation hk hσ hF
      have hCod := (h₂.formation hk hσ hF).weaken (υ := B₁.subst (σ.snoc F))
      have h1 := ih₁ hσ hF (DefEq.fst ht)
      have h2 := ih₂ hσ hF (by simpa using DefEq.snd ht)
      exact (DefEq.pair hDom hCod h1 (by simpa using h2)).trans (DefEq.pairη ht).symm

private theorem WfBody.act_step1_typed {Δ : Sig s} {I : Tm s 0} {ℓ k₁ k₂ k₃ : Nat} {p : Polarity}
    {Γ : Ctx s m} {Γ' : Ctx s n} {σ : Subst m n s} {B : Tm s (m + 1)}
    {F_X F_Y F_Z t : Tm s n} {f g : FamMap s n}
    (hB : WfBody Δ I ℓ p Γ B) (hk₁ : ℓ ≤ k₁) (hk₂ : ℓ ≤ k₂) (hk₃ : ℓ ≤ k₃)
    (hσ : Subst.WellTyped Δ σ Γ Γ')
    (hFX : Δ ∣ Γ' ⊢ F_X ∶ Π̶ I.ofClosed (𝓤 k₁))
    (hFY : Δ ∣ Γ' ⊢ F_Y ∶ Π̶ I.ofClosed (𝓤 k₂))
    (hFZ : Δ ∣ Γ' ⊢ F_Z ∶ Π̶ I.ofClosed (𝓤 k₃))
    (hf : FamMap.WellTyped Δ I F_X F_Y Γ' f)
    (hg : FamMap.WellTyped Δ I F_Y F_Z Γ' g)
    (ht : Δ ∣ Γ' ⊢ t ∶ B.subst (σ.snoc (p.select F_X F_Z))) :
    Δ ∣ Γ' ⊢ B.act p σ (p.select f g) t ∶ B.subst (σ.snoc F_Y) := by
  cases p with
  | pos => exact hB.act_typed hk₁ hk₂ hσ hFX hFY hf ht
  | neg => exact hB.act_typed hk₂ hk₃ hσ hFY hFZ hg ht

private theorem WfBody.act_step2_arg_congr {Δ : Sig s} {I : Tm s 0} {ℓ k₁ k₂ k₃ : Nat} {p : Polarity}
    {Γ : Ctx s m} {Γ' : Ctx s n} {σ : Subst m n s} {B : Tm s (m + 1)}
    {F_X F_Y F_Z t₁ t₂ : Tm s n} {f g : FamMap s n}
    (hB : WfBody Δ I ℓ p Γ B) (hk₁ : ℓ ≤ k₁) (hk₂ : ℓ ≤ k₂) (hk₃ : ℓ ≤ k₃)
    (hσ : Subst.WellTyped Δ σ Γ Γ')
    (hFX : Δ ∣ Γ' ⊢ F_X ∶ Π̶ I.ofClosed (𝓤 k₁))
    (hFY : Δ ∣ Γ' ⊢ F_Y ∶ Π̶ I.ofClosed (𝓤 k₂))
    (hFZ : Δ ∣ Γ' ⊢ F_Z ∶ Π̶ I.ofClosed (𝓤 k₃))
    (hf : FamMap.WellTyped Δ I F_X F_Y Γ' f)
    (hg : FamMap.WellTyped Δ I F_Y F_Z Γ' g)
    (ht : Δ ∣ Γ' ⊢ t₁ ≡ t₂ ∶ B.subst (σ.snoc F_Y)) :
    Δ ∣ Γ' ⊢ B.act p σ (p.select g f) t₁
      ≡ B.act p σ (p.select g f) t₂
      ∶ B.subst (σ.snoc (p.select F_Z F_X)) := by
  cases p with
  | pos => exact hB.act_arg_congr (F_X := F_Y) (F_Y := F_Z) hk₂ hk₃ hσ hFY hFZ hg ht
  | neg => exact hB.act_arg_congr (F_X := F_X) (F_Y := F_Y) hk₁ hk₂ hσ hFX hFY hf ht

public theorem WfBody.act_comp {Δ : Sig s} {I : Tm s 0} {ℓ k₁ k₂ k₃ : Nat} {p : Polarity}
    {Γ : Ctx s m} {Γ' : Ctx s n} {σ : Subst m n s} {B : Tm s (m + 1)}
    {F_X F_Y F_Z t : Tm s n} {f g : FamMap s n}
    (hB : WfBody Δ I ℓ p Γ B)
    (hk₁ : ℓ ≤ k₁) (hk₂ : ℓ ≤ k₂) (hk₃ : ℓ ≤ k₃)
    (hσ : Subst.WellTyped Δ σ Γ Γ')
    (hFX : Δ ∣ Γ' ⊢ F_X ∶ Π̶ I.ofClosed (𝓤 k₁))
    (hFY : Δ ∣ Γ' ⊢ F_Y ∶ Π̶ I.ofClosed (𝓤 k₂))
    (hFZ : Δ ∣ Γ' ⊢ F_Z ∶ Π̶ I.ofClosed (𝓤 k₃))
    (hf : FamMap.WellTyped Δ I F_X F_Y Γ' f)
    (hg : FamMap.WellTyped Δ I F_Y F_Z Γ' g)
    (ht : Δ ∣ Γ' ⊢ t ∶ B.subst (σ.snoc (p.select F_X F_Z))) :
    Δ ∣ Γ' ⊢ B.act p σ (p.select g f) (B.act p σ (p.select f g) t)
      ≡ B.act p σ (g.comp f) t
      ∶ B.subst (σ.snoc (p.select F_Z F_X)) := by
  induction hB generalizing n with
  | const _ =>
    exact act_comp_of_strengthenLast? (Tm.strengthenLast?_rename_castSucc _) ht
  | recur ha =>
    simp only [Polarity.select_pos, Tm.subst, Subst.snoc_last, Tm.rename_castSucc_subst_snoc] at ht ⊢
    simp only [Tm.act_app_var, beq_self_eq_true, ↓reduceIte, Tm.strengthenLast?_rename_castSucc,
      FamMap.apply]
    have ha' := ha.subst hσ
    rw [Tm.ofClosed_subst] at ha'
    exact hg.apply ha' (hf.apply ha' ht)
  | @piDep _ p _ A B hA hB ih =>
    cases hstr : (Π̶ (A.rename Ren.castSucc) B).strengthenLast? with
    | some _ => exact act_comp_of_strengthenLast? hstr ht
    | none =>
      simp only [Tm.act_pi, ← Tm.strengthenLast?_pi_isNone, hstr, Option.isNone_none, ↓reduceIte,
        Tm.act_rename_castSucc, Polarity.select_fam_weaken, FamMap.weaken]
      simp only [Tm.subst, Tm.rename_castSucc_subst_snoc, Subst.snoc_lift,
        Polarity.select_weaken] at ht ⊢
      have hA' := hA.subst hσ
      have hFX' := hFX.weaken_fam (τ := A.subst σ)
      have hFY' := hFY.weaken_fam (τ := A.subst σ)
      have hFZ' := hFZ.weaken_fam (τ := A.subst σ)
      have hCodOut := hB.formation_select (q := p) hk₃ hk₁ hσ.lift hFZ' hFX'
      have happ := DefEq.app_weaken_zero ht
      have hM := hB.act_step1_typed hk₁ hk₂ hk₃ hσ.lift hFX' hFY' hFZ' hf.weaken hg.weaken happ
      have hstep1 := hB.act_step2_arg_congr hk₁ hk₂ hk₃ hσ.lift hFX' hFY' hFZ'
        hf.weaken hg.weaken (DefEq.lamβ_weaken_zero hM)
      have hstep2 := ih hσ.lift hFX' hFY' hFZ' hf.weaken hg.weaken happ
      exact DefEq.lam hCodOut hA' (hstep1.trans hstep2)
  | @sigmaDep _ p _ A B hA hB ih =>
    cases hstr : (Σ̶ (A.rename Ren.castSucc) B).strengthenLast? with
    | some _ => exact act_comp_of_strengthenLast? hstr ht
    | none =>
      simp only [Tm.act_sigma, ← Tm.strengthenLast?_sigma_isNone, hstr, Option.isNone_none,
        ↓reduceIte, Tm.act_rename_castSucc]
      simp only [Tm.subst, Tm.rename_castSucc_subst_snoc, Subst.snoc_lift,
        Polarity.select_weaken] at ht ⊢
      have hA' := hA.subst hσ
      have hFX' := hFX.weaken_fam (τ := A.subst σ)
      have hFY' := hFY.weaken_fam (τ := A.subst σ)
      have hFZ' := hFZ.weaken_fam (τ := A.subst σ)
      have hCodMid := hB.formation hk₂ hσ.lift hFY'
      have hCodOut := hB.formation_select (q := p) hk₃ hk₁ hσ.lift hFZ' hFX'
      have h1 : Δ ∣ Γ' ⊢ pr₁ t ∶ A.subst σ := DefEq.fst ht
      have h2 : Δ ∣ Γ' ⊢ pr₂ t ∶ B.subst ((σ.extend (pr₁ t)).snoc (p.select F_X F_Z)) := by
        simpa using DefEq.snd ht
      let M := B.act p (σ.extend (pr₁ t)) (p.select f g) (pr₂ t)
      let t₁ := ⸨ pr₁ t , M ⸩
      have hM : Δ ∣ Γ' ⊢ M ∶ (B.subst (σ.lift.snoc (⇡ F_Y))) [/ pr₁ t ] := by
        rw [Tm.subst_snoc_lift_subst1]
        exact hB.act_step1_typed hk₁ hk₂ hk₃ (hσ.extend h1) hFX hFY hFZ hf hg h2
      have hfst : Δ ∣ Γ' ⊢ pr₁ t₁ ≡ pr₁ t ∶ A.subst σ := DefEq.fstβ h1 hM
      have hMidEq := DefEq.subst1_congr hA' DefEq.u hCodMid hfst.symm
      have hsnd := (DefEq.sndβ h1 hM).conv hMidEq
      let MidTy := B.subst (σ.lift.snoc (⇡ F_Y))
      have hN := hB.act_step2_arg_congr hk₁ hk₂ hk₃ (Subst.WellTyped.weaken hσ.lift)
        (hFX'.weaken_fam (τ := MidTy)) (hFY'.weaken_fam (τ := MidTy))
        (hFZ'.weaken_fam (τ := MidTy)) hf.weaken.weaken hg.weaken.weaken
        (DefEq.var_here (by simp [MidTy]))
      have hstep1 : Δ ∣ Γ' ⊢
          B.act p (σ.extend (pr₁ t₁)) (p.select g f) (pr₂ t₁)
          ≡ B.act p (σ.extend (pr₁ t)) (p.select g f) M
          ∶ (B.subst (σ.lift.snoc (p.select (⇡ F_Z) (⇡ F_X)))) [/ pr₁ t₁ ] := by
        have hN' : Δ ∣ Γ' ∷ A.subst σ ∷ MidTy
            ⊢ B.act p σ.lift.weaken (p.select g.weaken.weaken f.weaken.weaken) # 0
            ∶ ⇡ (B.subst (σ.lift.snoc (p.select (⇡ F_Z) (⇡ F_X)))) := by
          simpa using hN
        have h := DefEq.subst2_congr hA' hCodMid hCodOut.weaken hN' hfst hsnd
        simp only [Tm.subst2, Tm.act_subst, Polarity.select_fam_subst,
          Subst.lift_weaken_comp_double, FamMap.weaken_weaken_subst_double,
          Tm.subst_snoc_weaken, Polarity.select_weaken, Tm.subst_subst, Subst.snoc_comp] at h
        simpa [Subst.double] using h
      have hOutEq := DefEq.subst1_congr hA' DefEq.u hCodOut hfst.symm
      have hstep2 : Δ ∣ Γ' ⊢
          B.act p (σ.extend (pr₁ t)) (p.select g f) M
          ≡ B.act p (σ.extend (pr₁ t)) (g.comp f) (pr₂ t)
          ∶ (B.subst (σ.lift.snoc (p.select (⇡ F_Z) (⇡ F_X)))) [/ pr₁ t₁ ] := by
        have h : Δ ∣ Γ' ⊢ B.act p (σ.extend (pr₁ t)) (p.select g f) M
            ≡ B.act p (σ.extend (pr₁ t)) (g.comp f) (pr₂ t)
            ∶ (B.subst (σ.lift.snoc (p.select (⇡ F_Z) (⇡ F_X)))) [/ pr₁ t ] := by
          simpa using ih (hσ.extend h1) hFX hFY hFZ hf hg h2
        exact h.conv hOutEq
      exact DefEq.pair hA' hCodOut hfst (hstep1.trans hstep2)
  | @piArr _ p _ B₁ B₂ h₁ h₂ ih₁ ih₂ =>
    cases hstr : (Π̶ B₁ (⇡ B₂)).strengthenLast? with
    | some _ => exact act_comp_of_strengthenLast? hstr ht
    | none =>
      simp only [Tm.act_pi, ← Tm.strengthenLast?_pi_isNone, hstr, Option.isNone_none, ↓reduceIte,
        Tm.act_weaken_lift, Polarity.select_fam_weaken, FamMap.weaken]
      simp only [Tm.subst, Tm.weaken_subst] at ht
      simp only [Tm.subst, Tm.weaken_subst, Tm.subst_snoc_weaken, Polarity.select_weaken]
      let DomOut := B₁.subst (σ.snoc (p.select F_Z F_X))
      let DomMid := B₁.subst (σ.snoc F_Y)
      have hDomOut := h₁.formation_select (q := p) hk₃ hk₁ hσ hFZ hFX
      have hFX_o := hFX.weaken_fam (τ := DomOut)
      have hFY_o := hFY.weaken_fam (τ := DomOut)
      have hFZ_o := hFZ.weaken_fam (τ := DomOut)
      have hCodOut := h₂.formation_select (q := p) hk₃ hk₁ hσ.weaken hFZ_o hFX_o
      -- Type M in Γ' ∷ DomMid
      have hFX_m := hFX.weaken_fam (τ := DomMid)
      have hFY_m := hFY.weaken_fam (τ := DomMid)
      have hFZ_m := hFZ.weaken_fam (τ := DomMid)
      have harg_m := h₁.act_step2_arg_congr hk₁ hk₂ hk₃ hσ.weaken hFX_m hFY_m hFZ_m
        hf.weaken hg.weaken (DefEq.var_here (by simp [DomMid]))
      have happ_m : Δ ∣ Γ' ∷ DomMid ⊢
          ⇡ t (B₁.act p.flip σ.weaken (p.select f.weaken g.weaken) # 0)
          ∶ B₂.subst (σ.weaken.snoc (p.select (⇡ F_X) (⇡ F_Z))) := by
        simpa using DefEq.app_weaken_pi_arr ht (by simpa using harg_m)
      let M := B₂.act p σ.weaken (p.select f.weaken g.weaken)
        (⇡ t (B₁.act p.flip σ.weaken (p.select f.weaken g.weaken) # 0))
      have hM : Δ ∣ Γ' ∷ DomMid ⊢ M ∶ B₂.subst (σ.weaken.snoc (⇡ F_Y)) :=
        h₂.act_step1_typed hk₁ hk₂ hk₃ hσ.weaken hFX_m hFY_m hFZ_m hf.weaken hg.weaken happ_m
      -- Now work in Γ' ∷ DomOut
      have h0_o : Δ ∣ Γ' ∷ DomOut ⊢ # 0 ∶ B₁.subst (σ.weaken.snoc (p.flip.select (⇡ F_X) (⇡ F_Z))) :=
        DefEq.var_here (by simp [DomOut])
      let u := B₁.act p.flip σ.weaken (p.select g.weaken f.weaken) # 0
      have hu : Δ ∣ Γ' ∷ DomOut ⊢ u ∶ ⇡ DomMid := by
        simpa [u, DomMid] using h₁.act_step1_typed hk₁ hk₂ hk₃ hσ.weaken hFX_o hFY_o hFZ_o
          hf.weaken hg.weaken h0_o
      have hβ : Δ ∣ Γ' ∷ DomOut ⊢ ⇡ (ƛ M) u ≡
          B₂.act p σ.weaken (p.select f.weaken g.weaken)
            (⇡ t (B₁.act p.flip σ.weaken (p.select f.weaken g.weaken) u))
          ∶ B₂.subst (σ.weaken.snoc (⇡ F_Y)) := by
        have h := DefEq.lamβ_weaken_app (by simpa using hM : Δ ∣ Γ' ∷ DomMid ⊢ M ∶ ⇡ (B₂.subst (σ.snoc F_Y))) hu
        rw [Tm.weaken_head, Tm.subst_snoc_weaken] at h
        simp only [M, Tm.subst, Tm.act_subst, Subst.weaken_comp_head, Tm.weaken_head,
          ← Polarity.select_fam_weaken, FamMap.weaken_subst_head] at h
        rw [Polarity.select_fam_weaken] at h
        simpa [M, Subst.head] using h
      have hstep1 := h₂.act_step2_arg_congr hk₁ hk₂ hk₃ hσ.weaken hFX_o hFY_o hFZ_o
        hf.weaken hg.weaken hβ
      have harg_comp := ih₁ hσ.weaken hFX_o hFY_o hFZ_o hf.weaken hg.weaken h0_o
      have happ_o : Δ ∣ Γ' ∷ DomOut ⊢
          ⇡ t (B₁.act p.flip σ.weaken (p.select f.weaken g.weaken) u)
          ≡ ⇡ t (B₁.act p.flip σ.weaken (g.weaken.comp f.weaken) # 0)
          ∶ B₂.subst (σ.weaken.snoc (p.select (⇡ F_X) (⇡ F_Z))) := by
        simpa using DefEq.app_weaken_pi_arr ht (by simpa using harg_comp)
      have hstep2 := ih₂ hσ.weaken hFX_o hFY_o hFZ_o hf.weaken hg.weaken happ_o.wf_left
      have hstep3 := h₂.act_arg_congr hk₁ hk₃ hσ.weaken hFX_o hFZ_o (hg.comp hf).weaken happ_o
      exact DefEq.lam hCodOut hDomOut (hstep1.trans (hstep2.trans hstep3))
  | @sigmaProd _ p _ B₁ B₂ h₁ h₂ ih₁ ih₂ =>
    cases hstr : (Σ̶ B₁ (⇡ B₂)).strengthenLast? with
    | some _ => exact act_comp_of_strengthenLast? hstr ht
    | none =>
      simp only [Tm.act_sigma, ← Tm.strengthenLast?_sigma_isNone, hstr, Option.isNone_none,
        ↓reduceIte, Tm.act_weaken_extend]
      simp only [Tm.subst, Tm.weaken_subst] at ht ⊢
      have hDomOut := h₁.formation_select (q := p) hk₃ hk₁ hσ hFZ hFX
      have hCodOut := (h₂.formation_select (q := p) hk₃ hk₁ hσ hFZ hFX).weaken
        (υ := B₁.subst (σ.snoc (p.select F_Z F_X)))
      have hM₁ := h₁.act_step1_typed hk₁ hk₂ hk₃ hσ hFX hFY hFZ hf hg (DefEq.fst ht)
      have hM₂ := h₂.act_step1_typed hk₁ hk₂ hk₃ hσ hFX hFY hFZ hf hg (by simpa using DefEq.snd ht)
      have hfst : Δ ∣ Γ' ⊢
          pr₁ ⸨ B₁.act p σ (p.select f g) (pr₁ t) , B₂.act p σ (p.select f g) (pr₂ t) ⸩
          ≡ B₁.act p σ (p.select f g) (pr₁ t) ∶ B₁.subst (σ.snoc F_Y) := by
        simpa using DefEq.fstβ (υ := ⇡ (B₂.subst (σ.snoc F_Y))) hM₁ (by simpa using hM₂)
      have hsnd : Δ ∣ Γ' ⊢
          pr₂ ⸨ B₁.act p σ (p.select f g) (pr₁ t) , B₂.act p σ (p.select f g) (pr₂ t) ⸩
          ≡ B₂.act p σ (p.select f g) (pr₂ t) ∶ B₂.subst (σ.snoc F_Y) := by
        simpa using DefEq.sndβ (υ := ⇡ (B₂.subst (σ.snoc F_Y))) hM₁ (by simpa using hM₂)
      have hc₁ := (h₁.act_step2_arg_congr hk₁ hk₂ hk₃ hσ hFX hFY hFZ hf hg hfst).trans
        (ih₁ hσ hFX hFY hFZ hf hg (DefEq.fst ht))
      have hc₂ := (h₂.act_step2_arg_congr hk₁ hk₂ hk₃ hσ hFX hFY hFZ hf hg hsnd).trans
        (ih₂ hσ hFX hFY hFZ hf hg (by simpa using DefEq.snd ht))
      exact DefEq.pair hDomOut hCodOut hc₁ (by simpa using hc₂)

public theorem WfBody.act_cancel {Δ : Sig s} {I : Tm s 0} {ℓ k₁ k₂ : Nat} {p : Polarity}
    {Γ : Ctx s m} {Γ' : Ctx s n} {σ : Subst m n s} {B : Tm s (m + 1)}
    {F_X F_Y t : Tm s n} {f g : FamMap s n}
    (hB : WfBody Δ I ℓ p Γ B)
    (hk₁ : ℓ ≤ k₁) (hk₂ : ℓ ≤ k₂)
    (hσ : Subst.WellTyped Δ σ Γ Γ')
    (hFX : Δ ∣ Γ' ⊢ F_X ∶ Π̶ I.ofClosed (𝓤 k₁))
    (hFY : Δ ∣ Γ' ⊢ F_Y ∶ Π̶ I.ofClosed (𝓤 k₂))
    (hf : FamMap.WellTyped Δ I F_X F_Y Γ' f)
    (hg : FamMap.WellTyped Δ I F_Y F_X Γ' g)
    (hcancel : FamMap.EqOn Δ I F_X F_X Γ' (g.comp f) .id)
    (ht : Δ ∣ Γ' ⊢ t ∶ B.subst (σ.snoc F_X)) :
    Δ ∣ Γ' ⊢ B.act p σ (p.select g f) (B.act p σ (p.select f g) t)
      ≡ t ∶ B.subst (σ.snoc F_X) := by
  have ht' : Δ ∣ Γ' ⊢ t ∶ B.subst (σ.snoc (p.select F_X F_X)) := by
    rwa [Polarity.select_same]
  have h₁ := hB.act_comp hk₁ hk₂ hk₁ hσ hFX hFY hFX hf hg ht'
  have h₂ := hB.act_map_congr hk₁ hk₁ hσ hFX hFX hcancel ht'
  have h₃ := hB.act_id hk₁ hσ hFX ht
  rw [Polarity.select_same] at h₁ h₂
  exact h₁.trans (h₂.trans h₃)

end FunctorialAction

-- ============================================================================
-- Section 5: Inductive Declaration, Eliminator, and Elim-β / Elim-η Metatheory
-- ============================================================================

section InductiveMetatheory

private theorem Sig.muFam_app_eq {Δ : Sig s} {Γ : Ctx s n} {c : Fin s} {a : Tm s n}
    (ha : Δ ∣ Γ ⊢ a ∶ Δ[c].indexTy) :
    Δ ∣ Γ ⊢ (ƛ (μ c # 0)) a ≡ μ c a ∶ 𝓤 Δ[c].level :=
  DefEq.lamβ (Sig.mu_var_typed Δ Γ c) ha

private theorem Sig.total_app_eq {Δ : Sig s} {Γ : Ctx s n} {c : Fin s} {P : Tm s (n + 2)}
    {a : Tm s n} {m : Nat}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 m)
    (ha : Δ ∣ Γ ⊢ a ∶ Δ[c].indexTy) :
    Δ ∣ Γ ⊢ Δ[c].total P a ≡ Σ̶ (μ c a) (P.subst (Subst.single a).lift)
      ∶ 𝓤 (max Δ[c].level m) :=
  DefEq.lamβ (DefEq.sigma (Sig.mu_var_typed Δ Γ c) hP) ha

private theorem Sig.weakenUnder2_motive {Δ : Sig s} {c : Fin s} {Γ : Ctx s n}
    {P : Tm s (n + 2)} {τ : Tm s n} {υ : Tm s (n + 1)} {m : Nat}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 m) :
    Δ ∣ Γ ∷ τ ∷ υ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P.weakenUnder2 ∶ 𝓤 m := by
  have hr₁ : Ren.WellTyped (Ren.succ.comp Ren.succ).lift (Γ ∷ Δ[c].indexTy)
      (Γ ∷ τ ∷ υ ∷ Δ[c].indexTy) :=
    Ren.WellTyped.lift_eq (Ren.WellTyped.succ_succ _ _) (Decl.indexTy_rename _ _)
  simpa [Tm.weakenUnder2] using hP.rename (hr₁.lift_eq rfl)

private theorem Decl.weaken_weaken_total (D : Decl s) (P : Tm s (n + 2)) :
    ⇡ ⇡ (D.total P) = D.total P.weakenUnder2 := by
  simp [Decl.total, Tm.weaken, Tm.weakenUnder2, Ren.lift_comp]

public theorem Sig.muFam_typed {Δ : Sig s} (hΔ : ⊢ Δ) (c : Fin s) {Γ : Ctx s n} :
    Δ ∣ Γ ⊢ ƛ (μ c # 0) ∶ Π̶ Δ[c].indexTy (𝓤 Δ[c].level) :=
  DefEq.lam DefEq.u (Sig.indexTy_typed hΔ c) (Sig.mu_var_typed Δ Γ c)

public theorem Sig.total_typed {Δ : Sig s} (hΔ : ⊢ Δ) (c : Fin s)
    {Γ : Ctx s n} {P : Tm s (n + 2)} {m : Nat}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 m) :
    Δ ∣ Γ ⊢ Δ[c].total P ∶ Π̶ Δ[c].indexTy (𝓤 (max Δ[c].level m)) :=
  DefEq.lam DefEq.u (Sig.indexTy_typed hΔ c) (DefEq.sigma (Sig.mu_var_typed Δ Γ c) hP)

public theorem FamMap.WellTyped.down {Δ : Sig s} {c : Fin s} {Γ : Ctx s n}
    {P : Tm s (n + 2)} {m : Nat}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 m) :
    FamMap.WellTyped Δ Δ[c].index (Δ[c].total P) (ƛ (μ c # 0)) Γ .down := by
  let Γ' := Γ ∷ Δ[c].indexTy ∷ (⇡ (Δ[c].total P)) # 0
  have h1 : Δ ∣ Γ' ⊢ # 1 ∶ Δ[c].indexTy := by
    have hv := DefEq.var (Δ := Δ) (LookupCtx.there (υ := (⇡ (Δ[c].total P)) # 0)
      (.here (Γ := Γ) (τ := Δ[c].indexTy)))
    rwa [Decl.indexTy_weaken, Decl.indexTy_weaken] at hv
  have h0 : Δ ∣ Γ' ⊢ # 0 ∶ Δ[c].total P.weakenUnder2 # 1 := by
    have hv := DefEq.var (Δ := Δ) (LookupCtx.here (Γ := Γ ∷ Δ[c].indexTy) (τ := (⇡ (Δ[c].total P)) # 0))
    have hty : ⇡ ((⇡ (Δ[c].total P)) # 0) = Δ[c].total P.weakenUnder2 # 1 := by
      rw [← Decl.weaken_weaken_total]; rfl
    rwa [hty] at hv
  have htot := Sig.total_app_eq (Sig.weakenUnder2_motive hP) h1
  simpa [FamMap.WellTyped, FamMap.EqOn, Γ', Decl.indexTy, Tm.weaken] using
    (DefEq.fst (h0.conv htot)).conv (Sig.muFam_app_eq h1).symm

private theorem FamMap.up_setup {Δ : Sig s} {c : Fin s} {Γ : Ctx s n}
    {P : Tm s (n + 2)} {rec : Tm s n}
    (hrec : Δ ∣ Γ ⊢ rec ∶ Π̶ Δ[c].indexTy (Π̶ (μ c # 0) P)) :
    let Γ' := Γ ∷ Δ[c].indexTy ∷ (⇡ (ƛ (μ c # 0))) # 0
    (Δ ∣ Γ' ⊢ # 1 ∶ Δ[c].indexTy) ∧
    (Δ ∣ Γ' ⊢ # 0 ∶ μ c # 1) ∧
    (Δ ∣ Γ' ⊢ (⇡ ⇡ rec) # 1 # 0 ∶ (P.weakenUnder2.subst (Subst.single # 1).lift) [/ # 0 ]) := by
  let Γ' := Γ ∷ Δ[c].indexTy ∷ (⇡ (ƛ (μ c # 0))) # 0
  have h1 : Δ ∣ Γ' ⊢ # 1 ∶ Δ[c].indexTy := by
    have hv := DefEq.var (Δ := Δ) (LookupCtx.there (υ := (⇡ (ƛ (μ c # 0))) # 0)
      (.here (Γ := Γ) (τ := Δ[c].indexTy)))
    rwa [Decl.indexTy_weaken, Decl.indexTy_weaken] at hv
  have h0_fam : Δ ∣ Γ' ⊢ # 0 ∶ (ƛ (μ c # 0)) # 1 := by
    simpa [Γ', Tm.weaken] using
      DefEq.var (Δ := Δ) (LookupCtx.here (Γ := Γ ∷ Δ[c].indexTy) (τ := (⇡ (ƛ (μ c # 0))) # 0))
  have h0 : Δ ∣ Γ' ⊢ # 0 ∶ μ c # 1 := h0_fam.conv (Sig.muFam_app_eq h1)
  have hrec' : Δ ∣ Γ' ⊢ ⇡ ⇡ rec ∶ Π̶ Δ[c].indexTy (Π̶ (μ c # 0) P.weakenUnder2) := by
    simpa [Tm.weaken, Tm.weakenUnder2, Ren.lift_comp] using hrec.weaken.weaken
  have happ : Δ ∣ Γ' ⊢ (⇡ ⇡ rec) # 1 # 0 ∶ (P.weakenUnder2.subst (Subst.single # 1).lift) [/ # 0 ] :=
    DefEq.app (by simpa [Tm.subst1] using DefEq.app hrec' h1) h0
  exact ⟨h1, h0, happ⟩

public theorem FamMap.WellTyped.up {Δ : Sig s} {c : Fin s} {Γ : Ctx s n}
    {P : Tm s (n + 2)} {rec : Tm s n} {m : Nat}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 m)
    (hrec : Δ ∣ Γ ⊢ rec ∶ Π̶ Δ[c].indexTy (Π̶ (μ c # 0) P)) :
    FamMap.WellTyped Δ Δ[c].index (ƛ (μ c # 0)) (Δ[c].total P) Γ (.up rec) := by
  obtain ⟨h1, h0, happ⟩ := FamMap.up_setup hrec
  have hP' := Sig.weakenUnder2_motive (τ := Δ[c].indexTy) (υ := (⇡ (ƛ (μ c # 0))) # 0) hP
  have hP_1 : Δ ∣ _ ∷ μ c # 1 ⊢ P.weakenUnder2.subst (Subst.single # 1).lift ∶ 𝓤 m :=
    hP'.subst (Subst.WellTyped.lift_eq (Subst.WellTyped.single h1) rfl)
  have hpair := DefEq.pair (DefEq.mu h1) hP_1 h0 happ
  simpa [FamMap.WellTyped, FamMap.EqOn, Decl.indexTy, Decl.weaken_weaken_total] using
    hpair.conv (Sig.total_app_eq hP' h1).symm

public theorem FamMap.EqOn.down_comp_up {Δ : Sig s} {c : Fin s} {Γ : Ctx s n}
    {P : Tm s (n + 2)} {rec : Tm s n}
    (hrec : Δ ∣ Γ ⊢ rec ∶ Π̶ Δ[c].indexTy (Π̶ (μ c # 0) P)) :
    FamMap.EqOn Δ Δ[c].index (ƛ (μ c # 0)) (ƛ (μ c # 0)) Γ (FamMap.down.comp (.up rec)) .id := by
  obtain ⟨h1, h0, happ⟩ := FamMap.up_setup hrec
  simpa [FamMap.EqOn, Decl.indexTy, Tm.weaken] using
    (DefEq.fstβ h0 happ).conv (Sig.muFam_app_eq h1).symm

private theorem Subst.WellTyped.index (Δ : Sig s) (c : Fin s) {Γ : Ctx s n} {j : Tm s n}
    (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy) :
    Subst.WellTyped Δ (Subst.nil.extend j) (∅ ∷ Δ[c].index) Γ := by
  refine Subst.WellTyped.nil.extend ?_
  have hnil : (Subst.nil : Subst 0 n s) = Subst.ren Ren.elim0 := funext fun i => i.elim0
  rw [hnil, ← Tm.rename_eq_subst]
  exact hj

public theorem Sig.argTy_typed {Δ : Sig s} (hΔ : ⊢ Δ) (c : Fin s) (k : Fin Δ[c].arity)
    {Γ : Ctx s n} {j : Tm s n} (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy) :
    Δ ∣ Γ ⊢ Δ[c].body k [/ ƛ (μ c # 0) , j ] ∶ 𝓤 Δ[c].level := by
  rw [Sig.decl_body_subst2, ← Subst.snoc_extend_nil]
  exact (Sig.decl_body_wf hΔ c k).formation le_rfl (Subst.WellTyped.index Δ c hj)
    (Sig.muFam_typed hΔ c)

public theorem Sig.totalBody_typed {Δ : Sig s} (hΔ : ⊢ Δ) (c : Fin s) (k : Fin Δ[c].arity)
    {Γ : Ctx s n} {P : Tm s (n + 2)} {j : Tm s n} {m : Nat}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 m)
    (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy) :
    Δ ∣ Γ ⊢ Δ[c].body k [/ Δ[c].total P , j ] ∶ 𝓤 (max Δ[c].level m) := by
  rw [Sig.decl_body_subst2, ← Subst.snoc_extend_nil]
  exact (Sig.decl_body_wf hΔ c k).formation (Nat.le_max_left _ _) (Subst.WellTyped.index Δ c hj)
    (Sig.total_typed hΔ c hP)

public theorem Sig.down_typed {Δ : Sig s} (hΔ : ⊢ Δ) (c : Fin s) (k : Fin Δ[c].arity)
    {Γ : Ctx s n} {P : Tm s (n + 2)} {j y : Tm s n} {m : Nat}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 m)
    (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy)
    (hy : Δ ∣ Γ ⊢ y ∶ Δ[c].body k [/ Δ[c].total P , j ]) :
    Δ ∣ Γ ⊢ Δ[c].down k j y ∶ Δ[c].body k [/ ƛ (μ c # 0) , j ] := by
  rw [Sig.decl_body_subst2, ← Subst.snoc_extend_nil] at hy ⊢
  exact (Sig.decl_body_wf hΔ c k).act_typed (Nat.le_max_left _ _) le_rfl
    (Subst.WellTyped.index Δ c hj) (Sig.total_typed hΔ c hP) (Sig.muFam_typed hΔ c)
    (FamMap.WellTyped.down hP) hy

public theorem Sig.methodTy_typed {Δ : Sig s} (hΔ : ⊢ Δ) (c : Fin s) (k : Fin Δ[c].arity)
    {Γ : Ctx s n} {P : Tm s (n + 2)} {m : Nat}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 m) :
    Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ])
      ⊢ Δ[c].methodTy k P ∶ 𝓤 m := by
  let Γ' := Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ])
  have hP' := Sig.weakenUnder2_motive (τ := Δ[c].indexTy)
    (υ := Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) hP
  have h1 : Δ ∣ Γ' ⊢ # 1 ∶ Δ[c].indexTy := by
    simpa [Γ'] using DefEq.var (.there (.here (Γ := Γ) (τ := Δ[c].indexTy)))
  have h0 : Δ ∣ Γ' ⊢ # 0 ∶ Δ[c].body k [/ Δ[c].total P.weakenUnder2 , # 1 ] := by
    have hv := DefEq.var (Δ := Δ) (LookupCtx.here (Γ := Γ ∷ Δ[c].indexTy)
      (τ := Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]))
    have hty : ⇡ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ])
        = Δ[c].body k [/ Δ[c].total P.weakenUnder2 , # 1 ] := by
      rw [Tm.weaken, Tm.rename_eq_subst, Tm.subst2_subst, ← Subst.ren_lift, ← Subst.ren_lift,
        ← Tm.rename_eq_subst]
      have hbody : (Δ[c].body k : Tm s (n + 1 + 2)).rename Ren.succ.lift.lift = Δ[c].body k := by
        rw [Tm.rename_eq_subst, Subst.ren_lift, Subst.ren_lift, Sig.decl_body_subst]
      rw [hbody, ← Tm.rename_eq_subst, ← Tm.weaken, Decl.weaken_weaken_total]
      rfl
    rwa [hty] at hv
  have hdown : Δ ∣ Γ' ⊢ Δ[c].down k # 1 # 0 ∶ Δ[c].body k [/ ƛ (μ c # 0) , # 1 ] :=
    Sig.down_typed hΔ c k hP' h1 h0
  exact DefEq.subst2 hP' h1 (DefEq.ctor h1 hdown)

public theorem Sig.up_typed {Δ : Sig s} (hΔ : ⊢ Δ) (c : Fin s) (k : Fin Δ[c].arity)
    {Γ : Ctx s n} {P : Tm s (n + 2)} {e : Fin Δ[c].arity → Tm s (n + 2)}
    {j u : Tm s n} {m : Nat}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 m)
    (he : ∀ k', Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k' [/ ⇡ (Δ[c].total P) , # 0 ])
      ⊢ e k' ∶ Δ[c].methodTy k' P)
    (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy)
    (hu : Δ ∣ Γ ⊢ u ∶ Δ[c].body k [/ ƛ (μ c # 0) , j ]) :
    Δ ∣ Γ ⊢ Δ[c].up k e j u ∶ Δ[c].body k [/ Δ[c].total P , j ] := by
  have hrec := DefEq.recursor_typed (Sig.indexTy_typed hΔ c) hP he
  rw [Sig.decl_body_subst2, ← Subst.snoc_extend_nil] at hu ⊢
  exact (Sig.decl_body_wf hΔ c k).act_typed le_rfl (Nat.le_max_left _ _)
    (Subst.WellTyped.index Δ c hj) (Sig.muFam_typed hΔ c) (Sig.total_typed hΔ c hP)
    (FamMap.WellTyped.up hP hrec) hu

public theorem Sig.down_up_cancel {Δ : Sig s} (hΔ : ⊢ Δ) (c : Fin s) (k : Fin Δ[c].arity)
    {Γ : Ctx s n} {P : Tm s (n + 2)} {e : Fin Δ[c].arity → Tm s (n + 2)}
    {j u : Tm s n} {m : Nat}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 m)
    (he : ∀ k', Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k' [/ ⇡ (Δ[c].total P) , # 0 ])
      ⊢ e k' ∶ Δ[c].methodTy k' P)
    (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy)
    (hu : Δ ∣ Γ ⊢ u ∶ Δ[c].body k [/ ƛ (μ c # 0) , j ]) :
    Δ ∣ Γ ⊢ Δ[c].down k j (Δ[c].up k e j u) ≡ u ∶ Δ[c].body k [/ ƛ (μ c # 0) , j ] := by
  have hrec := DefEq.recursor_typed (Sig.indexTy_typed hΔ c) hP he
  rw [Sig.decl_body_subst2, ← Subst.snoc_extend_nil] at hu ⊢
  exact (Sig.decl_body_wf hΔ c k).act_cancel le_rfl (Nat.le_max_left _ _)
    (Subst.WellTyped.index Δ c hj) (Sig.muFam_typed hΔ c) (Sig.total_typed hΔ c hP)
    (FamMap.WellTyped.up hP hrec) (FamMap.WellTyped.down hP)
    (FamMap.EqOn.down_comp_up hrec) hu

public theorem Sig.ctorβ_rhs_typed {Δ : Sig s} (hΔ : ⊢ Δ) (c : Fin s) (k : Fin Δ[c].arity)
    {Γ : Ctx s n} {P : Tm s (n + 2)} {e : Fin Δ[c].arity → Tm s (n + 2)}
    {j u : Tm s n} {m : Nat}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 m)
    (he : ∀ k', Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k' [/ ⇡ (Δ[c].total P) , # 0 ])
      ⊢ e k' ∶ Δ[c].methodTy k' P)
    (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy)
    (hu : Δ ∣ Γ ⊢ u ∶ Δ[c].body k [/ ƛ (μ c # 0) , j ]) :
    Δ ∣ Γ ⊢ e k [/ j , Δ[c].up k e j u ] ∶ P [/ j , Tm.ctor c k u ] := by
  have hup : Δ ∣ Γ ⊢ Δ[c].up k e j u ∶ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) [/ j ] := by
    simpa [Tm.subst1] using Sig.up_typed hΔ c k hP he hj hu
  have hsub : Δ ∣ Γ ⊢ e k [/ j , Δ[c].up k e j u ]
      ∶ P [/ j , Tm.ctor c k (Δ[c].down k j (Δ[c].up k e j u)) ] := by
    have h := DefEq.subst2 (he k) hj hup
    have hty : (Δ[c].methodTy k P) [/ j , Δ[c].up k e j u ]
        = P [/ j , Tm.ctor c k (Δ[c].down k j (Δ[c].up k e j u)) ] := by
      rw [Decl.methodTy, Tm.subst2, Tm.subst2_subst, Tm.weakenUnder2_subst_double]
      simp [Decl.etaMethods]
    rwa [hty] at h
  have hctor : Δ ∣ Γ ⊢ Tm.ctor c k (Δ[c].down k j (Δ[c].up k e j u)) ≡ Tm.ctor c k u ∶ μ c j :=
    DefEq.ctor hj (Sig.down_up_cancel hΔ c k hP he hj hu)
  have hPeq : Δ ∣ Γ ⊢ P [/ j , Tm.ctor c k (Δ[c].down k j (Δ[c].up k e j u)) ]
      ≡ P [/ j , Tm.ctor c k u ] ∶ 𝓤 m := by
    have hPj : Δ ∣ Γ ∷ μ c j ⊢ P.subst (Subst.single j).lift ∶ 𝓤 m :=
      hP.subst (Subst.WellTyped.lift_eq (Subst.WellTyped.single hj) rfl)
    have h := DefEq.subst1_congr (DefEq.mu hj) DefEq.u hPj hctor
    rw [Tm.subst_lift_subst1, Tm.subst_lift_subst1] at h
    simpa [Tm.subst2, Subst.double, Subst.single, Tm.subst1] using h
  exact hsub.conv hPeq

public theorem Sig.elimη_method_typed {Δ : Sig s} (hΔ : ⊢ Δ) (c : Fin s) (k : Fin Δ[c].arity)
    {Γ : Ctx s n} :
    Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total (μ c # 1)) , # 0 ])
      ⊢ Δ[c].etaMethods k ∶ Δ[c].methodTy k (μ c # 1) := by
  let Γ' := Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total (μ c # 1)) , # 0 ])
  have hP' : Δ ∣ Γ' ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ μ c # 1 ∶ 𝓤 Δ[c].level :=
    DefEq.mu (by simpa using DefEq.var (.there (.here (Γ := Γ') (τ := Δ[c].indexTy))))
  have h1 : Δ ∣ Γ' ⊢ # 1 ∶ Δ[c].indexTy := by
    simpa [Γ'] using DefEq.var (.there (.here (Γ := Γ) (τ := Δ[c].indexTy)))
  have h0 : Δ ∣ Γ' ⊢ # 0 ∶ Δ[c].body k [/ Δ[c].total (μ c # 1) , # 1 ] := by
    have hv := DefEq.var (Δ := Δ) (LookupCtx.here (Γ := Γ ∷ Δ[c].indexTy)
      (τ := Δ[c].body k [/ ⇡ (Δ[c].total (μ c # 1)) , # 0 ]))
    simpa [Γ', Tm.weaken, Tm.rename_eq_subst, Subst.ren_lift, Decl.total] using hv
  have hdown : Δ ∣ Γ' ⊢ Δ[c].down k # 1 # 0 ∶ Δ[c].body k [/ ƛ (μ c # 0) , # 1 ] :=
    Sig.down_typed hΔ c k hP' h1 h0
  exact DefEq.ctor h1 hdown

public theorem Sig.elimη_lhs_typed {Δ : Sig s} (hΔ : ⊢ Δ) (c : Fin s)
    {Γ : Ctx s n} {j t : Tm s n}
    (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy) (ht : Δ ∣ Γ ⊢ t ∶ μ c j) :
    Δ ∣ Γ ⊢ Tm.elim c Δ[c].arity Δ[c].etaMethods j t ∶ μ c j := by
  have hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ μ c # 1 ∶ 𝓤 Δ[c].level :=
    DefEq.mu (by simpa using DefEq.var (.there (.here (Γ := Γ) (τ := Δ[c].indexTy))))
  exact DefEq.elim hP (fun k => Sig.elimη_method_typed hΔ c k) hj ht

end InductiveMetatheory
