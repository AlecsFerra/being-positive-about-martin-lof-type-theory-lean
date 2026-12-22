module

public import PositiveTT.Model.WeakHeadNormalization.Valid
public import PositiveTT.Typing.Eliminator
public import PositiveTT.Typing.Positivity
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
public import PositiveTT.Typing.Congruence
import PositiveTT.Typing.TypingProperties

namespace WeakHeadNormalization

open WeakHeadNormalization

@[simp]
public theorem Polarity.mem_src_piRel (p : Polarity) :
    x ~ y ∈ₚ p.src (PiRel Δ Ψ H₀ A₀ F₀) (PiRel Δ Ψ H₁ A₁ F₁) ↔
      (Δ ∣ Ψ ⊢ x ≡ₕ y ∶ p.src H₀ H₁) ∧
        ∀ a b, a ~ b ∈ₚ p.src A₀ A₁ → x a ~ y b ∈ₚ p.src (F₀ a) (F₁ a) := by
  cases p <;> rfl

@[simp]
public theorem Polarity.mem_src_sigmaRel (p : Polarity) :
    x ~ y ∈ₚ p.src (SigmaRel Δ Ψ H₀ A₀ F₀) (SigmaRel Δ Ψ H₁ A₁ F₁) ↔
      (Δ ∣ Ψ ⊢ x ≡ₕ y ∶ p.src H₀ H₁) ∧ pr₁ x ~ pr₁ y ∈ₚ p.src A₀ A₁ ∧
        pr₂ x ~ pr₂ y ∈ₚ p.src (F₀ (pr₁ x)) (F₁ (pr₁ x)) := by
  cases p <;> rfl

public theorem Models.defEq {W : World Ψ} (hσ : Δ ⊨[W] σ₁ ≡ σ₂ ∶ Γ) (hΓ : Δ ⊢ Γ) :
    Δ ∣ Ψ ⊨ σ₁ ≡ σ₂ ∶ Γ :=
  ⟨hΓ, hσ.left, hσ.right, hσ.conv⟩

public theorem Positive.typed_congr {Ψ : Ctx s m} (hL : ℓ ≤ L)
    (hF : Δ ∣ Ψ ⊢ F ≡ F' ∶ Π̶ I.ofClosed (𝓤 L))
    (hI : ∀ {n} (Γ : Ctx s n), ∃ q, Δ ∣ Γ ⊢ I.ofClosed ∶ 𝓤 q) (hB : Δ ∣ Γ ⊢[p, I, ℓ] B)
    (h : Δ ∣ Ψ ⊨ ρ ≡ ρ' ∶ Γ) : Δ ∣ Ψ ⊢ B.subst (ρ.inst F) ≡ B.subst (ρ'.inst F') ∶ 𝓤 L := by
  have hw : ∀ {m} {Ψ : Ctx _ m} {F F' A}, Δ ∣ Ψ ⊢ F ≡ F' ∶ Π̶ I.ofClosed (𝓤 L) →
      Δ ∣ Ψ ∷ A ⊢ ⇡ F ≡ ⇡ F' ∶ Π̶ I.ofClosed (𝓤 L) := fun hF => Tm.weaken_family I L ▸ hF.weaken
  induction hB generalizing m Ψ F F' with
  | leaf hA => simpa using (h.congr .u hA).cumul hL
  | @family _ Γ _ ha =>
    obtain ⟨_, hq⟩ := hI Γ
    simpa [Tm.subst1] using DefEq.app hF
      (by simpa [-Tm.ofClosed, Tm.ofClosed_subst] using h.congr hq ha)
  | pi hA _ ih => simpa using DefEq.pi ((h.congr .u hA).cumul hL) (ih (hw hF) (h.lift hA))
  | sigma hA _ ih => simpa using DefEq.sigma ((h.congr .u hA).cumul hL) (ih (hw hF) (h.lift hA))
  | arr _ _ ih₁ ih₂ => simpa using DefEq.pi (ih₁ hF h) (.weaken (ih₂ hF h))
  | prod _ _ ih₁ ih₂ => simpa using DefEq.sigma (ih₁ hF h) (.weaken (ih₂ hF h))

public inductive PositiveIn (Δ : Sig s) {Ψ : Ctx s m} (W : World Ψ) (I : Tm s 0) (ℓ : Nat) :
    {n : Nat} → Ctx s n → Polarity → Tm s (n + 1) → Prop where
  | leaf : Δ ∣ Γ ⊢ A ∶ 𝓤 ℓ → Δ ∣ Γ ⊨[W] A ≡ A ∶ 𝓤 ℓ →
      PositiveIn Δ W I ℓ Γ p (A.rename Ren.castSucc)
  | family : Δ ∣ Γ ⊢ a ∶ I.ofClosed → Δ ∣ Γ ⊨[W] a ≡ a ∶ I.ofClosed →
      PositiveIn Δ W I ℓ Γ ⁺ (# (Fin.last _) (a.rename Ren.castSucc))
  | pi : Δ ∣ Γ ⊢ A ∶ 𝓤 ℓ → Δ ∣ Γ ⊨[W] A ≡ A ∶ 𝓤 ℓ → PositiveIn Δ W I ℓ (Γ ∷ A) p B →
      PositiveIn Δ W I ℓ Γ p (Π̶ (A.rename Ren.castSucc) B)
  | sigma : Δ ∣ Γ ⊢ A ∶ 𝓤 ℓ → Δ ∣ Γ ⊨[W] A ≡ A ∶ 𝓤 ℓ → PositiveIn Δ W I ℓ (Γ ∷ A) p B →
      PositiveIn Δ W I ℓ Γ p (Σ̶ (A.rename Ren.castSucc) B)
  | arr : PositiveIn Δ W I ℓ Γ p.flip B₁ → PositiveIn Δ W I ℓ Γ p B₂ →
      PositiveIn Δ W I ℓ Γ p (Π̶ B₁ ⇡ B₂)
  | prod : PositiveIn Δ W I ℓ Γ p B₁ → PositiveIn Δ W I ℓ Γ p B₂ →
      PositiveIn Δ W I ℓ Γ p (Σ̶ B₁ ⇡ B₂)

public theorem PositiveIn.positive (h : PositiveIn Δ W I ℓ Γ p B) : Δ ∣ Γ ⊢[p, I, ℓ] B := by
  induction h with
  | leaf hA => exact .leaf hA
  | family ha => exact .family ha
  | pi hA _ _ ih => exact .pi hA ih
  | sigma hA _ _ ih => exact .sigma hA ih
  | arr _ _ ih₁ ih₂ => exact .arr ih₁ ih₂
  | prod _ _ ih₁ ih₂ => exact .prod ih₁ ih₂

public structure Sig.BodyEnv (Δ : Sig s) {Ψ : Ctx s m} (W V : World Ψ) (I : Tm s 0)
    (A : PER (Tm s m)) (ℓ : Nat)
    (Γ : Ctx s n) (ρ ρ' : Subst n m s) : Prop where
  ctx : Δ ⊢ Γ
  index : ∀ {n} (Γ : Ctx s n), ∃ q, Δ ∣ Γ ⊢ I.ofClosed ∶ 𝓤 q
  decode : ∃ q, Δ ⊨[W] I.ofClosed ∼ I.ofClosed ∈[q] A
  models : Δ ⊨[W] ρ ≡ ρ' ∶ Γ
  lift : ∀ {T₁ T₂ R}, (Δ ⊨[W] T₁ ∼ T₂ ∈[ℓ] R) → Δ ⊨[V] T₁ ∼ T₂ ∈[ℓ] R

public theorem Sig.BodyEnv.conv {W V : World Ψ} (E : Sig.BodyEnv Δ W V I A ℓ Γ ρ ρ') :
    Δ ∣ Ψ ⊨ ρ ≡ ρ' ∶ Γ :=
  E.models.defEq E.ctx

public theorem Sig.BodyEnv.symm (E : Sig.BodyEnv Δ W V I A ℓ Γ ρ ρ') :
    Sig.BodyEnv Δ W V I A ℓ Γ ρ' ρ :=
  ⟨E.ctx, E.index, E.decode, E.models.symm, E.lift⟩

public theorem Sig.BodyEnv.refl_left (E : Sig.BodyEnv Δ W V I A ℓ Γ ρ ρ') :
    Sig.BodyEnv Δ W V I A ℓ Γ ρ ρ :=
  ⟨E.ctx, E.index, E.decode, E.models.refl_left, E.lift⟩

public theorem Sig.BodyEnv.leaf_eq (E₁ : Sig.BodyEnv Δ W V₁ I A ℓ Γ ρ ρ')
    (E₂ : Sig.BodyEnv Δ W V₂ I A ℓ Γ ρ ρ')
    (hC : Δ ∣ Γ ⊨[W] C ≡ C ∶ 𝓤 ℓ) (d₁ : Δ ⊨[V₁] C.subst ρ ∼ T₁ ∈[k₁] R₁)
    (d₂ : Δ ⊨[V₂] C.subst ρ ∼ T₂ ∈[k₂] R₂) : R₁ = R₂ :=
  have ⟨_, d⟩ := hC.types E₁.models
  (d₁.left_eq (E₁.lift d)).trans (d₂.left_eq (E₂.lift d)).symm

public theorem Sig.BodyEnv.cons (E : Sig.BodyEnv Δ W V I A ℓ Γ ρ ρ') (hC : Δ ∣ Γ ⊢ C ∶ 𝓤 ℓ)
    (vC : Δ ∣ Γ ⊨[W] C ≡ C ∶ 𝓤 ℓ) (d : Δ ⊨[V] C.subst ρ ∼ T ∈[k] R) (r : z ~ z' ∈ₚ R) :
    Sig.BodyEnv Δ W V I A ℓ (Γ ∷ C) (ρ.extend z) (ρ'.extend z') := by
  obtain ⟨_, d'⟩ := vC.types E.models
  obtain rfl := d.left_eq (E.lift d')
  exact ⟨.cons E.ctx hC, E.index, E.decode, E.models.cons d' r, E.lift⟩

public theorem Sig.BodyEnv.index_rel (E : Sig.BodyEnv Δ W V I A ℓ Γ ρ ρ')
    (ha : Δ ∣ Γ ⊨[W] a ≡ a ∶ I.ofClosed) : a.subst ρ ~ a.subst ρ' ∈ₚ A := by
  obtain ⟨_, _, d, r⟩ := ha _ _ E.models
  obtain ⟨_, d'⟩ := E.decode
  simp [-Tm.ofClosed, Tm.ofClosed_subst] at d
  exact d.left_eq d' ▸ r

public theorem PositiveIn.decode {Ψ : Ctx s m} {W V : World Ψ} {X : A →ₚ PER (Tm s m)}
    (hB : PositiveIn Δ W I ℓ Γ p B)
    (E : Sig.BodyEnv Δ W V I A ℓ Γ ρ ρ') (hF : Δ ∣ Ψ ⊢ F ≡ F' ∶ Π̶ I.ofClosed (𝓤 L))
    (hX : ∀ d d', d ~ d' ∈ₚ A → Δ ⊨[V] F d ∼ F' d' ∈[L] X d) (hL : ℓ ≤ L) :
    ∃ R, Δ ⊨[V] B.subst (ρ.inst F) ∼ B.subst (ρ'.inst F') ∈[L] R := by
  have typed : ∀ {n} {Γ : Ctx s n} {p B ρ ρ'}, PositiveIn Δ W I ℓ Γ p B →
      Sig.BodyEnv Δ W V I A ℓ Γ ρ ρ' → Δ ∣ Ψ ⊢ B.subst (ρ.inst F) ≡ B.subst (ρ'.inst F') ∶ 𝓤 L :=
    fun hB E => Positive.typed_congr hL hF E.index hB.positive E.conv
  induction hB with
  | leaf _ vC =>
    obtain ⟨_, d⟩ := vC.types E.models
    exact ⟨_, by simpa using (E.lift d).cumul hL⟩
  | family _ va => exact ⟨_, by simpa using hX _ _ (E.index_rel va)⟩
  | pi hC vC hB ih =>
    obtain ⟨_, d⟩ := vC.types E.models
    have t := typed (.pi hC vC hB) E
    simp at t ⊢
    exact (Decode.pi ((E.lift d).cumul hL)
      (fun _ _ r => by simpa using ih (E.cons hC vC (E.lift d) r)) t).elim fun _ h => ⟨_, h.1⟩
  | sigma hC vC hB ih =>
    obtain ⟨_, d⟩ := vC.types E.models
    have t := typed (.sigma hC vC hB) E
    simp at t ⊢
    exact (Decode.sigma ((E.lift d).cumul hL)
      (fun _ _ r => by simpa using ih (E.cons hC vC (E.lift d) r)) t).elim fun _ h => ⟨_, h.1⟩
  | arr h₁ h₂ ih₁ ih₂ =>
    obtain ⟨_, d⟩ := ih₁ E
    have t := typed (.arr h₁ h₂) E
    simp at t ⊢
    exact (Decode.pi d (fun _ _ _ => by simpa using ih₂ E) t).elim fun _ h => ⟨_, h.1⟩
  | prod h₁ h₂ ih₁ ih₂ =>
    obtain ⟨_, d⟩ := ih₁ E
    have t := typed (.prod h₁ h₂) E
    simp at t ⊢
    exact (Decode.sigma d (fun _ _ _ => by simpa using ih₂ E) t).elim fun _ h => ⟨_, h.1⟩

public theorem PositiveIn.mono {Ψ : Ctx s m} {W V₁ V₂ : World Ψ} {X Y : A →ₚ PER (Tm s m)}
    (hB : PositiveIn Δ W I ℓ Γ p B) (E₁ : Sig.BodyEnv Δ W V₁ I A ℓ Γ ρ ρ')
    (E₂ : Sig.BodyEnv Δ W V₂ I A ℓ Γ ρ ρ')
    (hX : ∀ d d', d ~ d' ∈ₚ A → Δ ⊨[V₁] F d ∼ F' d' ∈[m₁] X d)
    (hY : ∀ d d', d ~ d' ∈ₚ A → Δ ⊨[V₂] F d ∼ F' d' ∈[m₂] Y d) (hXY : ∀ d, d ~ d ∈ₚ A → X d ≤ Y d)
    (d₁ : Δ ⊨[V₁] B.subst (ρ.inst F) ∼ B.subst (ρ'.inst F') ∈[k₁] R₁)
    (d₂ : Δ ⊨[V₂] B.subst (ρ.inst F) ∼ B.subst (ρ'.inst F') ∈[k₂] R₂) :
    p.src R₁ R₂ ≤ p.src R₂ R₁ := by
  induction hB generalizing R₁ R₂ with
  | leaf _ vC =>
    obtain rfl := E₁.leaf_eq E₂ vC (by simpa using d₁) (by simpa using d₂)
    rfl
  | family _ va =>
    simp at d₁ d₂
    obtain rfl := d₁.left_eq (hX _ _ (E₁.index_rel va))
    obtain rfl := d₂.left_eq (hY _ _ (E₁.index_rel va))
    exact hXY _ (PER.refl_left _ (E₁.index_rel va))
  | pi hC vC _ ih =>
    simp at d₁ d₂
    obtain ⟨_, _, dom₁, cod₁, rfl⟩ := d₁.pi_inv
    obtain ⟨_, _, dom₂, cod₂, rfl⟩ := d₂.pi_inv
    obtain rfl := E₁.leaf_eq E₂ vC dom₁ dom₂
    intro x y r
    simp at r ⊢
    exact ⟨r.1, fun a b z => ih (E₁.cons hC vC dom₁ z) (E₂.cons hC vC dom₂ z)
      (by simpa using cod₁ a b z) (by simpa using cod₂ a b z) (r.2 a b z)⟩
  | sigma hC vC _ ih =>
    simp at d₁ d₂
    obtain ⟨_, _, dom₁, cod₁, rfl⟩ := d₁.sigma_inv
    obtain ⟨_, _, dom₂, cod₂, rfl⟩ := d₂.sigma_inv
    obtain rfl := E₁.leaf_eq E₂ vC dom₁ dom₂
    intro x y r
    simp at r ⊢
    exact ⟨r.1, r.2.1, ih (E₁.cons hC vC dom₁ r.2.1) (E₂.cons hC vC dom₂ r.2.1)
      (by simpa using cod₁ _ _ r.2.1) (by simpa using cod₂ _ _ r.2.1) r.2.2⟩
  | @arr _ _ _ q _ _ _ ih₁ ih₂ =>
    simp at d₁ d₂
    obtain ⟨_, _, dom₁, cod₁, rfl⟩ := d₁.pi_inv
    obtain ⟨_, _, dom₂, cod₂, rfl⟩ := d₂.pi_inv
    intro x y r
    simp at r ⊢
    refine ⟨r.1, fun a b z => ?_⟩
    have w := ih₁ E₁ E₂ dom₁ dom₂ (by simpa using z)
    simp at w
    simpa using ih₂ E₁ E₂ (by simpa using cod₁ _ _ (q.rel_src w z))
      (by simpa using cod₂ _ _ (q.rel_src z w)) (by simpa using r.2 a b w)
  | @prod _ _ q _ _ _ _ ih₁ ih₂ =>
    simp at d₁ d₂
    obtain ⟨_, _, dom₁, cod₁, rfl⟩ := d₁.sigma_inv
    obtain ⟨_, _, dom₂, cod₂, rfl⟩ := d₂.sigma_inv
    intro x y r
    simp at r ⊢
    have w := ih₁ E₁ E₂ dom₁ dom₂ r.2.1
    refine ⟨r.1, w, ?_⟩
    simpa using ih₂ E₁ E₂ (by simpa using cod₁ _ _ (q.rel_src r.2.1 w))
      (by simpa using cod₂ _ _ (q.rel_src w r.2.1)) (by simpa using r.2.2)

public structure Sig.Sound (Δ : Sig s) (Ψ : Ctx s m) (S : Set (Fin s)) (c : Fin s) : Prop where
  wf : ⊢ Δ
  ctx : Δ ⊢ Ψ
  mem : c ∈ S
  low : ∀ m < c, m ∈ S
  index : ∃ R, Δ ⊨[Sig.prior Δ Ψ S c] Δ[c].indexTy ∼ Δ[c].indexTy ∈[Δ[c].level] R
  body : ∀ k, PositiveIn Δ (Sig.prior Δ Ψ S c) Δ[c].index Δ[c].level (∅ ∷ Δ[c].index) ⁺
    (Δ[c].body k : Tm s (0 + 1 + 1))

public structure World.Above (Δ : Sig s) {Ψ : Ctx s m} (c : Fin s) (W V : World Ψ) : Prop where
  le : ∀ m e, W m = some e → V m = some e
  agree : ∀ ℓ < Δ[c].level, World.Agree Δ ℓ W V

public theorem World.Above.decode (h : World.Above Δ c W V)
    (d : Δ ⊨[W] T₁ ∼ T₂ ∈[Δ[c].level] R) : Δ ⊨[V] T₁ ∼ T₂ ∈[Δ[c].level] R :=
  Decode.extend h.le h.agree d

public theorem Sig.above_world (Δ : Sig s) (Ψ : Ctx s m) (S : Set (Fin s)) (c : Fin s) :
    World.Above Δ c (Sig.stage Δ Ψ S c) (Sig.world Δ Ψ S) :=
  ⟨Sig.stage_le Δ Ψ S c, Sig.stage_agree Δ Ψ S c⟩

public theorem Sig.above_set (Δ : Sig s) (Ψ : Ctx s m) (S : Set (Fin s)) (c : Fin s)
    (A : PER (Tm s m))
    (X : A →ₚ PER (Tm s m)) :
    World.Above Δ c (Sig.stage Δ Ψ S c) ((Sig.stage Δ Ψ S c).set c A X) :=
  ⟨World.le_set (Sig.stage_self Δ Ψ S c) A X, fun _ h => World.set_agree A X h⟩

theorem Sig.fix_world (Δ : Sig s) (Ψ : Ctx s m) (hc : c ∈ S) :
    World.Above Δ c ((Sig.stage Δ Ψ S c).set c _ (Sig.fix Δ c (Sig.stage Δ Ψ S c)))
      (Sig.world Δ Ψ S) where
  le m e h := by
    by_cases hm : m = c
    · subst hm
      simpa [Sig.world_apply Δ Ψ hc] using h
    · exact Sig.stage_le Δ Ψ S c m e (by simpa [World.set, hm] using h)
  agree ℓ h m hm := ((Sig.above_set Δ Ψ S c _ _).agree ℓ h m hm).symm.trans
    ((Sig.above_world Δ Ψ S c).agree ℓ h m hm)

public theorem Decl.index_subst (D : Decl s) (σ : Subst 0 m s) : D.index.subst σ = D.indexTy := by
  simp [Decl.indexTy, Tm.rename_eq_subst, Subst.eq_nil]

public theorem Sig.body_inst (Δ : Sig s) (c : Fin s) (k : Fin Δ[c].arity) (F i : Tm s n) :
    Δ[c].body k [/ F , i ] = (Δ[c].body k).subst ((Subst.nil.extend i).inst F) := by
  rw [Sig.decl_body_subst2]
  exact congrArg (Tm.subst · _) (Subst.ext_two (Subst.pair F i) _ rfl rfl)

public theorem Sig.Sound.index_stage (h : Sig.Sound Δ Ψ S c) :
    Δ ⊨[Sig.stage Δ Ψ S c] Δ[c].indexTy ∼ Δ[c].indexTy ∈[Δ[c].level] Sig.index Δ Ψ S c := by
  obtain ⟨_, d⟩ := h.index
  have d := Decode.agree (Sig.prior_agree h.low) d
  rwa [Sig.index, Sig.idx, d.per_eq]

public theorem Sig.Sound.index_typed (h : Sig.Sound Δ Ψ S c)
    (r : i ~ i' ∈ₚ Sig.index Δ Ψ S c) : Δ ∣ Ψ ⊢ i ≡ i' ∶ Δ[c].indexTy :=
  h.index_stage.saturated.escape r

public theorem Sig.Sound.env (h : Sig.Sound Δ Ψ S c)
    (hV : World.Above Δ c (Sig.stage Δ Ψ S c) V) (r : i ~ i' ∈ₚ Sig.index Δ Ψ S c) :
    Sig.BodyEnv Δ (Sig.prior Δ Ψ S c) V Δ[c].index (Sig.index Δ Ψ S c) Δ[c].level
      (∅ ∷ Δ[c].index) (Subst.nil.extend i) (Subst.nil.extend i') where
  ctx := .cons .nil (Sig.index_typed h.wf c)
  index Γ := ⟨_, Sig.indexTy_typed h.wf c Γ⟩
  decode := ⟨_, Decode.agree (Sig.prior_agree h.low).symm h.index_stage⟩
  models := Models.nil.cons (ℓ := Δ[c].level) (by
    simpa [Decl.index_subst] using Decode.agree (Sig.prior_agree h.low).symm h.index_stage) r
  lift d := hV.decode (Decode.agree (Sig.prior_agree h.low) d)

public theorem Sig.Sound.fam {Ψ : Ctx s m} {V : World Ψ} (hV : V c = some ⟨A, X⟩)
    (hA : ∀ i i', i ~ i' ∈ₚ A → Δ ∣ Ψ ⊢ i ≡ i' ∶ Δ[c].indexTy) :
    ∃ F : A →ₚ PER (Tm s m),
      (∀ i i', i ~ i' ∈ₚ A → Δ ⊨[V] (ƛ (μ c # 0)) i ∼ (ƛ (μ c # 0)) i' ∈[Δ[c].level] F i) ∧
      ∀ i, i ~ i ∈ₚ A → F i = ValRel Δ Ψ (μ c i) (X i) := by
  have hd : ∀ i i', i ~ i' ∈ₚ A →
      Δ ⊨[V] (ƛ (μ c # 0)) i ∼ (ƛ (μ c # 0)) i' ∈[Δ[c].level] ValRel Δ Ψ (μ c i) (X i) :=
    fun i i' r => Decode.expand₂ (.step (Sig.mu_app c (hA _ _ r).wf_left) (.appLam _ _))
      (.step (Sig.mu_app c (hA _ _ r).wf_right) (.appLam _ _)) (Decode.mu hV (hA _ _ r) r)
  obtain ⟨F, hF⟩ := Decode.fam fun i i' r => ⟨_, hd i i' r⟩
  exact ⟨F, hF, fun i r => (hF i i r).left_eq (hd i i r)⟩

public theorem Sig.Sound.bodyVal {Ψ : Ctx s m} {V : World Ψ} {X : Sig.index Δ Ψ S c →ₚ PER (Tm s m)}
    (h : Sig.Sound Δ Ψ S c) (hV : World.Above Δ c (Sig.stage Δ Ψ S c) V) (hc : V c = some ⟨_, X⟩)
    (k : Fin Δ[c].arity)
    (r : i ~ i' ∈ₚ Sig.index Δ Ψ S c) :
    ∃ R, Δ ⊨[V] Sig.bodyVal Δ c k i ∼ Sig.bodyVal Δ c k i' ∈[Δ[c].level] R := by
  obtain ⟨_, hF, -⟩ := Sig.Sound.fam (Δ := Δ) hc fun _ _ => h.index_typed
  simpa [Sig.bodyVal, Sig.body_inst] using
    (h.body k).decode (h.env hV r) (Sig.mu_fam h.wf c Ψ) hF le_rfl

public theorem Sig.Sound.body_mono {Ψ : Ctx s m} {X Y : Sig.index Δ Ψ S c →ₚ PER (Tm s m)}
    (h : Sig.Sound Δ Ψ S c) (hXY : X ≤ Y) (k : Fin Δ[c].arity)
    (r : i ~ i ∈ₚ Sig.index Δ Ψ S c) :
    Decode.per Δ ((Sig.stage Δ Ψ S c).set c _ X) (Sig.bodyVal Δ c k i) (Sig.bodyVal Δ c k i) ≤
      Decode.per Δ ((Sig.stage Δ Ψ S c).set c _ Y) (Sig.bodyVal Δ c k i) (Sig.bodyVal Δ c k i) := by
  have hX := Sig.above_set Δ Ψ S c _ X
  have hY := Sig.above_set Δ Ψ S c _ Y
  obtain ⟨_, d₁⟩ := h.bodyVal hX (World.set_self _ _ _ _) k r
  obtain ⟨_, d₂⟩ := h.bodyVal hY (World.set_self _ _ _ _) k r
  obtain ⟨F, hF, eF⟩ := Sig.Sound.fam (World.set_self _ _ _ X) fun _ _ => h.index_typed
  obtain ⟨G, hG, eG⟩ := Sig.Sound.fam (World.set_self _ _ _ Y) fun _ _ => h.index_typed
  rw [d₁.per_eq, d₂.per_eq]
  simp [Sig.bodyVal, Sig.body_inst] at d₁ d₂
  refine (h.body k).mono (h.env hX r) (h.env hY r) hF hG (fun d hd => ?_) d₁ d₂
  rw [eF d hd, eG d hd]
  exact ValRel.mono (hXY d)

public theorem Sig.Sound.fix_closed (h : Sig.Sound Δ Ψ S c) :
    Sig.Closed Δ c (Sig.stage Δ Ψ S c) (Sig.fix Δ c (Sig.stage Δ Ψ S c)) :=
  fun i k u v hi r _ hX => hX i k u v hi (h.body_mono (Sig.fix_le hX) k hi r)

public theorem Sig.Sound.bodyVal_world (h : Sig.Sound Δ Ψ S c) (k : Fin Δ[c].arity)
    (r : i ~ i' ∈ₚ Sig.index Δ Ψ S c) :
    ∃ R, Δ ⊨[Sig.world Δ Ψ S] Sig.bodyVal Δ c k i ∼ Sig.bodyVal Δ c k i' ∈[Δ[c].level] R :=
  h.bodyVal (Sig.above_world Δ Ψ S c) (Sig.world_apply Δ Ψ h.mem) k r

public theorem Sig.Sound.per_fix (h : Sig.Sound Δ Ψ S c) (k : Fin Δ[c].arity)
    (r : i ~ i ∈ₚ Sig.index Δ Ψ S c) :
    Decode.per Δ ((Sig.stage Δ Ψ S c).set c _ (Sig.fix Δ c (Sig.stage Δ Ψ S c)))
      (Sig.bodyVal Δ c k i) (Sig.bodyVal Δ c k i) =
      Decode.per Δ (Sig.world Δ Ψ S) (Sig.bodyVal Δ c k i) (Sig.bodyVal Δ c k i) := by
  obtain ⟨_, d⟩ := h.bodyVal (Sig.above_set Δ Ψ S c _ _) (World.set_self _ _ _ _) k r
  exact d.per_eq.trans (World.Above.decode (Sig.fix_world Δ Ψ h.mem) d).per_eq.symm

public theorem Sig.Sound.fix_intro (h : Sig.Sound Δ Ψ S c) (k : Fin Δ[c].arity)
    (hi : i ~ i ∈ₚ Sig.index Δ Ψ S c)
    (r : u ~ v ∈ₚ Decode.per Δ (Sig.world Δ Ψ S) (Sig.bodyVal Δ c k i) (Sig.bodyVal Δ c k i)) :
    Tm.ctor c k u ~ Tm.ctor c k v ∈ₚ Sig.fix Δ c (Sig.stage Δ Ψ S c) i :=
  h.fix_closed i k u v hi (h.per_fix k hi ▸ r)

@[expose]
public def Sig.read (Δ : Sig s) (Ψ : Ctx s m) (S : Set (Fin s)) (c : Fin s) (i x y : Tm s m) :
    Prop :=
  ∃ k : Fin Δ[c].arity, ∃ u v, x = Tm.ctor c k u ∧ y = Tm.ctor c k v ∧
    u ~ v ∈ₚ Decode.per Δ (Sig.world Δ Ψ S) (Sig.bodyVal Δ c k i) (Sig.bodyVal Δ c k i)

theorem Sig.Sound.read_congr (h : Sig.Sound Δ Ψ S c)
    (r : i ~ i' ∈ₚ Sig.index Δ Ψ S c) (hu : Sig.read Δ Ψ S c i x y) :
    Sig.read Δ Ψ S c i' x y := by
  obtain ⟨k, u, v, hx, hy, m⟩ := hu
  obtain ⟨_, d⟩ := h.bodyVal_world k r
  obtain ⟨_, d₁⟩ := h.bodyVal_world k (PER.refl_left _ r)
  obtain ⟨_, d₂⟩ := h.bodyVal_world k (PER.refl_right _ r)
  refine ⟨k, u, v, hx, hy, ?_⟩
  rwa [d₂.per_eq, ← d.right_eq d₂, ← d₁.left_eq d, ← d₁.per_eq]

def Sig.Sound.readFam {Ψ : Ctx s m} (h : Sig.Sound Δ Ψ S c) :
    Sig.index Δ Ψ S c →ₚ PER (Tm s m) where
  toFun i :=
    { rel x y := x ~ y ∈ₚ Sig.fix Δ c (Sig.stage Δ Ψ S c) i ∧ Sig.read Δ Ψ S c i x y
      sym := ⟨fun _ _ ⟨r, k, u, v, hx, hy, m⟩ => ⟨PER.symm _ r, k, v, u, hy, hx, PER.symm _ m⟩⟩
      tra := ⟨fun _ _ _ ⟨r, k, u, v, hx, hy, m⟩ ⟨r', k', u', v', hx', hy', m'⟩ => by
        obtain ⟨-, hk, rfl⟩ := Tm.ctor.inj (hy.symm.trans hx')
        obtain rfl := Fin.ext hk
        exact ⟨PER.trans _ r r', k, u, v', hx, hy', PER.trans _ m m'⟩⟩ }
  respCarrier _ _ _ := rfl
  respRelation i i' r := PER.ext <| funext₂ fun x y => propext <| by
    exact ⟨fun ⟨m, hu⟩ => ⟨PERRespND.congr (Sig.fix Δ c (Sig.stage Δ Ψ S c)) r ▸ m,
        h.read_congr r hu⟩,
      fun ⟨m, hu⟩ => ⟨PERRespND.congr (Sig.fix Δ c (Sig.stage Δ Ψ S c)) r ▸ m,
        h.read_congr (PER.symm _ r) hu⟩⟩

public theorem Sig.Sound.fix_cases (h : Sig.Sound Δ Ψ S c)
    (r : x ~ y ∈ₚ Sig.fix Δ c (Sig.stage Δ Ψ S c) i) : Sig.read Δ Ψ S c i x y := by
  refine (Sig.fix_le (X := h.readFam) (fun i k u v hi m => ?_) i r).2
  have m := h.per_fix k hi ▸ h.body_mono (X := h.readFam) (fun _ _ _ g => g.1) k hi m
  exact ⟨h.fix_intro k hi m, k, u, v, rfl, rfl, m⟩

end WeakHeadNormalization
