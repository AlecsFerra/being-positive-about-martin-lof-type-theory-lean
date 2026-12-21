module

public import PositiveTT.Model.Normalization.Valid
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

namespace Normalization

open Normalization

public theorem Sig.eval_indexTy (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (ρ : ValEnv n) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].indexTy ⟧ᵈ ρ = Sig.indexVal Δ (Fin.castLE hk c) := by
  rw [Decl.indexTy, Sig.decl, Tm.ofClosed, Tm.eval_rename,
    Tm.eval_embed (Nat.le_of_lt c.isLt) (fun _ => rfl), Sig.indexVal]
  exact congrArg _ (Env.ext fun i => i.elim0)

public theorem Sig.eval_body (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity) (X i : Tm k n) (ρ : ValEnv n) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].body j [/ X , i ] ⟧ᵈ ρ
      = Sig.bodyVal Δ (Fin.castLE hk c) j (⟦ Δ ∣ X ⟧ᵈ ρ) (⟦ Δ ∣ i ⟧ᵈ ρ) := by
  rw [Sig.decl_body_subst2, Tm.eval_subst, Sig.decl_body_zero, Subst.eval_pair]
  exact Tm.eval_embed (Nat.le_of_lt c.isLt) (fun _ => rfl) _ _

public theorem Sig.eval_argTy (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity) (ix : Tm k n) (ρ : ValEnv n) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].body j [/ ƛ (μ c # 0) , ix ] ⟧ᵈ ρ
      = Sig.bodyVal Δ (Fin.castLE hk c) j (Dinf.strictFam c) (⟦ Δ ∣ ix ⟧ᵈ ρ) := by
  rw [Sig.eval_body, Tm.eval_fam]

public theorem Sig.eval_argTotal (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity) (P : Tm k (n + 2)) (ρ : ValEnv n) (d : D∞) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].body j [/ ⇡ ((Δ.prefix hk)[c].total P) , # 0 ] ⟧ᵈ (ρ ∷ d)
      = Sig.bodyVal Δ (Fin.castLE hk c) j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ ρ) d := by
  rw [Sig.eval_body, Tm.eval_weaken]
  simp

public theorem Sig.eval_methodTy_ctor (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity) (P : Tm k (n + 2)) (ρ : ValEnv n) (d v : D∞) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].methodTy j P ⟧ᵈ (ρ ∷ d ∷ v)
      = ⟦ Δ ∣ P ⟧ᵈ (ρ ∷ d ∷ ⟦ Δ ∣ Tm.ctor c j ((Δ.prefix hk)[c].down j # 1 # 0) ⟧ᵈ (ρ ∷ d ∷ v)) := by
  rw [Decl.methodTy, Tm.eval_subst2, Tm.eval_weakenUnder2]
  simp

public theorem Sig.eval_index_ofClosed (Δ : Sig s) (c : Fin s) (ρ : ValEnv m) :
    ⟦ Δ ∣ (Δ c).index.ofClosed ⟧ᵈ ρ = Sig.indexVal Δ c := by
  rw [Tm.ofClosed, Tm.eval_rename, Sig.indexVal]
  exact congrArg _ (Env.ext fun i => i.elim0)

public theorem Sig.Sound.index_stage {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) :
    ⊨[Δ.stage c W] Sig.indexVal Δ c ∼ Sig.indexVal Δ c ∈[Δ[c].level] Sig.idx Δ c (Δ.stage c W) := by
  have hadm := Sig.recompute_admissible Δ c (Δ.stage_levels hW.levels c)
    (World.Good.stage hW.good Δ c)
  obtain ⟨⟨R, d⟩, -, -⟩ :=
    (ih 0 ∅ _ _ _ (WfSig.entry_wf hΔ c).index _ hadm).types (Models.nil _ _ ∅ ∅)
  have d' : ⊨[Δ.stage c W] Sig.indexVal Δ c ∼ Sig.indexVal Δ c ∈[Δ[c].level] R :=
    Decode.agree (Sig.recompute_agree hW hc) d
  rw [Sig.idx, Decode.per_eq d']
  exact d'

public theorem Sig.Sound.index {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) :
    ⊨[W] Sig.indexVal Δ c ∼ Sig.indexVal Δ c ∈[Δ[c].level] Sig.idx Δ c (Δ.stage c W) :=
  Decode.extend (Δ.stage_le c W) (Δ.stage_agree hW.levels c) (ih.index_stage hΔ hW hc)

public theorem Sig.Sound.ne_idx {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k) :
    Dinf.ne ~ Dinf.ne ∈ₚ Sig.idx Δ c (Δ.stage c W) :=
  (ih.index_stage hΔ hW hc).ne_mem (World.Good.stage hW.good Δ c)

public theorem Sig.fix_extend {Δ : Sig s} {c : Fin s} (hW : Δ.Admissible k W) (hc : c.val < k)
    (d : ⊨[(Δ.stage c W).set c Δ[c].level _ (Sig.fix Δ c (Δ.stage c W))] u ∼ v ∈[Δ[c].level] R) :
    ⊨[W] u ∼ v ∈[Δ[c].level] R := by
  obtain ⟨hle, hag⟩ := Sig.fix_world hW hc
  exact Decode.extend hle hag d

public theorem Sig.models_idx {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    (r : i₁ ~ i₂ ∈ₚ Sig.idx Δ c (Δ.stage c W)) :
    Δ ⊨[Sig.recompute Δ c (Δ.stage c W)] (∅ ∷ i₁) ≡ (∅ ∷ i₂) ∶ (∅ ∷ (Δ c).index) :=
  (Models.nil _ _ ∅ ∅).cons
    (Decode.agree (Sig.recompute_agree hW hc).symm (ih.index_stage hΔ hW hc)) r

public structure BodyFam (Δ : Sig s) (c : Fin s) (W : World) where
  world    : World
  level    : Nat
  level_ge : Δ[c].level ≤ level
  fam      : Sig.idx Δ c (Δ.stage c W) →ₚ PER D∞
  left     : D∞
  right    : D∞
  good     : world.Good
  le       : Δ.stage c W ≤ world
  agree    : ∀ ℓ < Δ[c].level, World.Agree ℓ (Δ.stage c W) world
  dec      : ∀ d₁ d₂, d₁ ~ d₂ ∈ₚ Sig.idx Δ c (Δ.stage c W) →
               ⊨[world] Dinf.appNe left d₁ ∼ Dinf.appNe right d₂ ∈[level] fam d₁

@[expose]
public noncomputable def BodyFam.set {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    (Z : Sig.idx Δ c (Δ.stage c W) →ₚ PER D∞) (gZ : GoodFam Z) : BodyFam Δ c W where
  world    := (Δ.stage c W).set c Δ[c].level _ Z
  level    := Δ[c].level
  level_ge := le_rfl
  fam      := Z
  left     := Dinf.strictFam c
  right    := Dinf.strictFam c
  good     := (hW.good.stage Δ c).set gZ c Δ[c].level
  le       := World.le_set (Δ.stage_self c W) _ Z
  agree    := fun _ hℓ => (World.upTo_set (Δ.stage_self c W) hℓ _ Z).symm
  dec      := fun _ _ rd => by
    obtain ⟨h₁, h₂⟩ := (ih.index_stage hΔ hW hc).ne_bot (hW.good.stage Δ c) rd
    simpa [Dinf.strictFam, Dinf.seq_of_ne_bot h₁, Dinf.seq_of_ne_bot h₂] using
      Decode.mu (by simp [World.set_apply]) le_rfl rd

@[expose]
public def BodyFam.refl (φ : BodyFam Δ c W) : BodyFam Δ c W where
  world    := φ.world
  level    := φ.level
  level_ge := φ.level_ge
  fam      := φ.fam
  left     := φ.left
  right    := φ.left
  good     := φ.good
  le       := φ.le
  agree    := φ.agree
  dec      := fun d₁ d₂ rd => by
    simpa using (φ.dec d₁ d₂ rd).trans (φ.dec d₂ d₂ (PER.refl_right _ rd)).symm

public theorem WfBody.decode {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    {p : Polarity} {Γ : Ctx c m} {B : Tm c (m + 1)}
    (hB : WfBody (Δ.prefix (le_of_lt c.isLt)) (Δ c).index (Δ c).level p Γ B)
    (φ : BodyFam Δ c W)
    {ρ₁ ρ₂ : ValEnv m} (hρ : Δ ⊨[Sig.recompute Δ c (Δ.stage c W)] ρ₁ ≡ ρ₂ ∶ Γ) :
    ∃ R, ⊨[φ.world] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φ.left ρ₁) ∼
      ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φ.right ρ₂) ∈[φ.level] R := by
  have hS := hW.good.stage Δ c
  have hadm := Sig.recompute_admissible Δ c (Δ.stage_levels hW.levels c) hS
  have hagRS := Sig.recompute_agree hW hc
  have dIR := Decode.agree hagRS.symm (ih.index_stage hΔ hW hc)
  induction hB with
  | const hA =>
    obtain ⟨⟨R, d⟩, -, -⟩ := (ih _ _ _ _ _ hA _ hadm).types hρ
    refine ⟨R, ?_⟩
    simpa using ((Decode.agree hagRS d).extend φ.le φ.agree).cumul φ.level_ge
  | @recur _ _ a ha =>
    obtain ⟨_, R, dI', ra⟩ := ih _ _ _ _ _ ha _ hadm ρ₁ ρ₂ hρ
    rw [Sig.eval_index_ofClosed, Sig.eval_index_ofClosed] at dI'
    obtain rfl := Decode.left_eq dI' dIR
    refine ⟨φ.fam (⟦ Δ ∣ a ⟧ᵈ ρ₁), ?_⟩
    simp only [Tm.eval, ScottContinuousF.mk_lam_apply, Env.get_prepend_last,
      Tm.eval_castSucc_prepend]
    exact DecodeAt.seq_both (dIR.ne_bot hadm.good ra) (φ.dec _ _ ra)
  | @piDep _ _ _ A _ hA _ ihB =>
    obtain ⟨⟨A_per, dAR⟩, -, -⟩ := (ih _ _ _ _ _ hA _ hadm).types hρ
    have dAV : ⊨[φ.world] ⟦ Δ ∣ A.rename Ren.castSucc ⟧ᵈ (Env.prepend φ.left ρ₁) ∼
        ⟦ Δ ∣ A.rename Ren.castSucc ⟧ᵈ (Env.prepend φ.right ρ₂) ∈[φ.level] A_per := by
      simpa using ((Decode.agree hagRS dAR).extend φ.le φ.agree).cumul φ.level_ge
    obtain ⟨G, dPi, -⟩ := Decode.pi_eval φ.good dAV
      fun a₁ a₂ ra => by simpa [Env.prepend_cons] using ihB (hρ.cons dAR ra)
    exact ⟨_, dPi⟩
  | @sigmaDep _ _ _ A _ hA _ ihB =>
    obtain ⟨⟨A_per, dAR⟩, -, -⟩ := (ih _ _ _ _ _ hA _ hadm).types hρ
    have dAV : ⊨[φ.world] ⟦ Δ ∣ A.rename Ren.castSucc ⟧ᵈ (Env.prepend φ.left ρ₁) ∼
        ⟦ Δ ∣ A.rename Ren.castSucc ⟧ᵈ (Env.prepend φ.right ρ₂) ∈[φ.level] A_per := by
      simpa using ((Decode.agree hagRS dAR).extend φ.le φ.agree).cumul φ.level_ge
    obtain ⟨G, dSig, -⟩ := Decode.sigma_eval φ.good dAV
      fun a₁ a₂ ra => by simpa [Env.prepend_cons] using ihB (hρ.cons dAR ra)
    exact ⟨_, dSig⟩
  | piArr _ _ ih₁ ih₂ =>
    obtain ⟨A, d₁⟩ := ih₁ hρ
    obtain ⟨C, d₂⟩ := ih₂ hρ
    exact ⟨PiRel Dinf.appNe A (PERRespND.const A C),
      Decode.strict_pi φ.good d₁ fun _ _ _ => by rw [Tm.eval_weaken, Tm.eval_weaken]; exact d₂⟩
  | sigmaProd _ _ ih₁ ih₂ =>
    obtain ⟨A, d₁⟩ := ih₁ hρ
    obtain ⟨C, d₂⟩ := ih₂ hρ
    exact ⟨SigmaRel Dinf.fstNe Dinf.sndNe A (PERRespND.const A C),
      Decode.strict_sigma φ.good d₁ fun _ _ _ => by rw [Tm.eval_weaken, Tm.eval_weaken]; exact d₂⟩

public theorem WfBody.decode_of_not_hasVar {Δ : Sig s} {c : Fin s}
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    {p : Polarity} {Γ : Ctx c m} {B : Tm c (m + 1)}
    (hB : WfBody (Δ.prefix (le_of_lt c.isLt)) (Δ c).index (Δ c).level p Γ B)
    (habs : B.hasVar (Fin.last m) = false)
    {ρ₁ ρ₂ : ValEnv m} (hρ : Δ ⊨[Sig.recompute Δ c (Δ.stage c W)] ρ₁ ≡ ρ₂ ∶ Γ) :
    ∃ R, ∀ F₁ F₂,
      ⊨[Δ.stage c W] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend F₁ ρ₁) ∼ ⟦ Δ ∣ B ⟧ᵈ (Env.prepend F₂ ρ₂) ∈[Δ[c].level] R := by
  obtain ⟨B₀, hB₀⟩ := Option.isSome_iff_exists.mp (by rw [Tm.strengthenLast?_isSome, habs]; rfl)
  have hadm := Sig.recompute_admissible Δ c (Δ.stage_levels hW.levels c) (hW.good.stage Δ c)
  obtain ⟨⟨R, d⟩, -, -⟩ := (ih _ _ _ _ _ (hB.strengthenLast_typed hB₀) _ hadm).types hρ
  rw [← (Tm.strengthenLast?_eq_some_iff B B₀).mp hB₀]
  exact ⟨R, fun F₁ F₂ => by simpa using Decode.agree (Sig.recompute_agree hW hc) d⟩

public theorem WfBody.decode_eq_of_not_hasVar {Δ : Sig s} {c : Fin s}
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    {p : Polarity} {Γ : Ctx c m} {B : Tm c (m + 1)}
    (hB : WfBody (Δ.prefix (le_of_lt c.isLt)) (Δ c).index (Δ c).level p Γ B)
    (habs : B.hasVar (Fin.last m) = false) (φ₁ φ₂ : BodyFam Δ c W)
    {ρ₁ ρ₂ : ValEnv m} (hρ : Δ ⊨[Sig.recompute Δ c (Δ.stage c W)] ρ₁ ≡ ρ₂ ∶ Γ)
    (h₁ : ⊨[φ₁.world] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φ₁.left ρ₁) ∼
      ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φ₁.right ρ₂) ∈[φ₁.level] R₁)
    (h₂ : ⊨[φ₂.world] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φ₂.left ρ₁) ∼
      ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φ₂.right ρ₂) ∈[φ₂.level] R₂) :
    R₁ = R₂ := by
  obtain ⟨R, hR⟩ := hB.decode_of_not_hasVar ih hW hc habs hρ
  exact (Decode.left_eq h₁ (Decode.extend φ₁.le φ₁.agree (hR φ₁.left φ₁.right))).trans
    (Decode.left_eq h₂ (Decode.extend φ₂.le φ₂.agree (hR φ₂.left φ₂.right))).symm

public theorem WfBody.mono {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    {p : Polarity} {Γ : Ctx c m} {B : Tm c (m + 1)}
    (hB : WfBody (Δ.prefix (le_of_lt c.isLt)) (Δ c).index (Δ c).level p Γ B)
    (φ₁ φ₂ : BodyFam Δ c W) (hXY : φ₁.fam ≤ φ₂.fam)
    {ρ₁ ρ₂ : ValEnv m} (hρ : Δ ⊨[Sig.recompute Δ c (Δ.stage c W)] ρ₁ ≡ ρ₂ ∶ Γ)
    (h₁ : ⊨[φ₁.world] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φ₁.left ρ₁) ∼
      ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φ₁.right ρ₂) ∈[φ₁.level] R₁)
    (h₂ : ⊨[φ₂.world] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φ₂.left ρ₁) ∼
      ⟦ Δ ∣ B ⟧ᵈ (Env.prepend φ₂.right ρ₂) ∈[φ₂.level] R₂) :
    p.select (R₁ ≤ R₂) (R₂ ≤ R₁) := by
  have hS := hW.good.stage Δ c
  have hadm := Sig.recompute_admissible Δ c (Δ.stage_levels hW.levels c) hS
  have hagRS := Sig.recompute_agree hW hc
  have dIR := Decode.agree hagRS.symm (ih.index_stage hΔ hW hc)
  induction hB generalizing R₁ R₂ with
  | @const _ p _ _ hA =>
    obtain ⟨⟨A, dAR⟩, -, -⟩ := (ih _ _ _ _ _ hA _ hadm).types hρ
    obtain rfl := Decode.left_eq h₁
      (by simpa using (Decode.agree hagRS dAR).extend φ₁.le φ₁.agree)
    obtain rfl := Decode.left_eq h₂
      (by simpa using (Decode.agree hagRS dAR).extend φ₂.le φ₂.agree)
    cases p <;> exact le_rfl
  | recur ha =>
    obtain ⟨_, R, dI', ra⟩ := ih _ _ _ _ _ ha _ hadm ρ₁ ρ₂ hρ
    rw [Sig.eval_index_ofClosed, Sig.eval_index_ofClosed] at dI'
    obtain rfl := Decode.left_eq dI' dIR
    simp only [Tm.eval, ScottContinuousF.mk_lam_apply, Env.get_prepend_last,
      Tm.eval_castSucc_prepend] at h₁ h₂
    obtain rfl := Decode.left_eq (Decode.unseq_left h₁) (φ₁.dec _ _ ra)
    obtain rfl := Decode.left_eq (Decode.unseq_left h₂) (φ₂.dec _ _ ra)
    exact hXY _
  | @piDep _ p _ _ _ hA _ ihB =>
    obtain ⟨A₁, G₁, dom₁, cod₁, rfl⟩ := Decode.strict_pi_inv h₁
    obtain ⟨A₂, G₂, dom₂, cod₂, rfl⟩ := Decode.strict_pi_inv h₂
    obtain ⟨⟨A, dAR⟩, -, -⟩ := (ih _ _ _ _ _ hA _ hadm).types hρ
    obtain rfl := Decode.left_eq dom₁
      (by simpa using (Decode.agree hagRS dAR).extend φ₁.le φ₁.agree)
    obtain rfl := Decode.left_eq dom₂
      (by simpa using (Decode.agree hagRS dAR).extend φ₂.le φ₂.agree)
    cases p <;> intro f g r a₁ a₂ ra <;>
      exact ihB (hρ.cons dAR ra) (by simpa [Env.prepend_cons] using cod₁ a₁ a₂ ra)
        (by simpa [Env.prepend_cons] using cod₂ a₁ a₂ ra) (r a₁ a₂ ra)
  | @sigmaDep _ p _ _ _ hA _ ihB =>
    obtain ⟨A₁, G₁, dom₁, cod₁, rfl⟩ := Decode.strict_sigma_inv h₁
    obtain ⟨A₂, G₂, dom₂, cod₂, rfl⟩ := Decode.strict_sigma_inv h₂
    obtain ⟨⟨A, dAR⟩, -, -⟩ := (ih _ _ _ _ _ hA _ hadm).types hρ
    obtain rfl := Decode.left_eq dom₁
      (by simpa using (Decode.agree hagRS dAR).extend φ₁.le φ₁.agree)
    obtain rfl := Decode.left_eq dom₂
      (by simpa using (Decode.agree hagRS dAR).extend φ₂.le φ₂.agree)
    cases p <;> intro u v ⟨r₁, r₂⟩ <;>
      exact ⟨r₁, ihB (hρ.cons dAR r₁) (by simpa [Env.prepend_cons] using cod₁ _ _ r₁)
        (by simpa [Env.prepend_cons] using cod₂ _ _ r₁) r₂⟩
  | @piArr _ p _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨A₁, G₁, dom₁, cod₁, rfl⟩ := Decode.strict_pi_inv h₁
    obtain ⟨A₂, G₂, dom₂, cod₂, rfl⟩ := Decode.strict_pi_inv h₂
    cases p with
    | pos =>
      intro f g r a₁ a₂ ra₂
      have ra₁ := ih₁ hρ dom₁ dom₂ ra₂
      exact ih₂ hρ (by simpa using cod₁ a₁ a₂ ra₁) (by simpa using cod₂ a₁ a₂ ra₂) (r a₁ a₂ ra₁)
    | neg =>
      intro f g r a₁ a₂ ra₁
      have ra₂ := ih₁ hρ dom₁ dom₂ ra₁
      exact ih₂ hρ (by simpa using cod₁ a₁ a₂ ra₁) (by simpa using cod₂ a₁ a₂ ra₂) (r a₁ a₂ ra₂)
  | @sigmaProd _ p _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨A₁, G₁, dom₁, cod₁, rfl⟩ := Decode.strict_sigma_inv h₁
    obtain ⟨A₂, G₂, dom₂, cod₂, rfl⟩ := Decode.strict_sigma_inv h₂
    cases p with
    | pos =>
      intro u v ⟨r₁, r₂⟩
      have r₁' := ih₁ hρ dom₁ dom₂ r₁
      exact ⟨r₁', ih₂ hρ (by simpa using cod₁ _ _ r₁) (by simpa using cod₂ _ _ r₁') r₂⟩
    | neg =>
      intro u v ⟨r₁, r₂⟩
      have r₁' := ih₁ hρ dom₁ dom₂ r₁
      exact ⟨r₁', ih₂ hρ (by simpa using cod₁ _ _ r₁') (by simpa using cod₂ _ _ r₁) r₂⟩

public theorem Sig.Sound.body_set {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    (j : Fin (Δ c).arity) (Z : Sig.idx Δ c (Δ.stage c W) →ₚ PER D∞) (gZ : GoodFam Z)
    (rd : d ~ d' ∈ₚ Sig.idx Δ c (Δ.stage c W)) :
    ∃ R, ⊨[(Δ.stage c W).set c Δ[c].level _ Z]
      Sig.bodyVal Δ c j (Dinf.strictFam c) d ∼ Sig.bodyVal Δ c j (Dinf.strictFam c) d' ∈[Δ[c].level] R := by
  simpa [Sig.bodyVal, BodyFam.set] using
    (Sig.body_wf hΔ c j).decode hΔ ih hW hc (BodyFam.set hΔ ih hW hc Z gZ)
      (Sig.models_idx hΔ ih hW hc rd)

public theorem Sig.Sound.body_decodes {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    (j : Fin (Δ c).arity) (Z : Sig.idx Δ c (Δ.stage c W) →ₚ PER D∞) (gZ : GoodFam Z) :
    Decodes ((Δ.stage c W).set c Δ[c].level _ Z) (Sig.idx Δ c (Δ.stage c W))
      (Sig.bodyVal Δ c j (Dinf.strictFam c)) (Sig.bodyVal Δ c j (Dinf.strictFam c)) :=
  fun _ _ r => let ⟨R, d⟩ := ih.body_set hΔ hW hc j Z gZ r; ⟨_, R, d⟩

public theorem Sig.body_mono {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) {X Y : Sig.idx Δ c (Δ.stage c W) →ₚ PER D∞}
    (gX : GoodFam X) (gY : GoodFam Y) (hXY : X ≤ Y) (j : Fin (Δ c).arity)
    (r : i ~ i' ∈ₚ Sig.idx Δ c (Δ.stage c W)) :
    Decode.per ((Δ.stage c W).set c Δ[c].level _ X)
        (Sig.bodyVal Δ c j (Dinf.strictFam c) i) (Sig.bodyVal Δ c j (Dinf.strictFam c) i') ≤
      Decode.per ((Δ.stage c W).set c Δ[c].level _ Y)
        (Sig.bodyVal Δ c j (Dinf.strictFam c) i) (Sig.bodyVal Δ c j (Dinf.strictFam c) i') := by
  obtain ⟨R₁, d₁⟩ := ih.body_set hΔ hW hc j X gX r
  obtain ⟨R₂, d₂⟩ := ih.body_set hΔ hW hc j Y gY r
  rw [Decode.per_eq d₁, Decode.per_eq d₂]
  exact (Sig.body_wf hΔ c j).mono hΔ ih hW hc
    (BodyFam.set hΔ ih hW hc X gX) (BodyFam.set hΔ ih hW hc Y gY) hXY
    (Sig.models_idx hΔ ih hW hc r)
    (by simpa [Sig.bodyVal, BodyFam.set] using d₁)
    (by simpa [Sig.bodyVal, BodyFam.set] using d₂)

public theorem Sig.read_mono {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) {X Y : Sig.idx Δ c (Δ.stage c W) →ₚ PER D∞}
    (gX : GoodFam X) (gY : GoodFam Y) (hXY : X ≤ Y) (i x y : D∞)
    (h : Sig.read Δ c (Δ.stage c W) X i x y) : Sig.read Δ c (Δ.stage c W) Y i x y := by
  obtain ⟨i', j, u, u', r, rfl, rfl, m⟩ := h
  exact ⟨i', j, u, u', r, rfl, rfl, Sig.body_mono hΔ ih hW hc gX gY hXY j r m⟩

public theorem Sig.fix_closed {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) :
    Sig.Closed Δ c (Δ.stage c W) (Sig.fix Δ c (Δ.stage c W)) := by
  intro i x y h X hX
  exact hX.2 i x y (Sig.read_mono hΔ ih hW hc (Sig.fix_good Δ c _) hX.1
    (Sig.fix_le Δ c _ hX.1 hX.2) i x y h)

public theorem Sig.fix_intro {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) (j : Fin (Δ c).arity)
    (r : i ~ i' ∈ₚ Sig.idx Δ c (Δ.stage c W))
    (h : ⊨[W] Sig.bodyVal Δ c j (Dinf.strictFam c) i ∼ Sig.bodyVal Δ c j (Dinf.strictFam c) i' ∈[K] R)
    (x : u ~ u' ∈ₚ R) :
    Dinf.inj j u ~ Dinf.inj j u' ∈ₚ (Sig.fix Δ c (Δ.stage c W)) i := by
  obtain ⟨R', d⟩ := ih.body_set hΔ hW hc j _ (Sig.fix_good Δ c _) r
  obtain rfl := Decode.left_eq h (Sig.fix_extend hW hc d)
  refine Sig.fix_closed hΔ ih hW hc i _ _ ⟨i', j, u, u', r, rfl, rfl, ?_⟩
  rw [Decode.per_eq d]
  exact x

public theorem Sig.read_fix {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) {X : Sig.idx Δ c (Δ.stage c W) →ₚ PER D∞}
    (gX : GoodFam X) (hX : X ≤ Sig.fix Δ c (Δ.stage c W))
    (j : Fin (Δ c).arity)
    (r : i ~ i' ∈ₚ Sig.idx Δ c (Δ.stage c W)) (r' : i ~ i'' ∈ₚ Sig.idx Δ c (Δ.stage c W))
    (r₀ : i₀ ~ i'' ∈ₚ Sig.idx Δ c (Δ.stage c W))
    (m : u ~ u' ∈ₚ Decode.per ((Δ.stage c W).set c Δ[c].level _ X)
      (Sig.bodyVal Δ c j (Dinf.strictFam c) i) (Sig.bodyVal Δ c j (Dinf.strictFam c) i')) :
    ∃ RB,
      (⊨[W] Sig.bodyVal Δ c j (Dinf.strictFam c) i₀ ∼ Sig.bodyVal Δ c j (Dinf.strictFam c) i''
        ∈[Δ[c].level] RB) ∧
      u ~ u' ∈ₚ RB := by
  have mFix := Sig.body_mono hΔ ih hW hc gX (Sig.fix_good Δ c _) hX j r m
  obtain ⟨RB, dB⟩ := ih.body_set hΔ hW hc j _ (Sig.fix_good Δ c _) r₀
  rw [(ih.body_decodes hΔ hW hc j _ (Sig.fix_good Δ c _)).shift r r' r₀, Decode.per_eq dB] at mFix
  exact ⟨RB, Sig.fix_extend hW hc dB, mFix⟩

@[expose]
public noncomputable def Sig.methodsVal (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (ρ : ValEnv n) : D∞ :=
  Dinf.methodsTest _ (fun j => ⟦ Δ ∣ e j ⟧ᵈ) ρ

@[expose]
public noncomputable def Sig.recVal (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (ρ : ValEnv n) : D∞ →ₛ D∞ →ₛ D∞ :=
  Dinf.elimFix _ ((Δ : ActionEnv k) c (Δ.prefix hk)[c].arity) (fun j => ⟦ Δ ∣ e j ⟧ᵈ) ρ

@[expose]
public noncomputable def Sig.recFn (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (ρ : ValEnv n) : D∞ →ₛ D∞ →ₛ D∞ :=
  Dinf.callNe (Dinf.elimFun (Sig.methodsVal Δ hk c e ρ) (Sig.recVal Δ hk c e ρ))

public theorem Sig.recFn_apply (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (ρ : ValEnv n) (d x : D∞) :
    Sig.recFn Δ hk c e ρ d x = Sig.methodsVal Δ hk c e ρ ⨾ d ⨾ x ⨾ Sig.recVal Δ hk c e ρ d x :=
  Dinf.callNe_elimFun ..

public theorem Sig.recVal_fix (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (ρ : ValEnv n)
    (j : Fin (Δ.prefix hk)[c].arity) (d v : D∞) :
    Sig.recVal Δ hk c e ρ d (Dinf.inj j v) = ⟦ Δ ∣ e j ⟧ᵈ (ρ ∷ d ∷
      Tm.actDen Δ ⁺ ((Δ (Fin.castLE hk c)).body j) (∅ ∷ d)
        (Dinf.upFn (Sig.recFn Δ hk c e ρ)) v) := by
  rw [Sig.recVal, Dinf.elimFix_eq, Dinf.dispatchNe_inj]
  simp only [ScottContinuousF.mk_lam_apply, Sig.actions_sem]
  rfl

public theorem Sig.recVal_ne (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (ρ : ValEnv n) (d : D∞) :
    Sig.recVal Δ hk c e ρ d Dinf.ne = Dinf.ne := by
  rw [Sig.recVal, Dinf.elimFix_eq, Dinf.dispatchNe_ne]

public theorem Sig.eval_elim (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (ix t : Tm k n) (ρ : ValEnv n) :
    ⟦ Δ ∣ Tm.elim c (Δ.prefix hk)[c].arity e ix t ⟧ᵈ ρ
      = Sig.methodsVal Δ hk c e ρ ⨾ ⟦ Δ ∣ ix ⟧ᵈ ρ ⨾ Sig.recVal Δ hk c e ρ (⟦ Δ ∣ ix ⟧ᵈ ρ) (⟦ Δ ∣ t ⟧ᵈ ρ) :=
  rfl

public theorem Sig.eval_up (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity) (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2))
    (ix u : Tm k n) (ρ : ValEnv n) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].up j e ix u ⟧ᵈ ρ = Tm.actDen Δ ⁺ ((Δ (Fin.castLE hk c)).body j)
      (∅ ∷ ⟦ Δ ∣ ix ⟧ᵈ ρ) (Dinf.upFn (Sig.recFn Δ hk c e ρ)) (⟦ Δ ∣ u ⟧ᵈ ρ) := by
  rw [Decl.up, Sig.decl_body_zero, Tm.eval_map,
    Tm.actDen_embed (Nat.le_of_lt c.isLt) (fun _ => rfl), Decl.eval_recursor]
  simp [Sig.recFn, Sig.methodsVal, Sig.recVal]
  rfl

public theorem Sig.eval_down (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity) (ix u : Tm k n) (ρ : ValEnv n) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].down j ix u ⟧ᵈ ρ = Tm.actDen Δ ⁺ ((Δ (Fin.castLE hk c)).body j)
      (∅ ∷ ⟦ Δ ∣ ix ⟧ᵈ ρ) Dinf.downFn (⟦ Δ ∣ u ⟧ᵈ ρ) := by
  rw [Decl.down, Sig.decl_body_zero, Tm.eval_comap,
    Tm.actDen_embed (Nat.le_of_lt c.isLt) (fun _ => rfl)]
  simp
  rfl

public theorem Sig.eval_methodTy (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity) (P : Tm k (n + 2)) (ρ : ValEnv n) (d v : D∞) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].methodTy j P ⟧ᵈ (ρ ∷ d ∷ v) = ⟦ Δ ∣ P ⟧ᵈ (ρ ∷ d ∷
      (Tm.actDen Δ ⁺ ((Δ (Fin.castLE hk c)).body j) (∅ ∷ d) Dinf.downFn v ⨾
        Dinf.inj j (Tm.actDen Δ ⁺ ((Δ (Fin.castLE hk c)).body j)
          (∅ ∷ d) Dinf.downFn v))) := by
  rw [Sig.eval_methodTy_ctor]
  simp [Sig.eval_down]

end Normalization
