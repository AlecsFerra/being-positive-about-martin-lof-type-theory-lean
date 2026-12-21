module

public import PositiveTT.Model.Realizability.Valid
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

namespace Realizability

open Realizability

public theorem Sig.eval_indexTy (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (ρ : ValEnv n) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].indexTy ⟧ᵈ ρ = Δ.indexVal (Fin.castLE hk c) := by
  rw [Decl.indexTy, Sig.decl, Tm.ofClosed, Tm.eval_rename,
    Tm.eval_embed (Nat.le_of_lt c.isLt) (fun _ => rfl), Sig.indexVal]
  exact congrArg _ (Env.ext fun i => i.elim0)

theorem Sig.eval_body (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (j : Fin (Δ.prefix hk)[c].arity)
    (X i : Tm k n) (ρ : ValEnv n) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].body j [/ X , i ] ⟧ᵈ ρ
      = Δ.bodyVal (Fin.castLE hk c) j (⟦ Δ ∣ X ⟧ᵈ ρ) (⟦ Δ ∣ i ⟧ᵈ ρ) := by
  rw [Sig.decl_body_subst2, Tm.eval_subst, Subst.eval_pair, Sig.decl_body_zero]
  exact Tm.eval_embed (Nat.le_of_lt c.isLt) (fun _ => rfl) _ _

@[expose]
public noncomputable def Sig.recVal (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (ρ : ValEnv n) : D∞ →ₛ D∞ →ₛ D∞ :=
  Dinf.recursor (Δ.prefix hk)[c].arity (Δ.descEnv c _) (fun j => ⟦ Δ ∣ e j ⟧ᵈ) ρ

public theorem Sig.recVal_fix (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (ρ : ValEnv n)
    (j : Fin (Δ.prefix hk)[c].arity) (d v : D∞) :
    Δ.recVal hk c e ρ d (Dinf.inj j v)
      = ⟦ Δ ∣ e j ⟧ᵈ (ρ ∷ d ∷ Tm.actDen Δ ⁺ ((Δ (Fin.castLE hk c)).body j)
          (∅ ∷ d) (Dinf.up (Δ.recVal hk c e ρ)) v) := by
  rw [Sig.recVal, Dinf.recursor_fix, Dinf.dispatch_inj]
  simp [Sig.descEnv_body Δ hk c j]

theorem Sig.eval_recursor (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (ρ : ValEnv n) :
    Dinf.call (⟦ Δ ∣ (Δ.prefix hk)[c].recursor e ⟧ᵈ ρ) = Δ.recVal hk c e ρ := by
  refine ScottContinuousF.ext fun d => ScottContinuousF.ext fun x => ?_
  simp [Decl.recursor, Sig.recVal, Dinf.call_apply]
  exact congrArg (fun f : D∞ →ₛ D∞ →ₛ D∞ => f d x)
    (Dinf.recursor_congr fun _ _ _ => Tm.eval_weakenUnder2 ..)

public theorem Sig.eval_elim (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (ix t : Tm k n) (ρ : ValEnv n) :
    ⟦ Δ ∣ Tm.elim c (Δ.prefix hk)[c].arity e ix t ⟧ᵈ ρ
      = Δ.recVal hk c e ρ (⟦ Δ ∣ ix ⟧ᵈ ρ) (⟦ Δ ∣ t ⟧ᵈ ρ) := by
  simp [Sig.recVal]

theorem Sig.eval_fam (Δ : Sig s) (c : Fin k) (ρ : ValEnv n) :
    ⟦ Δ ∣ (ƛ (μ c # 0) : Tm k n) ⟧ᵈ ρ = Dinf.fam c := by
  simp [Tm.eval]
  rfl

public theorem Sig.eval_argTy (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (j : Fin (Δ.prefix hk)[c].arity)
    (ix : Tm k n) (ρ : ValEnv n) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].body j [/ ƛ (μ c # 0) , ix ] ⟧ᵈ ρ
      = Δ.bodyVal (Fin.castLE hk c) j (Dinf.fam c) (⟦ Δ ∣ ix ⟧ᵈ ρ) := by
  rw [Sig.eval_body, Sig.eval_fam]

public theorem Sig.eval_argTotal (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity)
    (P : Tm k (n + 2)) (ρ : ValEnv n) (d : D∞) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].body j [/ ⇡ ((Δ.prefix hk)[c].total P) , # 0 ] ⟧ᵈ (ρ ∷ d)
      = Δ.bodyVal (Fin.castLE hk c) j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ ρ) d := by
  rw [Sig.eval_body, Tm.eval_weaken]
  simp

public theorem Sig.eval_up (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (j : Fin (Δ.prefix hk)[c].arity)
    (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (ix u : Tm k n)
    (ρ : ValEnv n) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].up j e ix u ⟧ᵈ ρ
      = Tm.actDen Δ ⁺ ((Δ (Fin.castLE hk c)).body j)
          (∅ ∷ ⟦ Δ ∣ ix ⟧ᵈ ρ) (Dinf.up (Δ.recVal hk c e ρ)) (⟦ Δ ∣ u ⟧ᵈ ρ) := by
  rw [Decl.up, Tm.eval_map, Subst.eval_extend, Subst.eval_nil,
    Sig.eval_recursor, Sig.decl_body_zero]
  exact Tm.actDen_embed (Nat.le_of_lt c.isLt) (fun _ => rfl) _ _ _ _ _

public theorem Sig.eval_down (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (j : Fin (Δ.prefix hk)[c].arity)
    (ix u : Tm k n) (ρ : ValEnv n) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].down j ix u ⟧ᵈ ρ
      = Tm.actDen Δ ⁺ ((Δ (Fin.castLE hk c)).body j)
          (∅ ∷ ⟦ Δ ∣ ix ⟧ᵈ ρ) Dinf.down (⟦ Δ ∣ u ⟧ᵈ ρ) := by
  rw [Decl.down, Tm.eval_comap, Subst.eval_extend, Subst.eval_nil, Sig.decl_body_zero]
  exact Tm.actDen_embed (Nat.le_of_lt c.isLt) (fun _ => rfl) _ _ _ _ _

public theorem Sig.eval_etaMethods (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity) (ρ : ValEnv n) (d v : D∞) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].etaMethods j ⟧ᵈ (ρ ∷ d ∷ v)
      = Dinf.inj j (Tm.actDen Δ ⁺ ((Δ (Fin.castLE hk c)).body j) (∅ ∷ d) Dinf.down v) := by
  simp [Decl.etaMethods, Sig.eval_down Δ hk c j]

public theorem Sig.eval_methodTy (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity)
    (P : Tm k (n + 2)) (ρ : ValEnv n) (d v : D∞) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].methodTy j P ⟧ᵈ (ρ ∷ d ∷ v)
      = ⟦ Δ ∣ P ⟧ᵈ (ρ ∷ d ∷ Dinf.inj j
          (Tm.actDen Δ ⁺ ((Δ (Fin.castLE hk c)).body j) (∅ ∷ d) Dinf.down v)) := by
  rw [Decl.methodTy, Tm.eval_subst2, Tm.eval_weakenUnder2, Sig.eval_etaMethods]
  simp

public structure BodyFam (Δ : Sig s) (c : Fin s) (W : World) where
  world    : World
  level    : Nat
  fn₁      : D∞
  fn₂      : D∞
  fam      : Δ.idx c (Δ.stage c W) →ₚ PER D∞
  le       : Δ.stage c W ≤ world
  agree    : ∀ ℓ' < Δ[c].level, World.Agree ℓ' (Δ.stage c W) world
  level_ge : Δ[c].level ≤ level
  decodes  : ∀ d₁ d₂, d₁ ~ d₂ ∈ₚ Δ.idx c (Δ.stage c W) →
    ⊨[world] Dinf.app fn₁ d₁ ∼ Dinf.app fn₂ d₂ ∈[level] fam d₁

public theorem BodyFam.extend (Z : BodyFam Δ c W)
    (d : ⊨[Δ.stage c W] t₁ ∼ t₂ ∈[Δ[c].level] R) :
    ⊨[Z.world] t₁ ∼ t₂ ∈[Z.level] R :=
  (Decode.extend Z.le Z.agree d).cumul Z.level_ge

public theorem BodyFam.extend_recompute (Z : BodyFam Δ c W)
    (hW : Δ.Admissible k W) (hc : c.val < k)
    (d : ⊨[Δ.recompute c (Δ.stage c W)] t₁ ∼ t₂ ∈[Δ[c].level] R) :
    ⊨[Z.world] t₁ ∼ t₂ ∈[Z.level] R :=
  Z.extend (Decode.agree (Sig.recompute_agree hW hc) d)

@[expose]
public noncomputable def BodyFam.set (Δ : Sig s) (c : Fin s) (W : World)
    (X : Δ.idx c (Δ.stage c W) →ₚ PER D∞) : BodyFam Δ c W where
  world    := (Δ.stage c W).set c Δ[c].level _ X
  level    := Δ[c].level
  fn₁      := Dinf.fam c
  fn₂      := Dinf.fam c
  fam      := X
  le       := World.le_set (Δ.stage_self c W) _ X
  agree _ hℓ := (World.upTo_set (Δ.stage_self c W) hℓ _ X).symm
  level_ge := le_rfl
  decodes _ _ rd := by
    simp only [Dinf.app_fam]
    exact DecodeAt.mu (by simp [World.set_apply]) le_rfl rd

@[expose]
public noncomputable def BodyFam.fix {Δ : Sig s} {c : Fin s} (hW : Δ.Admissible k W)
    (hc : c.val < k) : BodyFam Δ c W where
  world    := W
  level    := Δ[c].level
  fn₁      := Dinf.fam c
  fn₂      := Dinf.fam c
  fam      := Δ.fix c (Δ.stage c W)
  le       := Δ.stage_le c W
  agree    := Δ.stage_agree hW.levels c
  level_ge := le_rfl
  decodes _ _ rd := by
    simp only [Dinf.app_fam]
    exact Decode.mu (hW.fixed c hc) le_rfl rd

theorem Sig.Sound.index_recompute {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k) :
    ⊨[Δ.recompute c (Δ.stage c W)] Δ.indexVal c ∼ Δ.indexVal c ∈[Δ[c].level]
      Δ.idx c (Δ.stage c W) := by
  have hadm := Δ.recompute_admissible c (Δ.stage_levels hW.levels c)
  obtain ⟨⟨R, d⟩, -, -⟩ :=
    (ih 0 ∅ _ _ _ (WfSig.entry_wf hΔ c).index _ hadm).types (Models.nil _ _ ∅ ∅)
  have d' : ⊨[Δ.stage c W] Δ.indexVal c ∼ Δ.indexVal c ∈[Δ[c].level] R :=
    Decode.agree (Sig.recompute_agree hW hc) d
  rw [Sig.idx, Decode.per_eq d']
  exact d

public theorem Sig.Sound.index {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) :
    ⊨[W] Δ.indexVal c ∼ Δ.indexVal c ∈[Δ[c].level] Δ.idx c (Δ.stage c W) :=
  Decode.extend (Δ.stage_le c W) (Δ.stage_agree hW.levels c)
    (Decode.agree (Sig.recompute_agree hW hc) (ih.index_recompute hΔ hW hc))

public theorem Sig.Sound.models_index {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    (r : i₁ ~ i₂ ∈ₚ Δ.idx c (Δ.stage c W)) :
    Δ ⊨[Δ.recompute c (Δ.stage c W)] (∅ ∷ i₁) ≡ (∅ ∷ i₂) ∶ (∅ ∷ (Δ c).index) :=
  (Models.nil _ _ ∅ ∅).cons (ih.index_recompute hΔ hW hc) r

public theorem Sig.Sound.type_recompute {Δ : Sig s} {c : Fin s} (ih : Δ.Sound c (le_of_lt c.isLt))
    (hlev : Δ.Levels W) {Γ : Ctx c.val m} {A : Tm c.val m} {ρ₁ ρ₂ : ValEnv m}
    (hρ : Δ ⊨[Δ.recompute c (Δ.stage c W)] ρ₁ ≡ ρ₂ ∶ Γ)
    (hA : Δ.prefix (le_of_lt c.isLt) ∣ Γ ⊢ A ∶ 𝓤 (Δ c).level) :
    ∃ R, ⊨[Δ.recompute c (Δ.stage c W)] ⟦ Δ ∣ A ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ ρ₂ ∈[Δ[c].level] R :=
  ((ih m Γ _ _ _ hA _ (Δ.recompute_admissible c (Δ.stage_levels hlev c))).types hρ).1

public theorem Sig.Sound.term_index_stage {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    {Γ : Ctx c.val m} {a : Tm c.val m} {ρ₁ ρ₂ : ValEnv m}
    (hρ : Δ ⊨[Δ.recompute c (Δ.stage c W)] ρ₁ ≡ ρ₂ ∶ Γ)
    (ha : Δ.prefix (le_of_lt c.isLt) ∣ Γ ⊢ a ∶ (Δ c).index.ofClosed) :
    ⟦ Δ ∣ a ⟧ᵈ ρ₁ ~ ⟦ Δ ∣ a ⟧ᵈ ρ₂ ∈ₚ Δ.idx c (Δ.stage c W) := by
  have hadm := Δ.recompute_admissible c (Δ.stage_levels hW.levels c)
  obtain ⟨_, R, d, ra⟩ := ih m Γ _ _ _ ha _ hadm ρ₁ ρ₂ hρ
  have e : ∀ ρ : ValEnv m, ⟦ Δ ∣ (Δ c).index.ofClosed ⟧ᵈ ρ = Δ.indexVal c := fun ρ => by
    rw [Tm.ofClosed, Tm.eval_rename, Sig.indexVal]
    exact congrArg _ (Env.ext fun i => i.elim0)
  rw [e, e] at d
  obtain rfl := Decode.left_eq d (ih.index_recompute hΔ hW hc)
  exact ra

public theorem WfBody.decode {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    {p : Polarity} {Γ : Ctx c.val m} {B : Tm c.val (m + 1)}
    (hB : WfBody (Δ.prefix (le_of_lt c.isLt)) (Δ c).index (Δ c).level p Γ B)
    {ρ₁ ρ₂ : ValEnv m} (hρ : Δ ⊨[Δ.recompute c (Δ.stage c W)] ρ₁ ≡ ρ₂ ∶ Γ)
    (Z : BodyFam Δ c W) :
    ∃ R, ⊨[Z.world] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend Z.fn₁ ρ₁) ∼ ⟦ Δ ∣ B ⟧ᵈ (Env.prepend Z.fn₂ ρ₂)
      ∈[Z.level] R := by
  induction hB with
  | const hA =>
    obtain ⟨R, d⟩ := ih.type_recompute hW.levels hρ hA
    exact ⟨R, by simpa using Z.extend_recompute hW hc d⟩
  | recur ha =>
    have rd := ih.term_index_stage hΔ hW hc hρ ha
    exact ⟨Z.fam _, by simpa using Z.decodes _ _ rd⟩
  | @piDep _ _ _ A B' hA _ ihB =>
    obtain ⟨A_S, dA⟩ := ih.type_recompute hW.levels hρ hA
    obtain ⟨_, d, -⟩ := Decode.pi_eval
      (τ := A.rename Ren.castSucc) (τ' := A.rename Ren.castSucc) (υ := B') (υ' := B')
      (ρ₁ := Env.prepend Z.fn₁ ρ₁) (ρ₂ := Env.prepend Z.fn₂ ρ₂)
      (by simpa using Z.extend_recompute hW hc dA)
      fun a₁ a₂ ra => by simpa [Env.prepend_cons] using ihB (hρ.cons dA ra)
    exact ⟨_, d⟩
  | @sigmaDep _ _ _ A B' hA _ ihB =>
    obtain ⟨A_S, dA⟩ := ih.type_recompute hW.levels hρ hA
    obtain ⟨_, d, -⟩ := Decode.sigma_eval
      (τ := A.rename Ren.castSucc) (τ' := A.rename Ren.castSucc) (υ := B') (υ' := B')
      (ρ₁ := Env.prepend Z.fn₁ ρ₁) (ρ₂ := Env.prepend Z.fn₂ ρ₂)
      (by simpa using Z.extend_recompute hW hc dA)
      fun a₁ a₂ ra => by simpa [Env.prepend_cons] using ihB (hρ.cons dA ra)
    exact ⟨_, d⟩
  | @piArr _ _ _ _ B₂ _ _ ih₁ ih₂ =>
    obtain ⟨_, d₁⟩ := ih₁ hρ
    obtain ⟨_, d, -⟩ := Decode.pi_eval (υ := ⇡ B₂) (υ' := ⇡ B₂)
      (ρ₁ := Env.prepend Z.fn₁ ρ₁) (ρ₂ := Env.prepend Z.fn₂ ρ₂) d₁
      fun _ _ _ => by simpa using ih₂ hρ
    exact ⟨_, d⟩
  | @sigmaProd _ _ _ _ B₂ _ _ ih₁ ih₂ =>
    obtain ⟨_, d₁⟩ := ih₁ hρ
    obtain ⟨_, d, -⟩ := Decode.sigma_eval (υ := ⇡ B₂) (υ' := ⇡ B₂)
      (ρ₁ := Env.prepend Z.fn₁ ρ₁) (ρ₂ := Env.prepend Z.fn₂ ρ₂) d₁
      fun _ _ _ => by simpa using ih₂ hρ
    exact ⟨_, d⟩

public theorem WfBody.decode_of_strengthenLast? {Δ : Sig s} {c : Fin s}
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    {p : Polarity} {Γ : Ctx c.val m} {B : Tm c.val (m + 1)} {B₀ : Tm c.val m}
    (hB : WfBody (Δ.prefix (le_of_lt c.isLt)) (Δ c).index (Δ c).level p Γ B)
    (h : B.strengthenLast? = some B₀)
    {ρ₁ ρ₂ : ValEnv m} (hρ : Δ ⊨[Δ.recompute c (Δ.stage c W)] ρ₁ ≡ ρ₂ ∶ Γ) :
    ∃ R, ∀ F₁ F₂,
      ⊨[Δ.stage c W] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend F₁ ρ₁) ∼ ⟦ Δ ∣ B ⟧ᵈ (Env.prepend F₂ ρ₂)
        ∈[Δ[c].level] R := by
  obtain ⟨R, d⟩ := ih.type_recompute hW.levels hρ (hB.strengthenLast_typed h)
  exact ⟨R, fun _ _ => by
    simpa [← (Tm.strengthenLast?_eq_some_iff B B₀).mp h] using
      Decode.agree (Sig.recompute_agree hW hc) d⟩

public theorem WfBody.decode_eq_of_strengthenLast? {Δ : Sig s} {c : Fin s}
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    {p : Polarity} {Γ : Ctx c.val m} {B : Tm c.val (m + 1)} {B₀ : Tm c.val m}
    (hB : WfBody (Δ.prefix (le_of_lt c.isLt)) (Δ c).index (Δ c).level p Γ B)
    (h : B.strengthenLast? = some B₀)
    {ρ₁ ρ₂ : ValEnv m} (hρ : Δ ⊨[Δ.recompute c (Δ.stage c W)] ρ₁ ≡ ρ₂ ∶ Γ)
    (X Y : BodyFam Δ c W) {R_X R_Y : PER D∞}
    (dX : ⊨[X.world] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend X.fn₁ ρ₁) ∼ ⟦ Δ ∣ B ⟧ᵈ (Env.prepend X.fn₂ ρ₂)
      ∈[X.level] R_X)
    (dY : ⊨[Y.world] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend Y.fn₁ ρ₁) ∼ ⟦ Δ ∣ B ⟧ᵈ (Env.prepend Y.fn₂ ρ₂)
      ∈[Y.level] R_Y) :
    R_X = R_Y := by
  obtain ⟨R, d⟩ := hB.decode_of_strengthenLast? ih hW hc h hρ
  exact (Decode.left_eq dX (X.extend (d X.fn₁ X.fn₂))).trans
    (Decode.left_eq dY (Y.extend (d Y.fn₁ Y.fn₂))).symm

public theorem WfBody.mono {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    {p : Polarity} {Γ : Ctx c.val m} {B : Tm c.val (m + 1)}
    (hB : WfBody (Δ.prefix (le_of_lt c.isLt)) (Δ c).index (Δ c).level p Γ B)
    {ρ₁ ρ₂ : ValEnv m} (hρ : Δ ⊨[Δ.recompute c (Δ.stage c W)] ρ₁ ≡ ρ₂ ∶ Γ)
    (X Y : BodyFam Δ c W) (hXY : X.fam ≤ Y.fam) {R_X R_Y : PER D∞}
    (dX : ⊨[X.world] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend X.fn₁ ρ₁) ∼ ⟦ Δ ∣ B ⟧ᵈ (Env.prepend X.fn₂ ρ₂)
      ∈[X.level] R_X)
    (dY : ⊨[Y.world] ⟦ Δ ∣ B ⟧ᵈ (Env.prepend Y.fn₁ ρ₁) ∼ ⟦ Δ ∣ B ⟧ᵈ (Env.prepend Y.fn₂ ρ₂)
      ∈[Y.level] R_Y) :
    p.select (R_X ≤ R_Y) (R_Y ≤ R_X) := by
  induction hB generalizing R_X R_Y with
  | @const _ p _ _ hA =>
    obtain ⟨R, d⟩ := ih.type_recompute hW.levels hρ hA
    obtain rfl := Decode.left_eq dX (by simpa using X.extend_recompute hW hc d)
    obtain rfl := Decode.left_eq dY (by simpa using Y.extend_recompute hW hc d)
    cases p <;> exact le_rfl
  | recur ha =>
    have rd := ih.term_index_stage hΔ hW hc hρ ha
    obtain rfl := Decode.left_eq dX (by simpa using X.decodes _ _ rd)
    obtain rfl := Decode.left_eq dY (by simpa using Y.decodes _ _ rd)
    exact hXY _
  | @piDep _ p _ _ _ hA _ ihB =>
    obtain ⟨A_S, dAS⟩ := ih.type_recompute hW.levels hρ hA
    obtain ⟨A_X, C_X, domX, codX, rfl⟩ := Decode.pi_inv (by simpa using dX)
    obtain ⟨A_Y, C_Y, domY, codY, rfl⟩ := Decode.pi_inv (by simpa using dY)
    obtain rfl := Decode.left_eq domX (by simpa using X.extend_recompute hW hc dAS)
    obtain rfl := Decode.left_eq domY (by simpa using Y.extend_recompute hW hc dAS)
    cases p <;>
      intro f g hfg a₁ a₂ ra <;>
      exact ihB (hρ.cons dAS ra)
        (by simpa [Env.prepend_cons] using codX a₁ a₂ ra)
        (by simpa [Env.prepend_cons] using codY a₁ a₂ ra) (hfg a₁ a₂ ra)
  | @sigmaDep _ p _ _ _ hA _ ihB =>
    obtain ⟨A_S, dAS⟩ := ih.type_recompute hW.levels hρ hA
    obtain ⟨A_X, C_X, domX, codX, rfl⟩ := Decode.sigma_inv (by simpa using dX)
    obtain ⟨A_Y, C_Y, domY, codY, rfl⟩ := Decode.sigma_inv (by simpa using dY)
    obtain rfl := Decode.left_eq domX (by simpa using X.extend_recompute hW hc dAS)
    obtain rfl := Decode.left_eq domY (by simpa using Y.extend_recompute hW hc dAS)
    cases p <;>
      intro q₁ q₂ hq <;>
      exact ⟨hq.1, ihB (hρ.cons dAS hq.1)
        (by simpa [Env.prepend_cons] using codX _ _ hq.1)
        (by simpa [Env.prepend_cons] using codY _ _ hq.1) hq.2⟩
  | @piArr _ p _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨A_X, C_X, domX, codX, rfl⟩ := Decode.pi_inv (by simpa using dX)
    obtain ⟨A_Y, C_Y, domY, codY, rfl⟩ := Decode.pi_inv (by simpa using dY)
    have h₁ := ih₁ hρ domX domY
    cases p with
    | pos =>
      intro f g hfg a₁ a₂ raY
      have raX := h₁ raY
      exact ih₂ hρ (by simpa using codX a₁ a₂ raX) (by simpa using codY a₁ a₂ raY) (hfg a₁ a₂ raX)
    | neg =>
      intro f g hfg a₁ a₂ raX
      have raY := h₁ raX
      exact ih₂ hρ (by simpa using codX a₁ a₂ raX) (by simpa using codY a₁ a₂ raY) (hfg a₁ a₂ raY)
  | @sigmaProd _ p _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨A_X, C_X, domX, codX, rfl⟩ := Decode.sigma_inv (by simpa using dX)
    obtain ⟨A_Y, C_Y, domY, codY, rfl⟩ := Decode.sigma_inv (by simpa using dY)
    have h₁ := ih₁ hρ domX domY
    cases p with
    | pos =>
      intro q₁ q₂ hq
      have r₁ := h₁ hq.1
      exact ⟨r₁, ih₂ hρ (by simpa using codX _ _ hq.1) (by simpa using codY _ _ r₁) hq.2⟩
    | neg =>
      intro q₁ q₂ hq
      have r₁ := h₁ hq.1
      exact ⟨r₁, ih₂ hρ (by simpa using codX _ _ r₁) (by simpa using codY _ _ hq.1) hq.2⟩

public theorem Sig.Sound.body {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) (Z : BodyFam Δ c W) (j : Fin (Δ c).arity)
    (r : i ~ i' ∈ₚ Δ.idx c (Δ.stage c W)) :
    ∃ R, ⊨[Z.world] Δ.bodyVal c j Z.fn₁ i ∼ Δ.bodyVal c j Z.fn₂ i' ∈[Z.level] R := by
  simpa [Sig.bodyVal] using
    (Sig.body_wf hΔ c j).decode hΔ ih hW hc (ih.models_index hΔ hW hc r) Z

public theorem Sig.Sound.decodes {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    (Z : BodyFam Δ c W) (j : Fin (Δ c).arity) :
    Decodes Z.world (Δ.idx c (Δ.stage c W)) (Δ.bodyVal c j Z.fn₁) (Δ.bodyVal c j Z.fn₂) :=
  fun _ _ r => ⟨Z.level, ih.body hΔ hW hc Z j r⟩

theorem Sig.fix_extend {Δ : Sig s} {c : Fin s} (hW : Δ.Admissible k W) (hc : c.val < k)
    (d : ⊨[(Δ.stage c W).set c Δ[c].level _ (Δ.fix c (Δ.stage c W))] u ∼ v ∈[Δ[c].level] R) :
    ⊨[W] u ∼ v ∈[Δ[c].level] R := by
  obtain ⟨hle, hag⟩ := Sig.fix_world hW hc
  exact Decode.extend hle hag d

theorem Sig.body_mono {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) {X Y : Δ.idx c (Δ.stage c W) →ₚ PER D∞}
    (hXY : X ≤ Y) (j : Fin (Δ c).arity) (r : i ~ i' ∈ₚ Δ.idx c (Δ.stage c W))
    (m : u ~ u' ∈ₚ Decode.per ((Δ.stage c W).set c Δ[c].level _ X)
      (Δ.bodyVal c j (Dinf.fam c) i) (Δ.bodyVal c j (Dinf.fam c) i')) :
    u ~ u' ∈ₚ Decode.per ((Δ.stage c W).set c Δ[c].level _ Y)
      (Δ.bodyVal c j (Dinf.fam c) i) (Δ.bodyVal c j (Dinf.fam c) i') := by
  obtain ⟨RX, dX⟩ := ih.body hΔ hW hc (BodyFam.set Δ c W X) j r
  obtain ⟨RY, dY⟩ := ih.body hΔ hW hc (BodyFam.set Δ c W Y) j r
  dsimp only [BodyFam.set] at dX dY
  rw [Decode.per_eq dX] at m
  rw [Decode.per_eq dY]
  exact (Sig.body_wf hΔ c j).mono hΔ ih hW hc (ih.models_index hΔ hW hc r)
    (BodyFam.set Δ c W X) (BodyFam.set Δ c W Y) hXY
    (by simpa [Sig.bodyVal, BodyFam.set] using dX)
    (by simpa [Sig.bodyVal, BodyFam.set] using dY) m

public theorem Sig.read_mono {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) {X Y : Δ.idx c (Δ.stage c W) →ₚ PER D∞}
    (hXY : X ≤ Y) (i x y : D∞) (h : Δ.read c (Δ.stage c W) X i x y) :
    Δ.read c (Δ.stage c W) Y i x y := by
  obtain ⟨i', j, u, u', r, rfl, rfl, m⟩ := h
  exact ⟨i', j, u, u', r, rfl, rfl, Sig.body_mono hΔ ih hW hc hXY j r m⟩

public theorem Sig.fix_closed {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) :
    Δ.Closed c (Δ.stage c W) (Δ.fix c (Δ.stage c W)) :=
  fun i x y h _ hX => hX i x y (Sig.read_mono hΔ ih hW hc (Δ.fix_le hX) i x y h)

public theorem Sig.fix_intro {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) (j : Fin (Δ c).arity)
    (r : i ~ i' ∈ₚ Δ.idx c (Δ.stage c W))
    (h : ⊨[W] Δ.bodyVal c j (Dinf.fam c) i ∼ Δ.bodyVal c j (Dinf.fam c) i' ∈[K] R)
    (x : u ~ u' ∈ₚ R) :
    Dinf.inj j u ~ Dinf.inj j u' ∈ₚ (Δ.fix c (Δ.stage c W)) i := by
  obtain ⟨R', d⟩ := ih.body hΔ hW hc (BodyFam.set Δ c W (Δ.fix c (Δ.stage c W))) j r
  dsimp only [BodyFam.set] at d
  obtain rfl := Decode.left_eq h (Sig.fix_extend hW hc d)
  refine Sig.fix_closed hΔ ih hW hc i _ _ ⟨i', j, u, u', r, rfl, rfl, ?_⟩
  rw [Decode.per_eq d]
  exact x

public theorem Sig.read_fix {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) {X : Δ.idx c (Δ.stage c W) →ₚ PER D∞}
    (hX : X ≤ Δ.fix c (Δ.stage c W)) (j : Fin (Δ c).arity)
    (r : i ~ i' ∈ₚ Δ.idx c (Δ.stage c W)) (r' : i ~ i'' ∈ₚ Δ.idx c (Δ.stage c W))
    (r₀ : i₀ ~ i'' ∈ₚ Δ.idx c (Δ.stage c W))
    (m : u ~ u' ∈ₚ Decode.per ((Δ.stage c W).set c Δ[c].level _ X)
      (Δ.bodyVal c j (Dinf.fam c) i) (Δ.bodyVal c j (Dinf.fam c) i')) :
    ∃ RB, (⊨[W] Δ.bodyVal c j (Dinf.fam c) i₀ ∼ Δ.bodyVal c j (Dinf.fam c) i'' ∈[Δ[c].level] RB) ∧
      u ~ u' ∈ₚ RB := by
  let hF := BodyFam.set Δ c W (Δ.fix c (Δ.stage c W))
  have mFix := Sig.body_mono hΔ ih hW hc hX j r m
  have hsh := (ih.decodes hΔ hW hc hF j).shift r r' r₀
  obtain ⟨RB, dB⟩ := ih.body hΔ hW hc hF j r₀
  dsimp only [hF, BodyFam.set] at hsh dB
  rw [hsh, Decode.per_eq dB] at mFix
  exact ⟨RB, Sig.fix_extend hW hc dB, mFix⟩

end Realizability
