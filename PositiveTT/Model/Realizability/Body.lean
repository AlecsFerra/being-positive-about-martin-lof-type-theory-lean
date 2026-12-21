module

public import PositiveTT.Model.Realizability.Valid
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties
public import PositiveTT.Typing.Positivity

namespace Realizability

open Realizability

@[simp]
public theorem Env.get_cons_last (ρ : ValEnv (n + 1)) (d : D∞) :
    (ρ ∷ d).get (Fin.last (n + 1)) = ρ.get (Fin.last n) := by
  simp [← Fin.succ_last]

public theorem Env.Agree.cons_last (h : Env.Agree (Fin.last n) ρ₁ ρ₂) (d : D∞) :
    Env.Agree (Fin.last (n + 1)) (ρ₁ ∷ d) (ρ₂ ∷ d) :=
  Fin.succ_last n ▸ h.cons d

public theorem Env.Agree.eval_castSucc (h : Env.Agree (Fin.last n) ρ σ) (A : Tm s n) :
    ⟦ Δ ∣ A.rename Ren.castSucc ⟧ᵈ ρ = ⟦ Δ ∣ A.rename Ren.castSucc ⟧ᵈ σ :=
  Tm.eval_agree _ (Tm.occurs_castSucc A) h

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
    (j : Fin (Δ.prefix hk)[c].arity) {c' : Nat} (d v : D∞) :
    Δ.recVal hk c e ρ d (Dinf.inj c' j v)
      = ⟦ Δ ∣ e j ⟧ᵈ (ρ ∷ d ∷ ⟦ Δ ∣ (Δ (Fin.castLE hk c)).body j ∣ Fin.last 1 ⟧ᵃ
          (∅ ∷ Dinf.fam c ∷ d) (Dinf.graph (Δ.recVal hk c e ρ)) v) := by
  simp [Sig.recVal, Dinf.recursor_fix, Sig.descEnv_body Δ hk c j]

@[simp]
theorem Sig.eval_recursor (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (ρ : ValEnv n) (d x : D∞) :
    Dinf.app (Dinf.app (⟦ Δ ∣ (Δ.prefix hk)[c].recursor e ⟧ᵈ ρ) d) x = Δ.recVal hk c e ρ d x := by
  simp [Decl.recursor, Sig.recVal]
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
    (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (ix u : Tm k n) (ρ : ValEnv n) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].up j e ix u ⟧ᵈ ρ
      = ⟦ Δ ∣ (Δ (Fin.castLE hk c)).body j ∣ Fin.last 1 ⟧ᵃ (∅ ∷ Dinf.fam c ∷ ⟦ Δ ∣ ix ⟧ᵈ ρ)
          (Dinf.graph (Δ.recVal hk c e ρ)) (⟦ Δ ∣ u ⟧ᵈ ρ) := by
  simp [Decl.up, Tm.eval_act, Sig.decl_body_zero, Dinf.graph,
    Tm.actDen_embed (Nat.le_of_lt c.isLt) (fun _ => rfl)]
  rfl

public theorem Sig.eval_down (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (j : Fin (Δ.prefix hk)[c].arity)
    (ix u : Tm k n) (ρ : ValEnv n) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].down j ix u ⟧ᵈ ρ
      = ⟦ Δ ∣ (Δ (Fin.castLE hk c)).body j ∣ Fin.last 1 ⟧ᵃ (∅ ∷ Dinf.fam c ∷ ⟦ Δ ∣ ix ⟧ᵈ ρ)
          (ƛₛ _ y ↦ Dinf.fst y) (⟦ Δ ∣ u ⟧ᵈ ρ) := by
  simp [Decl.down, Tm.eval_act, Sig.decl_body_zero,
    Tm.actDen_embed (Nat.le_of_lt c.isLt) (fun _ => rfl)]
  rfl

public theorem Sig.eval_methodTy (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity)
    (P : Tm k (n + 2)) (ρ : ValEnv n) (d v : D∞) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].methodTy j P ⟧ᵈ (ρ ∷ d ∷ v)
      = ⟦ Δ ∣ P ⟧ᵈ (ρ ∷ d ∷ Dinf.inj c j
          (⟦ Δ ∣ (Δ (Fin.castLE hk c)).body j ∣ Fin.last 1 ⟧ᵃ (∅ ∷ Dinf.fam c ∷ d)
            (ƛₛ _ y ↦ Dinf.fst y) v)) := by
  simp [Decl.methodTy, Tm.eval_weakenUnder2, Sig.eval_down Δ hk c j]

theorem Sig.Sound.index_stage {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k) :
    ⊨[Δ.stage c W] Δ.indexVal c ∼ Δ.indexVal c ∈[Δ[c].level] Δ.idx c (Δ.stage c W) := by
  obtain ⟨⟨R, d⟩, -, -⟩ := (ih 0 ∅ _ _ _ (WfSig.entry_wf hΔ c).index _
    (Δ.recompute_admissible c (Δ.stage_levels hW.levels c) (hW.finite.stage Δ c))).types
      (Models.nil _ _ ∅ ∅)
  have d' : ⊨[Δ.stage c W] Δ.indexVal c ∼ Δ.indexVal c ∈[Δ[c].level] R :=
    Decode.agree (Sig.recompute_agree hW hc (Δ.stageLike_stage c W)) d
  simpa [Sig.idx, Decode.per_eq d'] using d'

public theorem Sig.Sound.index {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) :
    ⊨[W] Δ.indexVal c ∼ Δ.indexVal c ∈[Δ[c].level] Δ.idx c (Δ.stage c W) :=
  Decode.extend (Δ.stage_le c W) (Δ.stage_agree hW.levels c) (ih.index_stage hΔ hW hc)

public theorem Sig.Sound.body {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) (hV : Δ.StageLike c W V) (hlev : Δ.Levels V)
    (hfin : V.Finite) (ha : c.val ≤ a) (X : Δ.idx c (Δ.stage c W) →ₚ PER D∞)
    (hX : V a = some ⟨Δ[c].level, Δ.idx c (Δ.stage c W), X⟩) (j : Fin (Δ c).arity)
    (r : i ~ i' ∈ₚ Δ.idx c (Δ.stage c W)) :
    ∃ R, ⊨[V] Δ.bodyVal c j (Dinf.fam a) i ∼ Δ.bodyVal c j (Dinf.fam a) i' ∈[Δ[c].level] R := by
  have hadm := Δ.recompute_admissible c hlev hfin
  have agree : World.Agree Δ[c].level (Δ.recompute c V) V := Sig.recompute_agree hW hc hV
  have dIV := Decode.extend hV.le (hV.agree hlev) (ih.index_stage hΔ hW hc)
  have dIR := Decode.agree agree.symm dIV
  have hXR : Δ.recompute c V a = some ⟨Δ[c].level, Δ.idx c (Δ.stage c W), X⟩ := by
    simp [Sig.recompute, show ¬ (a < s ∧ a < c.val) by omega, hX]
  obtain ⟨F, dFam, hF⟩ := Decode.pi_eval
    (υ := 𝓤 (Δ c).level) (υ' := 𝓤 (Δ c).level)
    (dIR.cumul (Nat.le_succ _)) fun _ _ _ => ⟨_, by simp; exact Decode.univ _⟩
  have rX : Dinf.fam a ~ Dinf.fam a ∈ₚ PiRel Dinf.app _ F := by
    intro d d' rd
    rw [hF d d' _ _ rd (by simp; exact Decode.univ _)]
    exact univRel_iff.mpr ⟨_, by simp; exact DecodeAt.mu hXR le_rfl rd⟩
  have hρ := ((Models.nil _ _ ∅ ∅).cons dFam rX).cons (τ := ⇡ (Δ c).index)
    (by simpa [Sig.indexVal] using dIR) r
  obtain ⟨⟨R, d⟩, -, -⟩ := (ih _ _ _ _ _ (Sig.body_typed hΔ c j) _ hadm).types hρ
  exact ⟨R, Decode.agree agree d⟩

public theorem Sig.Sound.body_set {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    (ha : W.Fresh c a) (X : Δ.idx c (Δ.stage c W) →ₚ PER D∞) (j : Fin (Δ c).arity)
    (r : i ~ i' ∈ₚ Δ.idx c (Δ.stage c W)) :
    ∃ R, ⊨[(Δ.stage c W).set a Δ[c].level _ X]
      Δ.bodyVal c j (Dinf.fam a) i ∼ Δ.bodyVal c j (Dinf.fam a) i' ∈[Δ[c].level] R := by
  have := c.isLt
  obtain ⟨sv, lev⟩ := Δ.stageLike_set hW.levels ha _ X
  exact ih.body hΔ hW hc sv lev ((hW.finite.stage Δ c).set _ _ _ _)
    (by rcases ha with rfl | ⟨hs, -⟩ <;> omega) X (by simp [World.set_apply]) j r

public theorem Sig.Sound.decodes {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    (ha : W.Fresh c a) (X : Δ.idx c (Δ.stage c W) →ₚ PER D∞) (j : Fin (Δ c).arity) :
    Decodes ((Δ.stage c W).set a Δ[c].level _ X) (Δ.idx c (Δ.stage c W))
      (Δ.bodyVal c j (Dinf.fam a)) (Δ.bodyVal c j (Dinf.fam a)) :=
  fun _ _ r => ⟨_, ih.body_set hΔ hW hc ha X j r⟩

theorem Sig.fix_extend {Δ : Sig s} {c : Fin s} (hW : Δ.Admissible k W) (hc : c.val < k)
    (d : ⊨[(Δ.stage c W).set c Δ[c].level _ (Δ.fix c (Δ.stage c W))] u ∼ v ∈[Δ[c].level] R) :
    ⊨[W] u ∼ v ∈[Δ[c].level] R := by
  obtain ⟨hle, hag⟩ := Sig.fix_world hW hc
  exact Decode.extend hle hag d

@[simp]
public theorem Polarity.mem_src_piRel (p : Polarity) {F₀ : A₀ →ₚ PER D∞} {F₁ : A₁ →ₚ PER D∞} :
    x ~ y ∈ₚ p.src (PiRel ap A₀ F₀) (PiRel ap A₁ F₁) ↔
      ∀ z z', z ~ z' ∈ₚ p.src A₀ A₁ → ap x z ~ ap y z' ∈ₚ p.src (F₀ z) (F₁ z) := by
  cases p <;> rfl

@[simp]
public theorem Polarity.mem_src_sigmaRel (p : Polarity) {F₀ : A₀ →ₚ PER D∞} {F₁ : A₁ →ₚ PER D∞} :
    x ~ y ∈ₚ p.src (SigmaRel π₁ π₂ A₀ F₀) (SigmaRel π₁ π₂ A₁ F₁) ↔
      π₁ x ~ π₁ y ∈ₚ p.src A₀ A₁ ∧ π₂ x ~ π₂ y ∈ₚ p.src (F₀ (π₁ x)) (F₁ (π₁ x)) := by
  cases p <;> rfl

@[simp]
public theorem Polarity.src_apply_src (p : Polarity) (f g : α → β) (a b : α) :
    p.src (f (p.src a b)) (g (p.src b a)) = p.src (f a) (g a) := by
  cases p <;> rfl

public theorem Polarity.rel_src (p : Polarity) (h : a ~ a' ∈ₚ p.src A B)
    (h' : b ~ b' ∈ₚ p.src B A) : p.src a b ~ p.src a' b' ∈ₚ A := by
  cases p <;> assumption

theorem Positive.decode_mono (hB : Θ ∣ Γ ⊢[p, I', q] B) (hbdd : BddAbove ({W₁, W₂} : Set World))
    (hag : ∀ ℓ < k, World.Agree ℓ W₁ W₂) (hX : W₁ a₁ = some ⟨l, I, X⟩)
    (hY : W₂ a₂ = some ⟨l, I, Y⟩) (hXY : X ≤ Y) (hρ : ρ₁.get (Fin.last _) = Dinf.fam a₁)
    (hσ : σ₁.get (Fin.last _) = Dinf.fam a₂)
    (ag₁ : Env.Agree (Fin.last _) ρ₁ σ₁) (ag₂ : Env.Agree (Fin.last _) ρ₂ σ₂)
    (h₁ : ⊨[W₁] ⟦ Δ ∣ B ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ B ⟧ᵈ ρ₂ ∈[k] R)
    (h₂ : ⊨[W₂] ⟦ Δ ∣ B ⟧ᵈ σ₁ ∼ ⟦ Δ ∣ B ⟧ᵈ σ₂ ∈[k] R') : p.src R R' ≤ p.src R' R := by
  induction hB generalizing R R' with
  | leaf =>
    obtain rfl :=
      Decode.meet_eq hbdd hag (by simpa [ag₁.eval_castSucc, ag₂.eval_castSucc] using h₁) h₂
    simp
  | @family _ _ a =>
    simp [hρ] at h₁
    simp [hσ] at h₂
    obtain ⟨_, _, _, _, entry₁, -, -, -, -, rfl⟩ := DecodeAt.mu_left h₁
    obtain ⟨_, _, _, _, entry₂, -, -, -, -, rfl⟩ := DecodeAt.mu_left h₂
    cases hX.symm.trans entry₁
    cases hY.symm.trans entry₂
    simpa [Polarity.src, ag₁.eval_castSucc] using hXY _
  | pi _ _ ih =>
    obtain ⟨A₁, F₁, dom₁, cod₁, rfl⟩ :=
      Decode.pi_inv (by simpa using h₁ : ⊨[W₁] Dinf.pi _ _ ∼ Dinf.pi _ _ ∈[_] R)
    obtain ⟨A₂, F₂, dom₂, cod₂, rfl⟩ :=
      Decode.pi_inv (by simpa using h₂ : ⊨[W₂] Dinf.pi _ _ ∼ Dinf.pi _ _ ∈[_] R')
    obtain rfl :=
      Decode.meet_eq hbdd hag (by simpa [ag₁.eval_castSucc, ag₂.eval_castSucc] using dom₁) dom₂
    intro f g r
    simp at r ⊢
    exact fun d d' rd => ih (by simpa using hρ) (by simpa using hσ) (ag₁.cons_last d)
      (ag₂.cons_last d') (by simpa using cod₁ d d' rd) (by simpa using cod₂ d d' rd) (r d d' rd)
  | sigma _ _ ih =>
    obtain ⟨A₁, F₁, dom₁, cod₁, rfl⟩ :=
      Decode.sigma_inv (by simpa using h₁ : ⊨[W₁] Dinf.sigma _ _ ∼ Dinf.sigma _ _ ∈[_] R)
    obtain ⟨A₂, F₂, dom₂, cod₂, rfl⟩ :=
      Decode.sigma_inv (by simpa using h₂ : ⊨[W₂] Dinf.sigma _ _ ∼ Dinf.sigma _ _ ∈[_] R')
    obtain rfl :=
      Decode.meet_eq hbdd hag (by simpa [ag₁.eval_castSucc, ag₂.eval_castSucc] using dom₁) dom₂
    intro x y r
    simp at r ⊢
    exact ⟨r.1, ih (by simpa using hρ) (by simpa using hσ) (ag₁.cons_last _) (ag₂.cons_last _)
      (by simpa using cod₁ _ _ r.1) (by simpa using cod₂ _ _ r.1) r.2⟩
  | @arr _ _ _ q _ _ _ ih₁ ih₂ =>
    obtain ⟨A₁, F₁, dom₁, cod₁, rfl⟩ :=
      Decode.pi_inv (by simpa using h₁ : ⊨[W₁] Dinf.pi _ _ ∼ Dinf.pi _ _ ∈[_] R)
    obtain ⟨A₂, F₂, dom₂, cod₂, rfl⟩ :=
      Decode.pi_inv (by simpa using h₂ : ⊨[W₂] Dinf.pi _ _ ∼ Dinf.pi _ _ ∈[_] R')
    intro f g r
    simp at r ⊢
    intro d d' rd
    have w : d ~ d' ∈ₚ q.src A₁ A₂ := by simpa using ih₁ hρ hσ ag₁ ag₂ dom₁ dom₂ (by simpa using rd)
    simpa using ih₂ hρ hσ ag₁ ag₂ (by simpa using cod₁ _ _ (Polarity.rel_src _ w rd))
      (by simpa using cod₂ _ _ (Polarity.rel_src _ rd w)) (by simpa using r d d' w)
  | @prod _ _ q _ _ _ _ ih₁ ih₂ =>
    obtain ⟨A₁, F₁, dom₁, cod₁, rfl⟩ :=
      Decode.sigma_inv (by simpa using h₁ : ⊨[W₁] Dinf.sigma _ _ ∼ Dinf.sigma _ _ ∈[_] R)
    obtain ⟨A₂, F₂, dom₂, cod₂, rfl⟩ :=
      Decode.sigma_inv (by simpa using h₂ : ⊨[W₂] Dinf.sigma _ _ ∼ Dinf.sigma _ _ ∈[_] R')
    intro x y r
    simp at r ⊢
    have w : Dinf.fst x ~ Dinf.fst y ∈ₚ q.src A₂ A₁ := by
      simpa using ih₁ hρ hσ ag₁ ag₂ dom₁ dom₂ r.1
    refine ⟨w, ?_⟩
    simpa using ih₂ hρ hσ ag₁ ag₂ (by simpa using cod₁ _ _ (Polarity.rel_src _ r.1 w))
      (by simpa using cod₂ _ _ (Polarity.rel_src _ w r.1)) (by simpa using r.2)

public theorem Positive.decode_mono_set (pos : Θ ∣ Γ ⊢⁺[I', q] A) {S : World} {X Y : I →ₚ PER D∞}
    (ha : S a = none) (hb : S b = none) (hab : a ≠ b) (hXY : X ≤ Y)
    (h₁ : ⊨[S.set a l I X] ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.fam a ∷ i₁) ∼ ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.fam a ∷ i₂)
      ∈[l] R)
    (h₂ : ⊨[S.set b l I Y] ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.fam b ∷ i₁) ∼ ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.fam b ∷ i₂)
      ∈[l] R')
    (r : x ~ y ∈ₚ R) : x ~ y ∈ₚ R' := by
  refine pos.decode_mono (l := l) ?_ ?_ ?_ ?_ hXY rfl rfl ?_ ?_ h₁ h₂ r
  · exact World.bddAbove_set ha hb hab I I X Y
  · exact fun _ hℓ => (World.upTo_set ha hℓ I X).trans (World.upTo_set hb hℓ I Y).symm
  all_goals simp [World.set_apply]

theorem Sig.body_mono {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) {X Y : Δ.idx c (Δ.stage c W) →ₚ PER D∞}
    (hXY : X ≤ Y) (j : Fin (Δ c).arity)
    (r : i ~ i' ∈ₚ Δ.idx c (Δ.stage c W))
    (m : u ~ u' ∈ₚ Decode.per ((Δ.stage c W).set c Δ[c].level _ X)
      (Δ.bodyVal c j (Dinf.fam c) i) (Δ.bodyVal c j (Dinf.fam c) i')) :
    u ~ u' ∈ₚ Decode.per ((Δ.stage c W).set c Δ[c].level _ Y)
      (Δ.bodyVal c j (Dinf.fam c) i) (Δ.bodyVal c j (Dinf.fam c) i') := by
  have := c.isLt
  obtain ⟨a, hs, ha⟩ := hW.finite.fresh s
  have f₀ : W.Fresh c c.val := .inl rfl
  have f₁ : W.Fresh c a := .inr ⟨hs, ha⟩
  have pos := Sig.body_positive hΔ c j
  obtain ⟨_, d₁⟩ := ih.body_set hΔ hW hc f₀ X j r
  obtain ⟨_, d₂⟩ := ih.body_set hΔ hW hc f₁ Y j r
  obtain ⟨_, d₃⟩ := ih.body_set hΔ hW hc f₀ Y j r
  simp [Decode.per_eq d₁, Decode.per_eq d₃] at m ⊢
  exact pos.decode_mono_set (Δ.stage_none f₁) (Δ.stage_none f₀) (by omega) le_rfl d₂ d₃
    (pos.decode_mono_set (Δ.stage_none f₀) (Δ.stage_none f₁) (by omega) hXY d₁ d₂ m)

public theorem Sig.read_mono {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) {X Y : Δ.idx c (Δ.stage c W) →ₚ PER D∞}
    (hXY : X ≤ Y) (i x y : D∞)
    (h : Δ.read c (Δ.stage c W) X i x y) : Δ.read c (Δ.stage c W) Y i x y := by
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
    Dinf.inj c j u ~ Dinf.inj c j u' ∈ₚ (Δ.fix c (Δ.stage c W)) i := by
  obtain ⟨_, d⟩ := ih.body_set hΔ hW hc (.inl rfl) (Δ.fix c (Δ.stage c W)) j r
  obtain rfl := Decode.left_eq h (Sig.fix_extend hW hc d)
  exact Sig.fix_closed hΔ ih hW hc i _ _ ⟨i', j, u, u', r, rfl, rfl, by simpa [Decode.per_eq d]⟩

public theorem Sig.read_fix {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) {X : Δ.idx c (Δ.stage c W) →ₚ PER D∞}
    (hX : X ≤ Δ.fix c (Δ.stage c W)) (j : Fin (Δ c).arity)
    (r : i ~ i' ∈ₚ Δ.idx c (Δ.stage c W)) (r' : i ~ i'' ∈ₚ Δ.idx c (Δ.stage c W))
    (r₀ : i₀ ~ i'' ∈ₚ Δ.idx c (Δ.stage c W))
    (m : u ~ u' ∈ₚ Decode.per ((Δ.stage c W).set c Δ[c].level _ X)
      (Δ.bodyVal c j (Dinf.fam c) i) (Δ.bodyVal c j (Dinf.fam c) i')) :
    ∃ RB, (⊨[W] Δ.bodyVal c j (Dinf.fam c) i₀ ∼ Δ.bodyVal c j (Dinf.fam c) i'' ∈[Δ[c].level] RB) ∧
      u ~ u' ∈ₚ RB := by
  obtain ⟨RB, dB⟩ := ih.body_set hΔ hW hc (.inl rfl) (Δ.fix c (Δ.stage c W)) j r₀
  refine ⟨RB, Sig.fix_extend hW hc dB, ?_⟩
  simpa [(ih.decodes hΔ hW hc (.inl rfl) _ j).shift r r' r₀, Decode.per_eq dB] using
    Sig.body_mono hΔ ih hW hc hX j r m

public theorem Sig.read_fresh {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    {X : Δ.idx c (Δ.stage c W) →ₚ PER D∞} (j : Fin (Δ c).arity)
    (r : i ~ i' ∈ₚ Δ.idx c (Δ.stage c W)) (r' : i ~ i'' ∈ₚ Δ.idx c (Δ.stage c W))
    (r₀ : i₀ ~ i'' ∈ₚ Δ.idx c (Δ.stage c W))
    (m : u ~ u' ∈ₚ Decode.per ((Δ.stage c W).set c Δ[c].level _ X)
      (Δ.bodyVal c j (Dinf.fam c) i) (Δ.bodyVal c j (Dinf.fam c) i')) :
    ∃ a R, W a = none ∧
      (⊨[W.set a Δ[c].level _ X]
        Δ.bodyVal c j (Dinf.fam a) i₀ ∼ Δ.bodyVal c j (Dinf.fam a) i'' ∈[Δ[c].level] R) ∧
      u ~ u' ∈ₚ R := by
  have := c.isLt
  obtain ⟨a, hs, ha⟩ := hW.finite.fresh s
  have f₀ : W.Fresh c c.val := .inl rfl
  have f₁ : W.Fresh c a := .inr ⟨hs, ha⟩
  obtain ⟨_, d₀⟩ := ih.body_set hΔ hW hc f₀ X j r₀
  obtain ⟨R, d₁⟩ := ih.body_set hΔ hW hc f₁ X j r₀
  refine ⟨a, R, ha, Decode.extend (fun n e he => ?_) (fun ℓ hℓ => ?_) d₁,
    (Sig.body_positive hΔ c j).decode_mono_set (Δ.stage_none f₀) (Δ.stage_none f₁) (by omega)
      le_rfl d₀ d₁
      (by simpa [(ih.decodes hΔ hW hc f₀ X j).shift r r' r₀, Decode.per_eq d₀] using m)⟩
  · simp [World.set_apply] at he ⊢
    split_ifs at he ⊢
    exacts [he, Δ.stage_le c W n e he]
  · simpa [World.Agree, World.upTo_set (Δ.stage_none f₁) hℓ, World.upTo_set ha hℓ] using
      Δ.stage_agree hW.levels c ℓ hℓ

end Realizability
