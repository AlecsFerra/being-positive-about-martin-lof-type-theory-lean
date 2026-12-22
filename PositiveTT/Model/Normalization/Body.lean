module

public import PositiveTT.Model.Normalization.Valid
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties
public import Mathlib.Order.FixedPoints
public import PositiveTT.Typing.Positivity

namespace Normalization

open Normalization

public theorem Sig.eval_indexTy (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (ρ : ValEnv n) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].indexTy ⟧ᵈ ρ = Sig.indexVal Δ (Fin.castLE hk c) := by
  simp [Decl.indexTy, Sig.decl, Tm.ofClosed, Tm.eval_rename,
    Tm.eval_embed (Nat.le_of_lt c.isLt) (fun _ => rfl), Sig.indexVal]
  exact congrArg _ (Env.ext fun i => i.elim0)

public theorem Sig.eval_body (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity) (X i : Tm k n) (ρ : ValEnv n) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].body j [/ X , i ] ⟧ᵈ ρ
      = Sig.bodyVal Δ (Fin.castLE hk c) j (⟦ Δ ∣ X ⟧ᵈ ρ) (⟦ Δ ∣ i ⟧ᵈ ρ) := by
  have hnil : (Subst.nil : Subst 0 n k).eval Δ ρ = ∅ := funext fun i => i.elim0
  rw [Sig.decl_body_subst2, Tm.eval_subst, Sig.decl_body_zero, Subst.pair,
    Subst.eval_extend, Subst.eval_extend, hnil]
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
      = ⟦ Δ ∣ P ⟧ᵈ
        (ρ ∷ d ∷ ⟦ Δ ∣ Tm.ctor c j ((Δ.prefix hk)[c].comap j # 1 # 0) ⟧ᵈ (ρ ∷ d ∷ v)) := by
  simp [Decl.methodTy, Tm.eval_subst2, Tm.eval_weakenUnder2]

public theorem Sig.Sound.index_stage {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k) :
    ⊨[Δ.stage c W] Sig.indexVal Δ c ∼ Sig.indexVal Δ c ∈[Δ[c].level]
      Sig.idx Δ c (Δ.stage c W) := by
  obtain ⟨⟨R, d⟩, -, -⟩ := (ih 0 ∅ _ _ _ (WfSig.entry_wf hΔ c).index _
    (Sig.recompute_admissible Δ c (Δ.stage_levels hW.levels c) (hW.good.stage Δ c))).types
      (Models.nil _ _ ∅ ∅)
  have d' : ⊨[Δ.stage c W] Sig.indexVal Δ c ∼ Sig.indexVal Δ c ∈[Δ[c].level] R :=
    Decode.agree (Sig.recompute_agree hW hc) d
  simpa [Sig.idx, Decode.per_eq d'] using d'

public theorem Sig.Sound.index {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k) :
    ⊨[W] Sig.indexVal Δ c ∼ Sig.indexVal Δ c ∈[Δ[c].level] Sig.idx Δ c (Δ.stage c W) :=
  Decode.extend (Δ.stage_le c W) (Δ.stage_agree hW.levels c) (ih.index_stage hΔ hW hc)

public theorem Sig.Sound.index_eq {Δ : Sig s} {c : Fin k} (hΔ : ⊢ Δ) (hk : k ≤ s)
    (ih : Δ.Sound c (le_of_lt (Fin.castLE hk c).isLt)) (hW : Δ.Admissible k W)
    (d : ⊨[W] ⟦ Δ ∣ (Δ.prefix hk)[c].indexTy ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ (Δ.prefix hk)[c].indexTy ⟧ᵈ ρ₂ ∈[ℓ] R) :
    R = Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) :=
  Decode.left_eq (by simpa [Sig.eval_indexTy] using d) (Sig.Sound.index hΔ ih hW c.isLt)

@[expose]
public def Env.inst (ρ : ValEnv n) (x : D∞) : ValEnv (n + 1) := Fin.cases x ρ

@[simp]
public theorem Env.inst_last (ρ : ValEnv n) (x : D∞) : (ρ.inst x).get (Fin.last n) = x := by
  simp [Env.inst]

@[simp]
public theorem Env.inst_nil (x : D∞) : (∅ : ValEnv 0).inst x = ∅ ∷ x :=
  funext fun i => match i with | 0 => rfl

@[simp]
public theorem Env.inst_cons (ρ : ValEnv n) (x d : D∞) : (ρ ∷ d).inst x = ρ.inst x ∷ d := by
  funext i
  induction i using Fin.cases with
  | zero => exact (Env.cons_castSucc (ρ.inst x) d 0).symm
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      show (ρ ∷ d) (Fin.last n) = (ρ.inst x ∷ d) (Fin.last (n + 1))
      simp
    | cast i => exact (Env.cons_castSucc ρ d i).trans (Env.cons_castSucc (ρ.inst x) d i.succ).symm

@[simp]
public theorem Env.inst_rename (ρ : ValEnv n) (x : D∞) : (ρ.inst x).rename Ren.castSucc = ρ := by
  funext i
  simp [Env.inst, Ren.castSucc, Fin.rev_castSucc]

@[simp]
public theorem Tm.eval_castSucc_inst (t : Tm s n) (ρ : ValEnv n) (x : D∞) :
    ⟦ Δ ∣ t.rename Ren.castSucc ⟧ᵈ (ρ.inst x) = ⟦ Δ ∣ t ⟧ᵈ ρ := by
  simp [Tm.eval_rename]

public theorem Sig.eval_index (Δ : Sig s) (c : Fin s) (ρ : ValEnv n) :
    ⟦ Δ ∣ (Δ c).index.ofClosed ⟧ᵈ ρ = Sig.indexVal Δ c := by
  simp [Tm.eval_rename, Sig.indexVal]
  exact congrArg _ (Env.ext fun i => i.elim0)

public structure Sig.Frame (Δ : Sig s) (c : Fin s) (I : PER D∞) (R V : World) : Prop where
  wf : ⊢ Δ
  sound : Δ.Sound c (le_of_lt c.isLt)
  adm : Δ.Admissible c R
  index : ⊨[R] Sig.indexVal Δ c ∼ Sig.indexVal Δ c ∈[Δ[c].level] I
  lift : ∀ {t₁ t₂ X}, (⊨[R] t₁ ∼ t₂ ∈[Δ[c].level] X) → ⊨[V] t₁ ∼ t₂ ∈[Δ[c].level] X
  good : V.Good

public theorem Sig.Frame.of_stage {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    (hle : Δ.stage c W ≤ V) (hag : ∀ ℓ < Δ[c].level, World.Agree ℓ (Δ.stage c W) V)
    (hV : V.Good) :
    Sig.Frame Δ c (Sig.idx Δ c (Δ.stage c W)) (Sig.recompute Δ c (Δ.stage c W)) V :=
  have e := Sig.recompute_agree hW hc
  ⟨hΔ, ih, Sig.recompute_admissible Δ c (Δ.stage_levels hW.levels c)
    (hW.good.stage Δ c), Decode.agree e.symm (ih.index_stage hΔ hW hc),
    fun d => Decode.extend hle hag (Decode.agree e d), hV⟩

public theorem Sig.Frame.world {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k) :
    Sig.Frame Δ c (Sig.idx Δ c (Δ.stage c W)) (Sig.recompute Δ c (Δ.stage c W)) W :=
  Sig.Frame.of_stage hΔ ih hW hc (Δ.stage_le c W) (Δ.stage_agree hW.levels c) hW.good

public theorem Sig.Frame.set {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    {Z : Sig.idx Δ c (Δ.stage c W) →ₚ PER D∞} (gZ : GoodFam Z) :
    Sig.Frame Δ c (Sig.idx Δ c (Δ.stage c W)) (Sig.recompute Δ c (Δ.stage c W))
      ((Δ.stage c W).set c Δ[c].level _ Z) :=
  Sig.Frame.of_stage hΔ ih hW hc (World.le_set (Δ.stage_self c W) _ _)
    (fun _ hℓ => (World.upTo_set (Δ.stage_self c W) hℓ _ _).symm) ((hW.good.stage Δ c).set gZ _ _)

public theorem Sig.Frame.leafR (F : Sig.Frame Δ c I R V)
    (hA : Δ.prefix (Nat.le_of_lt c.isLt) ∣ Γ ⊢ A ∶ 𝓤 (Δ c).level) (hρ : Δ ⊨[R] ρ₁ ≡ ρ₂ ∶ Γ) :
    ⊨[R] ⟦ Δ ∣ A ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ ρ₂ ∈[(Δ c).level]
      Decode.per R (⟦ Δ ∣ A ⟧ᵈ ρ₁) (⟦ Δ ∣ A ⟧ᵈ ρ₂) := by
  obtain ⟨⟨X, d⟩, -, -⟩ := (F.sound _ _ _ _ _ hA R F.adm).types hρ
  exact Decode.per_eq d ▸ d

public theorem Sig.Frame.leaf (F : Sig.Frame Δ c I R V)
    (hA : Δ.prefix (Nat.le_of_lt c.isLt) ∣ Γ ⊢ A ∶ 𝓤 (Δ c).level) (hρ : Δ ⊨[R] ρ₁ ≡ ρ₂ ∶ Γ) :
    ⊨[V] ⟦ Δ ∣ A ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ ρ₂ ∈[(Δ c).level]
      Decode.per R (⟦ Δ ∣ A ⟧ᵈ ρ₁) (⟦ Δ ∣ A ⟧ᵈ ρ₂) :=
  F.lift (F.leafR hA hρ)

public theorem Sig.Frame.cons (F : Sig.Frame Δ c I R V)
    (hA : Δ.prefix (Nat.le_of_lt c.isLt) ∣ Γ ⊢ A ∶ 𝓤 (Δ c).level) (hρ : Δ ⊨[R] ρ₁ ≡ ρ₂ ∶ Γ)
    (hd : d ~ d' ∈ₚ Decode.per R (⟦ Δ ∣ A ⟧ᵈ ρ₁) (⟦ Δ ∣ A ⟧ᵈ ρ₂)) :
    Δ ⊨[R] ρ₁ ∷ d ≡ ρ₂ ∷ d' ∶ Γ ∷ A :=
  hρ.cons (F.leafR hA hρ) hd

public theorem Sig.Frame.pi_inv (F : Sig.Frame Δ c I R V)
    (hA : Δ.prefix (Nat.le_of_lt c.isLt) ∣ Γ ⊢ A ∶ 𝓤 (Δ c).level) (hρ : Δ ⊨[R] ρ₁ ≡ ρ₂ ∶ Γ)
    (h : ⊨[V] ⟦ Δ ∣ Π̶ (A.rename Ren.castSucc) B ⟧ᵈ (ρ₁.inst x₁) ∼
      ⟦ Δ ∣ Π̶ (A.rename Ren.castSucc) B ⟧ᵈ (ρ₂.inst x₂) ∈[k] S) :
    ∃ G : Decode.per R (⟦ Δ ∣ A ⟧ᵈ ρ₁) (⟦ Δ ∣ A ⟧ᵈ ρ₂) →ₚ PER D∞,
      (∀ d d', d ~ d' ∈ₚ Decode.per R (⟦ Δ ∣ A ⟧ᵈ ρ₁) (⟦ Δ ∣ A ⟧ᵈ ρ₂) →
        ⊨[V] ⟦ Δ ∣ B ⟧ᵈ ((ρ₁ ∷ d).inst x₁) ∼ ⟦ Δ ∣ B ⟧ᵈ ((ρ₂ ∷ d').inst x₂) ∈[k] G d) ∧
      S = PiRel Dinf.appNe _ G := by
  obtain ⟨_, G, dom, cod, rfl⟩ := Decode.strict_pi_inv h
  simp at dom
  obtain rfl := Decode.left_eq dom (F.leaf hA hρ)
  exact ⟨G, by simpa using cod, rfl⟩

public theorem Sig.Frame.sigma_inv (F : Sig.Frame Δ c I R V)
    (hA : Δ.prefix (Nat.le_of_lt c.isLt) ∣ Γ ⊢ A ∶ 𝓤 (Δ c).level) (hρ : Δ ⊨[R] ρ₁ ≡ ρ₂ ∶ Γ)
    (h : ⊨[V] ⟦ Δ ∣ Σ̶ (A.rename Ren.castSucc) B ⟧ᵈ (ρ₁.inst x₁) ∼
      ⟦ Δ ∣ Σ̶ (A.rename Ren.castSucc) B ⟧ᵈ (ρ₂.inst x₂) ∈[k] S) :
    ∃ G : Decode.per R (⟦ Δ ∣ A ⟧ᵈ ρ₁) (⟦ Δ ∣ A ⟧ᵈ ρ₂) →ₚ PER D∞,
      (∀ d d', d ~ d' ∈ₚ Decode.per R (⟦ Δ ∣ A ⟧ᵈ ρ₁) (⟦ Δ ∣ A ⟧ᵈ ρ₂) →
        ⊨[V] ⟦ Δ ∣ B ⟧ᵈ ((ρ₁ ∷ d).inst x₁) ∼ ⟦ Δ ∣ B ⟧ᵈ ((ρ₂ ∷ d').inst x₂) ∈[k] G d) ∧
      S = SigmaRel Dinf.fstNe Dinf.sndNe _ G := by
  obtain ⟨_, G, dom, cod, rfl⟩ := Decode.strict_sigma_inv h
  simp at dom
  obtain rfl := Decode.left_eq dom (F.leaf hA hρ)
  exact ⟨G, by simpa using cod, rfl⟩

public theorem Sig.Frame.index_rel (F : Sig.Frame Δ c I R V)
    (ha : Δ.prefix (Nat.le_of_lt c.isLt) ∣ Γ ⊢ a ∶ (Δ c).index.ofClosed)
    (hρ : Δ ⊨[R] ρ₁ ≡ ρ₂ ∶ Γ) : ⟦ Δ ∣ a ⟧ᵈ ρ₁ ~ ⟦ Δ ∣ a ⟧ᵈ ρ₂ ∈ₚ I := by
  obtain ⟨_, Z, d, r⟩ := F.sound _ _ _ _ _ ha R F.adm ρ₁ ρ₂ hρ
  rw [Sig.eval_index, Sig.eval_index] at d
  exact Decode.left_eq F.index d ▸ r

public theorem Sig.Frame.ctx (F : Sig.Frame Δ c I R V) (r : i ~ i' ∈ₚ I) :
    Δ ⊨[R] ∅ ∷ i ≡ ∅ ∷ i' ∶ ∅ ∷ (Δ c).index :=
  (Models.nil _ _ _ _).cons F.index r

public theorem Sig.Frame.fam (F : Sig.Frame Δ c I R V) (hV : V a = some ⟨Δ[c].level, I, Z⟩)
    (r : d ~ d' ∈ₚ I) :
    ⊨[V] Dinf.appNe (Dinf.strictFam a) d ∼ Dinf.appNe (Dinf.strictFam a) d' ∈[Δ[c].level] Z d := by
  simpa [Dinf.strictFam] using Decode.seq_both (F.index.ne_bot F.adm.good r) (Decode.mu hV le_rfl r)

public structure Sig.Fam (Δ : Sig s) (c : Fin s) (I : PER D∞) (R V : World) (x₁ x₂ : D∞)
    (X : I →ₚ PER D∞) : Prop extends Sig.Frame Δ c I R V where
  fam : ∀ d d', d ~ d' ∈ₚ I → ∃ K, ⊨[V] Dinf.appNe x₁ d ∼ Dinf.appNe x₂ d' ∈[K] X d

public theorem Sig.Frame.set_fam (F : Sig.Frame Δ c I R (World.set S c Δ[c].level I Z))
    (r : d ~ d' ∈ₚ I) :
    ⊨[World.set S c Δ[c].level I Z] Dinf.appNe (Dinf.strictFam c) d ∼
      Dinf.appNe (Dinf.strictFam c) d' ∈[Δ[c].level] Z d :=
  F.fam (by simp [World.set_apply]) r

public theorem Sig.Frame.setFam (F : Sig.Frame Δ c I R (World.set S c Δ[c].level I Z)) :
    Sig.Fam Δ c I R (World.set S c Δ[c].level I Z) (Dinf.strictFam c) (Dinf.strictFam c) Z :=
  ⟨F, fun _ _ r => ⟨_, F.set_fam r⟩⟩

public theorem Positive.decode {X : I →ₚ PER D∞} (F : Sig.Frame Δ c I R V)
    (hB : Δ.prefix (Nat.le_of_lt c.isLt) ∣ Γ ⊢[p, (Δ c).index, (Δ c).level] B)
    (hρ : Δ ⊨[R] ρ₁ ≡ ρ₂ ∶ Γ) (hK : (Δ c).level ≤ K)
    (hx : ∀ d d', d ~ d' ∈ₚ I → ⊨[V] Dinf.appNe x₁ d ∼ Dinf.appNe x₂ d' ∈[K] X d) :
    ∃ T, ⊨[V] ⟦ Δ ∣ B ⟧ᵈ (ρ₁.inst x₁) ∼ ⟦ Δ ∣ B ⟧ᵈ (ρ₂.inst x₂) ∈[K] T := by
  induction hB with
  | leaf hA => exact ⟨_, by simpa using (F.leaf hA hρ).cumul hK⟩
  | family ha =>
    have r := F.index_rel ha hρ
    exact ⟨_, by simpa [Tm.eval_rename] using
      Decode.seq_both (F.index.ne_bot F.adm.good r) (hx _ _ r)⟩
  | pi hA _ ih =>
    refine Decode.pi_exists F.good (by simpa using (F.leaf hA hρ).cumul hK) fun _ _ r => ?_
    simpa using ih (F.cons hA hρ r)
  | sigma hA _ ih =>
    refine Decode.sigma_exists F.good (by simpa using (F.leaf hA hρ).cumul hK) fun _ _ r => ?_
    simpa using ih (F.cons hA hρ r)
  | arr _ _ ih₁ ih₂ =>
    obtain ⟨_, d⟩ := ih₁ hρ
    exact Decode.pi_exists F.good d fun _ _ _ => by simpa using ih₂ hρ
  | prod _ _ ih₁ ih₂ =>
    obtain ⟨_, d⟩ := ih₁ hρ
    exact Decode.sigma_exists F.good d fun _ _ _ => by simpa using ih₂ hρ

@[simp]
public theorem Tm.occurs_weaken_last (t : Tm s (n + 1)) :
    (⇡ t).occurs (Fin.last (n + 1)) = t.occurs (Fin.last n) :=
  t.occurs_rename Ren.succ (fun _ _ h => Fin.succ_inj.mp h) (Fin.last n)

@[simp]
public theorem Polarity.mem_src_piRel (p : Polarity) {F₁ : A₁ →ₚ PER D∞} :
    x ~ y ∈ₚ p.src (PiRel ap A₀ F₀) (PiRel ap A₁ F₁) ↔
      ∀ z z', z ~ z' ∈ₚ p.src A₀ A₁ → ap x z ~ ap y z' ∈ₚ p.src (F₀ z) (F₁ z) := by
  cases p <;> rfl

@[simp]
public theorem Polarity.mem_src_sigmaRel (p : Polarity) {F₁ : A₁ →ₚ PER D∞} :
    x ~ y ∈ₚ p.src (SigmaRel π₁ π₂ A₀ F₀) (SigmaRel π₁ π₂ A₁ F₁) ↔
      π₁ x ~ π₁ y ∈ₚ p.src A₀ A₁ ∧ π₂ x ~ π₂ y ∈ₚ p.src (F₀ (π₁ x)) (F₁ (π₁ x)) := by
  cases p <;> rfl

public theorem Polarity.rel_src (p : Polarity) (h : a ~ a' ∈ₚ p.src A B)
    (h' : b ~ b' ∈ₚ p.src B A) : p.src a b ~ p.src a' b' ∈ₚ A := by
  cases p <;> assumption

public theorem Positive.mono (F₁ : Sig.Fam Δ c I R V₁ x₁ x₂ X)
    (F₂ : Sig.Fam Δ c I R V₂ y₁ y₂ Y)
    (hB : Δ.prefix (Nat.le_of_lt c.isLt) ∣ Γ ⊢[p, (Δ c).index, (Δ c).level] B)
    (hρ : Δ ⊨[R] ρ₁ ≡ ρ₂ ∶ Γ)
    (hXY : B.occurs (Fin.last _) = true → ∀ d u u', u ~ u' ∈ₚ X d → u ~ u' ∈ₚ Y d)
    (hS : ⊨[V₁] ⟦ Δ ∣ B ⟧ᵈ (ρ₁.inst x₁) ∼ ⟦ Δ ∣ B ⟧ᵈ (ρ₂.inst x₂) ∈[k₁] S)
    (hC : ⊨[V₂] ⟦ Δ ∣ B ⟧ᵈ (ρ₁.inst y₁) ∼ ⟦ Δ ∣ B ⟧ᵈ (ρ₂.inst y₂) ∈[k₂] C) :
    ∀ u u', u ~ u' ∈ₚ p.src S C → u ~ u' ∈ₚ p.src C S := by
  induction hB generalizing S C with
  | leaf hA =>
    simp at hS hC
    obtain rfl := Decode.left_eq hS (F₁.leaf hA hρ)
    obtain rfl := Decode.left_eq hC (F₂.leaf hA hρ)
    simp
  | family ha =>
    simp [Tm.eval_rename] at hS hC hXY
    have r := F₁.index_rel ha hρ
    obtain ⟨_, h₁⟩ := F₁.fam _ _ r
    obtain ⟨_, h₂⟩ := F₂.fam _ _ r
    obtain rfl := Decode.left_eq (Decode.unseq hS) h₁
    obtain rfl := Decode.left_eq (Decode.unseq hC) h₂
    exact hXY _
  | pi hA _ ih =>
    obtain ⟨G₁, cod₁, rfl⟩ := F₁.pi_inv hA hρ hS
    obtain ⟨G₂, cod₂, rfl⟩ := F₂.pi_inv hA hρ hC
    have h := fun d d' (r : d ~ d' ∈ₚ _) => ih (F₁.cons hA hρ r) (fun h => hXY (by simp [h]))
      (cod₁ d d' r) (cod₂ d d' r)
    simp
    exact fun u u' hu d d' r => h d d' r _ _ (hu d d' r)
  | sigma hA _ ih =>
    obtain ⟨G₁, cod₁, rfl⟩ := F₁.sigma_inv hA hρ hS
    obtain ⟨G₂, cod₂, rfl⟩ := F₂.sigma_inv hA hρ hC
    have h := fun d d' (r : d ~ d' ∈ₚ _) => ih (F₁.cons hA hρ r) (fun h => hXY (by simp [h]))
      (cod₁ d d' r) (cod₂ d d' r)
    simp
    exact fun u u' a b => ⟨a, h _ _ a _ _ b⟩
  | arr _ _ ih₁ ih₂ =>
    obtain ⟨A₁, G₁, dom₁, cod₁, rfl⟩ := Decode.strict_pi_inv hS
    obtain ⟨A₂, G₂, dom₂, cod₂, rfl⟩ := Decode.strict_pi_inv hC
    have h₁ := ih₁ hρ (fun h => hXY (by simp [h])) dom₁ dom₂
    simp at h₁ ⊢
    exact fun u u' hu d d' r => ih₂ hρ (fun h => hXY (by simp [h, Tm.occurs_weaken_last]))
      (by simpa using cod₁ _ _ (by simpa using Polarity.rel_src _ (h₁ _ _ r) r))
      (by simpa using cod₂ _ _ (by simpa using Polarity.rel_src _ r (h₁ _ _ r))) _ _
      (hu _ _ (h₁ _ _ r))
  | prod _ _ ih₁ ih₂ =>
    obtain ⟨A₁, G₁, dom₁, cod₁, rfl⟩ := Decode.strict_sigma_inv hS
    obtain ⟨A₂, G₂, dom₂, cod₂, rfl⟩ := Decode.strict_sigma_inv hC
    have h₁ := ih₁ hρ (fun h => hXY (by simp [h])) dom₁ dom₂
    simp
    exact fun u u' a b => ⟨h₁ _ _ a, ih₂ hρ (fun h => hXY (by simp [h, Tm.occurs_weaken_last]))
      (by simpa using cod₁ _ _ (by simpa using Polarity.rel_src _ a (h₁ _ _ a)))
      (by simpa using cod₂ _ _ (by simpa using Polarity.rel_src _ (h₁ _ _ a) a)) _ _ b⟩

public theorem Sig.Frame.body {X : I →ₚ PER D∞} (F : Sig.Frame Δ c I R V) (hK : (Δ c).level ≤ K)
    (hx : ∀ d d', d ~ d' ∈ₚ I → ⊨[V] Dinf.appNe x₁ d ∼ Dinf.appNe x₂ d' ∈[K] X d)
    (j : Fin (Δ c).arity) (r : i ~ i' ∈ₚ I) :
    ∃ T, ⊨[V] Sig.bodyVal Δ c j x₁ i ∼ Sig.bodyVal Δ c j x₂ i' ∈[K] T := by
  simpa [Sig.bodyVal] using Positive.decode F (Sig.body_positive F.wf c j) (F.ctx r) hK hx

public theorem Sig.Fam.body_mono (F₁ : Sig.Fam Δ c I R V₁ x₁ x₂ X)
    (F₂ : Sig.Fam Δ c I R V₂ y₁ y₂ Y) (hXY : ∀ d u u', u ~ u' ∈ₚ X d → u ~ u' ∈ₚ Y d)
    (j : Fin (Δ c).arity) (r : i ~ i' ∈ₚ I)
    (hS : ⊨[V₁] Sig.bodyVal Δ c j x₁ i ∼ Sig.bodyVal Δ c j x₂ i' ∈[k₁] S)
    (hC : ⊨[V₂] Sig.bodyVal Δ c j y₁ i ∼ Sig.bodyVal Δ c j y₂ i' ∈[k₂] C) :
    ∀ u u', u ~ u' ∈ₚ S → u ~ u' ∈ₚ C :=
  Positive.mono F₁ F₂ (Sig.body_positive F₁.wf c j) (F₁.ctx r) (fun _ => hXY)
    (by simpa [Sig.bodyVal] using hS) (by simpa [Sig.bodyVal] using hC)

public theorem Sig.read_mono {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) {X Y : Sig.idx Δ c (Δ.stage c W) →ₚ PER D∞}
    (gX : GoodFam X) (gY : GoodFam Y) (hXY : ∀ d x y, x ~ y ∈ₚ X d → x ~ y ∈ₚ Y d) (i x y : D∞)
    (h : Sig.read Δ c (Δ.stage c W) X i x y) : Sig.read Δ c (Δ.stage c W) Y i x y := by
  obtain ⟨i', j, u, u', r, rfl, rfl, m⟩ := h
  have FX := Sig.Frame.set hΔ ih hW hc gX
  have FY := Sig.Frame.set hΔ ih hW hc gY
  obtain ⟨_, dX⟩ := FX.body le_rfl (fun _ _ => FX.set_fam) j r
  obtain ⟨_, dY⟩ := FY.body le_rfl (fun _ _ => FY.set_fam) j r
  refine ⟨i', j, u, u', r, rfl, rfl, ?_⟩
  simpa [Decode.per_eq dY] using
    FX.setFam.body_mono FY.setFam hXY j r dX dY _ _ (by simpa [Decode.per_eq dX] using m)

public theorem Sig.fix_closed {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k) :
    Sig.Closed Δ c (Δ.stage c W) (Sig.fix Δ c (Δ.stage c W)) := by
  intro i x y h X hX
  exact hX.2 i x y (Sig.read_mono hΔ ih hW hc (Sig.fix_good Δ c _) hX.1
    (fun d _ _ r => Sig.fix_le Δ c _ hX.1 hX.2 d r) i x y h)

theorem Sig.fix_extend (hW : Δ.Admissible k W) (hc : c.val < k)
    (d : ⊨[(Δ.stage c W).set c Δ[c].level _ (Sig.fix Δ c (Δ.stage c W))] u ∼ v ∈[Δ[c].level] R) :
    ⊨[W] u ∼ v ∈[Δ[c].level] R := by
  obtain ⟨hle, hag⟩ := Sig.fix_world hW hc
  exact Decode.extend hle hag d

public theorem Sig.fix_intro {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    (j : Fin (Δ c).arity) (r : i ~ i' ∈ₚ Sig.idx Δ c (Δ.stage c W))
    (h : ⊨[W] Sig.bodyVal Δ c j (Dinf.strictFam c) i ∼ Sig.bodyVal Δ c j (Dinf.strictFam c) i'
      ∈[K] R)
    (x : u ~ u' ∈ₚ R) :
    Dinf.inj c j u ~ Dinf.inj c j u' ∈ₚ (Sig.fix Δ c (Δ.stage c W)) i := by
  have F := Sig.Frame.set hΔ ih hW hc (Sig.fix_good Δ c _)
  obtain ⟨_, d⟩ := F.body le_rfl (fun _ _ => F.set_fam) j r
  obtain rfl := Decode.left_eq h (Sig.fix_extend hW hc d)
  exact Sig.fix_closed hΔ ih hW hc i _ _
    ⟨i', j, u, u', r, rfl, rfl, by simpa [Decode.per_eq d] using x⟩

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
    Sig.recVal Δ hk c e ρ d (Dinf.inj c' j v) = ⟦ Δ ∣ e j ⟧ᵈ (ρ ∷ d ∷
      Tm.actDen Δ ((Δ (Fin.castLE hk c)).body j) 1 (∅ ∷ Dinf.strictFam c ∷ d)
        (Dinf.sectionFn (Sig.recFn Δ hk c e ρ)) v) := by
  simp [Sig.recVal, Dinf.elimFix_eq, Dinf.dispatchNe_inj, Sig.actions_sem]
  rfl

public theorem Sig.recVal_ne (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (ρ : ValEnv n) (d : D∞) :
    Sig.recVal Δ hk c e ρ d Dinf.ne = Dinf.ne := by
  simp [Sig.recVal, Dinf.elimFix_eq, Dinf.dispatchNe_ne]

public theorem Sig.eval_elim (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (ix t : Tm k n) (ρ : ValEnv n) :
    ⟦ Δ ∣ Tm.elim c (Δ.prefix hk)[c].arity e ix t ⟧ᵈ ρ
      = Sig.methodsVal Δ hk c e ρ ⨾ ⟦ Δ ∣ ix ⟧ᵈ ρ ⨾
        Sig.recVal Δ hk c e ρ (⟦ Δ ∣ ix ⟧ᵈ ρ) (⟦ Δ ∣ t ⟧ᵈ ρ) :=
  rfl

theorem Sig.eval_body_act (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (j : Fin (Δ.prefix hk)[c].arity)
    (ix : Tm k n) (f : Tm k (n + 2)) (u : Tm k n) (ρ : ValEnv n) :
    ⟦ Δ ∣ ((Δ.prefix hk)[c].body j : Tm k 2).act (Fin.last 1) (Subst.pair (ƛ (μ c # 0)) ix) f u ⟧ᵈ ρ
      = Tm.actDen Δ ((Δ (Fin.castLE hk c)).body j) 1 (∅ ∷ Dinf.strictFam c ∷ ⟦ Δ ∣ ix ⟧ᵈ ρ)
          (ƛₛ a y ↦ ⟦ Δ ∣ f ⟧ᵈ (ρ ∷ a ∷ y)) (⟦ Δ ∣ u ⟧ᵈ ρ) := by
  have e : (Subst.pair (ƛ (μ c # 0)) ix).eval Δ ρ = ∅ ∷ Dinf.strictFam c ∷ ⟦ Δ ∣ ix ⟧ᵈ ρ :=
    Env.ext fun x => by
      match x with
      | 0 => rfl
      | 1 => simp [Subst.pair, Dinf.strictFam]
  rw [Sig.decl_body_zero, Tm.eval_act, e,
    Tm.actDen_embed (Δ := (Δ : ActionEnv c)) (Nat.le_of_lt c.isLt) (fun _ => rfl)]
  rfl

public theorem Sig.eval_map (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity) (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2))
    (ix u : Tm k n) (ρ : ValEnv n) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].map j e ix u ⟧ᵈ ρ = Tm.actDen Δ ((Δ (Fin.castLE hk c)).body j) 1
      (∅ ∷ Dinf.strictFam c ∷ ⟦ Δ ∣ ix ⟧ᵈ ρ) (Dinf.sectionFn (Sig.recFn Δ hk c e ρ))
      (⟦ Δ ∣ u ⟧ᵈ ρ) := by
  rw [Decl.map, Sig.decl_code, Sig.eval_body_act]
  congr 1
  ext a y
  simp [Dinf.sectionFn, Sig.recFn, Dinf.callNe, Decl.eval_recursor, Sig.methodsVal, Sig.recVal]

public theorem Sig.eval_comap (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity) (ix u : Tm k n) (ρ : ValEnv n) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].comap j ix u ⟧ᵈ ρ = Tm.actDen Δ ((Δ (Fin.castLE hk c)).body j) 1
      (∅ ∷ Dinf.strictFam c ∷ ⟦ Δ ∣ ix ⟧ᵈ ρ) Dinf.fstFn (⟦ Δ ∣ u ⟧ᵈ ρ) := by
  rw [Decl.comap, Sig.decl_code, Sig.eval_body_act]
  congr 1
  ext a y
  simp [Dinf.fstFn]

public theorem Sig.eval_methodTy (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity) (P : Tm k (n + 2)) (ρ : ValEnv n) (d v : D∞) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].methodTy j P ⟧ᵈ (ρ ∷ d ∷ v) = ⟦ Δ ∣ P ⟧ᵈ (ρ ∷ d ∷
      (Tm.actDen Δ ((Δ (Fin.castLE hk c)).body j) 1 (∅ ∷ Dinf.strictFam c ∷ d) Dinf.fstFn v ⨾
        Dinf.inj c j (Tm.actDen Δ ((Δ (Fin.castLE hk c)).body j) 1 (∅ ∷ Dinf.strictFam c ∷ d)
          Dinf.fstFn v))) := by
  simp [Sig.eval_methodTy_ctor, Sig.eval_comap]

end Normalization
