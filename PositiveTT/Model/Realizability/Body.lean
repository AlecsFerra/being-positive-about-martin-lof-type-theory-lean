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
    (j : Fin (Δ.prefix hk)[c].arity) (d v : D∞) :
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

public theorem Sig.eval_map (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (j : Fin (Δ.prefix hk)[c].arity)
    (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (ix u : Tm k n) (ρ : ValEnv n) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].map j e ix u ⟧ᵈ ρ
      = ⟦ Δ ∣ (Δ (Fin.castLE hk c)).body j ∣ Fin.last 1 ⟧ᵃ (∅ ∷ Dinf.fam c ∷ ⟦ Δ ∣ ix ⟧ᵈ ρ)
          (Dinf.graph (Δ.recVal hk c e ρ)) (⟦ Δ ∣ u ⟧ᵈ ρ) := by
  simp [Decl.map, Tm.eval_act, Sig.decl_body_zero, Dinf.graph,
    Tm.actDen_embed (Nat.le_of_lt c.isLt) (fun _ => rfl)]
  rfl

public theorem Sig.eval_comap (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (j : Fin (Δ.prefix hk)[c].arity)
    (ix u : Tm k n) (ρ : ValEnv n) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].comap j ix u ⟧ᵈ ρ
      = ⟦ Δ ∣ (Δ (Fin.castLE hk c)).body j ∣ Fin.last 1 ⟧ᵃ (∅ ∷ Dinf.fam c ∷ ⟦ Δ ∣ ix ⟧ᵈ ρ)
          (ƛₛ _ y ↦ Dinf.fst y) (⟦ Δ ∣ u ⟧ᵈ ρ) := by
  simp [Decl.comap, Tm.eval_act, Sig.decl_body_zero,
    Tm.actDen_embed (Nat.le_of_lt c.isLt) (fun _ => rfl)]
  rfl

public theorem Sig.eval_methodTy (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity)
    (P : Tm k (n + 2)) (ρ : ValEnv n) (d v : D∞) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].methodTy j P ⟧ᵈ (ρ ∷ d ∷ v)
      = ⟦ Δ ∣ P ⟧ᵈ (ρ ∷ d ∷ Dinf.inj c j
          (⟦ Δ ∣ (Δ (Fin.castLE hk c)).body j ∣ Fin.last 1 ⟧ᵃ (∅ ∷ Dinf.fam c ∷ d)
            (ƛₛ _ y ↦ Dinf.fst y) v)) := by
  simp [Decl.methodTy, Tm.eval_weakenUnder2, Sig.eval_comap Δ hk c j]

theorem Sig.Sound.index_stage {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k) :
    ⊨[Δ.stage c W] Δ.indexVal c ∼ Δ.indexVal c ∈[Δ[c].level] Δ.idx c (Δ.stage c W) := by
  obtain ⟨⟨R, d⟩, -, -⟩ := (ih 0 ∅ _ _ _ (WfSig.entry_wf hΔ c).index _
    (Δ.recompute_admissible c (Δ.stage_levels hW.levels c))).types (Models.nil _ _ ∅ ∅)
  have d' : ⊨[Δ.stage c W] Δ.indexVal c ∼ Δ.indexVal c ∈[Δ[c].level] R :=
    Decode.agree (Sig.recompute_agree hW hc) d
  simpa [Sig.idx, Decode.per_eq d'] using d'

public theorem Sig.Sound.index {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) :
    ⊨[W] Δ.indexVal c ∼ Δ.indexVal c ∈[Δ[c].level] Δ.idx c (Δ.stage c W) :=
  Decode.extend (Δ.stage_le c W) (Δ.stage_agree hW.levels c) (ih.index_stage hΔ hW hc)

public theorem Sig.Sound.index_eq {Δ : Sig s} {c : Fin k} (hΔ : ⊢ Δ) (hk : k ≤ s)
    (ih : Δ.Sound c (le_of_lt (Fin.castLE hk c).isLt)) (hW : Δ.Admissible k W)
    (d : ⊨[W] ⟦ Δ ∣ (Δ.prefix hk)[c].indexTy ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ (Δ.prefix hk)[c].indexTy ⟧ᵈ ρ₂ ∈[ℓ] R) :
    R = Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) :=
  Decode.left_eq (by simpa [Sig.eval_indexTy] using d) (Sig.Sound.index hΔ ih hW c.isLt)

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

@[simp]
public theorem Polarity.src_apply_src (p : Polarity) (f g : α → β) (a b : α) :
    p.src (f (p.src a b)) (g (p.src b a)) = p.src (f a) (g a) := by
  cases p <;> rfl

public theorem Polarity.rel_src (p : Polarity) (h : a ~ a' ∈ₚ p.src A B)
    (h' : b ~ b' ∈ₚ p.src B A) : p.src a b ~ p.src a' b' ∈ₚ A := by
  cases p <;> assumption

@[simp]
public theorem Env.rename_castSucc_cons (ρ : ValEnv (n + 1)) (z : D∞) :
    (ρ ∷ z).rename Ren.castSucc = ρ.rename Ren.castSucc ∷ z := by
  simp [← Ren.lift_castSucc]

public structure Sig.BodyEnv (Δ : Sig s) (hk : k ≤ s) (R V : World) (I₀ : Tm k 0) (I : PER D∞)
    (l : Nat) (Γ : Ctx k n) (ρ ρ' : ValEnv (n + 1)) : Prop where
  sound : Δ.Sound k hk
  adm : Δ.Admissible k R
  index : ∃ m, ⊨[R] ⟦ Δ ∣ I₀ ⟧ᵈ ∅ ∼ ⟦ Δ ∣ I₀ ⟧ᵈ ∅ ∈[m] I
  models : Δ ⊨[R] ρ.rename Ren.castSucc ≡ ρ'.rename Ren.castSucc ∶ Γ
  lift : ∀ {t₁ t₂ X}, (⊨[R] t₁ ∼ t₂ ∈[l] X) → ⊨[V] t₁ ∼ t₂ ∈[l] X

public theorem Sig.BodyEnv.leaf {Δ : Sig s} (h : Δ.BodyEnv hk R V I₀ I l Γ ρ ρ')
    (hA : Δ.prefix hk ∣ Γ ⊢ A ∶ 𝓤 l) :
    ⊨[R] ⟦ Δ ∣ A.rename Ren.castSucc ⟧ᵈ ρ ∼ ⟦ Δ ∣ A.rename Ren.castSucc ⟧ᵈ ρ' ∈[l]
      Decode.per R (⟦ Δ ∣ A.rename Ren.castSucc ⟧ᵈ ρ) (⟦ Δ ∣ A.rename Ren.castSucc ⟧ᵈ ρ') := by
  obtain ⟨X, d⟩ := ((h.sound _ _ _ _ _ hA R h.adm).types h.models).2.1
  simpa [Tm.eval_rename, Decode.per_eq d] using d

public theorem Sig.BodyEnv.leaf_eq {Δ : Sig s} (h₀ : Δ.BodyEnv hk R V₀ I₀ I l Γ ρ ρ')
    (h₁ : Δ.BodyEnv hk R V₁ I₀ I l Γ σ σ') (hA : Δ.prefix hk ∣ Γ ⊢ A ∶ 𝓤 l)
    (ag : Env.Agree (Fin.last _) ρ σ) (ag' : Env.Agree (Fin.last _) ρ' σ')
    (d₀ : ⊨[V₀] ⟦ Δ ∣ A.rename Ren.castSucc ⟧ᵈ ρ ∼ ⟦ Δ ∣ A.rename Ren.castSucc ⟧ᵈ ρ' ∈[k₀] R₀)
    (d₁ : ⊨[V₁] ⟦ Δ ∣ A.rename Ren.castSucc ⟧ᵈ σ ∼ ⟦ Δ ∣ A.rename Ren.castSucc ⟧ᵈ σ' ∈[k₁] R₁) :
    R₀ = R₁ :=
  (Decode.left_eq d₀ (h₀.lift (h₀.leaf hA))).trans (Decode.left_eq d₁
    (by simpa [ag.eval_castSucc, ag'.eval_castSucc] using h₁.lift (h₀.leaf hA))).symm

public theorem Sig.BodyEnv.cons {Δ : Sig s} (h : Δ.BodyEnv hk R V I₀ I l Γ ρ ρ')
    (hA : Δ.prefix hk ∣ Γ ⊢ A ∶ 𝓤 l)
    (d : ⊨[V] ⟦ Δ ∣ A.rename Ren.castSucc ⟧ᵈ ρ ∼ ⟦ Δ ∣ A.rename Ren.castSucc ⟧ᵈ ρ' ∈[m] X)
    (r : z ~ z' ∈ₚ X) : Δ.BodyEnv hk R V I₀ I l (Γ ∷ A) (ρ ∷ z) (ρ' ∷ z') := by
  obtain rfl := Decode.left_eq d (h.lift (h.leaf hA))
  refine ⟨h.sound, h.adm, h.index, ?_, h.lift⟩
  simpa using h.models.cons (by simpa [Tm.eval_rename] using h.leaf hA)
    (by simpa [Tm.eval_rename] using r)

public theorem Sig.BodyEnv.index_rel {Δ : Sig s} (h : Δ.BodyEnv hk R V I₀ I l Γ ρ ρ')
    (ha : Δ.prefix hk ∣ Γ ⊢ a ∶ I₀.ofClosed) :
    ⟦ Δ ∣ a.rename Ren.castSucc ⟧ᵈ ρ ~ ⟦ Δ ∣ a.rename Ren.castSucc ⟧ᵈ ρ' ∈ₚ I := by
  obtain ⟨_, R, d, r⟩ := h.sound _ _ _ _ _ ha _ h.adm _ _ h.models
  obtain ⟨_, hI⟩ := h.index
  rw [Tm.eval_ofClosed, Tm.eval_ofClosed] at d
  obtain rfl := Decode.left_eq d hI
  simpa [Tm.eval_rename] using r

public theorem Sig.BodyEnv.stage {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    (hle : Δ.stage c W ≤ V) (hag : ∀ ℓ < Δ[c].level, World.Agree ℓ (Δ.stage c W) V)
    (r : i ~ i' ∈ₚ Δ.idx c (Δ.stage c W)) (F F' : D∞) :
    Δ.BodyEnv (le_of_lt c.isLt) (Δ.recompute c (Δ.stage c W)) V (Δ c).index
      (Δ.idx c (Δ.stage c W)) Δ[c].level (∅ ∷ (Δ c).index) (∅ ∷ F ∷ i) (∅ ∷ F' ∷ i') := by
  have e : ∀ F : D∞, (∅ ∷ F : ValEnv 1).rename Ren.castSucc = ∅ := fun _ => Env.ext (·.elim0)
  have hI := Decode.agree (Sig.recompute_agree hW hc).symm (ih.index_stage hΔ hW hc)
  exact ⟨ih, Δ.recompute_admissible c (Δ.stage_levels hW.levels c), ⟨_, hI⟩,
    by simpa [e] using (Models.nil _ _ ∅ ∅).cons hI r,
    fun d => Decode.extend hle hag (Decode.agree (Sig.recompute_agree hW hc) d)⟩

public theorem Sig.BodyEnv.set {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    (X : Δ.idx c (Δ.stage c W) →ₚ PER D∞) (r : i ~ i' ∈ₚ Δ.idx c (Δ.stage c W)) :
    Δ.BodyEnv (le_of_lt c.isLt) (Δ.recompute c (Δ.stage c W))
      ((Δ.stage c W).set c Δ[c].level _ X) (Δ c).index (Δ.idx c (Δ.stage c W)) Δ[c].level
      (∅ ∷ (Δ c).index) (∅ ∷ Dinf.fam c ∷ i) (∅ ∷ Dinf.fam c ∷ i') :=
  Sig.BodyEnv.stage hΔ ih hW hc (World.le_set (Δ.stage_self c W) _ X)
    (fun _ hℓ => (World.upTo_set (Δ.stage_self c W) hℓ _ X).symm) r _ _

public theorem Sig.fam_set (Δ : Sig s) (c : Fin s) (S : World) (X : Δ.idx c S →ₚ PER D∞)
    (r : d ~ d' ∈ₚ Δ.idx c S) :
    ⊨[S.set c Δ[c].level _ X] Dinf.app ((∅ ∷ Dinf.fam c ∷ i : ValEnv 2).get (Fin.last _)) d ∼
      Dinf.app ((∅ ∷ Dinf.fam c ∷ i' : ValEnv 2).get (Fin.last _)) d' ∈[Δ[c].level] X d := by
  simpa using Decode.mu (by simp [World.set_apply]) le_rfl r

public theorem Positive.decode {Δ : Sig s} {X : I →ₚ PER D∞} (hB : Δ.prefix hk ∣ Γ ⊢[p, I₀, l] B)
    (hE : Δ.BodyEnv hk R V I₀ I l Γ ρ ρ')
    (hF : ∀ d d', d ~ d' ∈ₚ I →
      ⊨[V] Dinf.app (ρ.get (Fin.last _)) d ∼ Dinf.app (ρ'.get (Fin.last _)) d' ∈[m] X d)
    (hl : l ≤ m) : ∃ T, ⊨[V] ⟦ Δ ∣ B ⟧ᵈ ρ ∼ ⟦ Δ ∣ B ⟧ᵈ ρ' ∈[m] T := by
  induction hB with
  | leaf hA => exact ⟨_, (hE.lift (hE.leaf hA)).cumul hl⟩
  | family ha => exact ⟨_, by simpa using hF _ _ (hE.index_rel ha)⟩
  | pi hA _ ih =>
    obtain ⟨_, e, -⟩ := Decode.pi_eval ((hE.lift (hE.leaf hA)).cumul hl)
      fun _ _ r => ih (hE.cons hA (hE.lift (hE.leaf hA)) r) (by simpa using hF)
    exact ⟨_, e⟩
  | sigma hA _ ih =>
    obtain ⟨_, e, -⟩ := Decode.sigma_eval ((hE.lift (hE.leaf hA)).cumul hl)
      fun _ _ r => ih (hE.cons hA (hE.lift (hE.leaf hA)) r) (by simpa using hF)
    exact ⟨_, e⟩
  | @arr _ _ _ _ B₂ _ _ ih₁ ih₂ =>
    obtain ⟨_, d⟩ := ih₁ hE hF
    obtain ⟨R, e⟩ := ih₂ hE hF
    obtain ⟨_, f, -⟩ :=
      Decode.pi_eval (υ := ⇡ B₂) (υ' := ⇡ B₂) d fun _ _ _ => ⟨R, by simpa using e⟩
    exact ⟨_, f⟩
  | @prod _ _ _ _ B₂ _ _ ih₁ ih₂ =>
    obtain ⟨_, d⟩ := ih₁ hE hF
    obtain ⟨R, e⟩ := ih₂ hE hF
    obtain ⟨_, f, -⟩ :=
      Decode.sigma_eval (υ := ⇡ B₂) (υ' := ⇡ B₂) d fun _ _ _ => ⟨R, by simpa using e⟩
    exact ⟨_, f⟩

public theorem Positive.decode_mono {Δ : Sig s} {X Y : I →ₚ PER D∞}
    (hB : Δ.prefix hk ∣ Γ ⊢[p, I₀, l] B) (hE₁ : Δ.BodyEnv hk R V₁ I₀ I l Γ ρ₁ ρ₂)
    (hE₂ : Δ.BodyEnv hk R V₂ I₀ I l Γ σ₁ σ₂) (ag₁ : Env.Agree (Fin.last _) ρ₁ σ₁)
    (ag₂ : Env.Agree (Fin.last _) ρ₂ σ₂)
    (hX : ∀ d d', d ~ d' ∈ₚ I →
      ⊨[V₁] Dinf.app (ρ₁.get (Fin.last _)) d ∼ Dinf.app (ρ₂.get (Fin.last _)) d' ∈[m₁] X d)
    (hY : ∀ d d', d ~ d' ∈ₚ I →
      ⊨[V₂] Dinf.app (σ₁.get (Fin.last _)) d ∼ Dinf.app (σ₂.get (Fin.last _)) d' ∈[m₂] Y d)
    (hXY : X ≤ Y) (h₁ : ⊨[V₁] ⟦ Δ ∣ B ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ B ⟧ᵈ ρ₂ ∈[k₁] R₁)
    (h₂ : ⊨[V₂] ⟦ Δ ∣ B ⟧ᵈ σ₁ ∼ ⟦ Δ ∣ B ⟧ᵈ σ₂ ∈[k₂] R₂) : p.src R₁ R₂ ≤ p.src R₂ R₁ := by
  induction hB generalizing R₁ R₂ with
  | leaf hA =>
    obtain rfl := hE₁.leaf_eq hE₂ hA ag₁ ag₂ h₁ h₂
    simp
  | family ha =>
    have r := hE₂.index_rel ha
    simp at h₁ h₂
    obtain rfl := Decode.left_eq h₁
      (hX _ _ (by simpa [ag₁.eval_castSucc, ag₂.eval_castSucc] using r))
    obtain rfl := Decode.left_eq h₂ (hY _ _ r)
    simpa [Polarity.src, ag₁.eval_castSucc] using hXY _
  | pi hA _ ih =>
    obtain ⟨A₁, F₁, dom₁, cod₁, rfl⟩ :=
      Decode.pi_inv (by simpa using h₁ : ⊨[V₁] Dinf.pi _ _ ∼ Dinf.pi _ _ ∈[_] R₁)
    obtain ⟨A₂, F₂, dom₂, cod₂, rfl⟩ :=
      Decode.pi_inv (by simpa using h₂ : ⊨[V₂] Dinf.pi _ _ ∼ Dinf.pi _ _ ∈[_] R₂)
    obtain rfl := hE₁.leaf_eq hE₂ hA ag₁ ag₂ dom₁ dom₂
    intro f g r
    simp at r ⊢
    exact fun d d' rd => ih (hE₁.cons hA dom₁ rd) (hE₂.cons hA dom₂ rd) (ag₁.cons_last d)
      (ag₂.cons_last d') (by simpa using hX) (by simpa using hY) (by simpa using cod₁ d d' rd)
      (by simpa using cod₂ d d' rd) (r d d' rd)
  | sigma hA _ ih =>
    obtain ⟨A₁, F₁, dom₁, cod₁, rfl⟩ :=
      Decode.sigma_inv (by simpa using h₁ : ⊨[V₁] Dinf.sigma _ _ ∼ Dinf.sigma _ _ ∈[_] R₁)
    obtain ⟨A₂, F₂, dom₂, cod₂, rfl⟩ :=
      Decode.sigma_inv (by simpa using h₂ : ⊨[V₂] Dinf.sigma _ _ ∼ Dinf.sigma _ _ ∈[_] R₂)
    obtain rfl := hE₁.leaf_eq hE₂ hA ag₁ ag₂ dom₁ dom₂
    intro x y r
    simp at r ⊢
    exact ⟨r.1, ih (hE₁.cons hA dom₁ r.1) (hE₂.cons hA dom₂ r.1) (ag₁.cons_last _)
      (ag₂.cons_last _) (by simpa using hX) (by simpa using hY) (by simpa using cod₁ _ _ r.1)
      (by simpa using cod₂ _ _ r.1) r.2⟩
  | @arr _ _ _ q _ _ _ ih₁ ih₂ =>
    obtain ⟨A₁, F₁, dom₁, cod₁, rfl⟩ :=
      Decode.pi_inv (by simpa using h₁ : ⊨[V₁] Dinf.pi _ _ ∼ Dinf.pi _ _ ∈[_] R₁)
    obtain ⟨A₂, F₂, dom₂, cod₂, rfl⟩ :=
      Decode.pi_inv (by simpa using h₂ : ⊨[V₂] Dinf.pi _ _ ∼ Dinf.pi _ _ ∈[_] R₂)
    intro f g r
    simp at r ⊢
    intro d d' rd
    have w : d ~ d' ∈ₚ q.src A₁ A₂ := by
      simpa using ih₁ hE₁ hE₂ ag₁ ag₂ hX hY dom₁ dom₂ (by simpa using rd)
    simpa using ih₂ hE₁ hE₂ ag₁ ag₂ hX hY (by simpa using cod₁ _ _ (Polarity.rel_src _ w rd))
      (by simpa using cod₂ _ _ (Polarity.rel_src _ rd w)) (by simpa using r d d' w)
  | @prod _ _ q _ _ _ _ ih₁ ih₂ =>
    obtain ⟨A₁, F₁, dom₁, cod₁, rfl⟩ :=
      Decode.sigma_inv (by simpa using h₁ : ⊨[V₁] Dinf.sigma _ _ ∼ Dinf.sigma _ _ ∈[_] R₁)
    obtain ⟨A₂, F₂, dom₂, cod₂, rfl⟩ :=
      Decode.sigma_inv (by simpa using h₂ : ⊨[V₂] Dinf.sigma _ _ ∼ Dinf.sigma _ _ ∈[_] R₂)
    intro x y r
    simp at r ⊢
    have w : Dinf.fst x ~ Dinf.fst y ∈ₚ q.src A₂ A₁ := by
      simpa using ih₁ hE₁ hE₂ ag₁ ag₂ hX hY dom₁ dom₂ r.1
    refine ⟨w, ?_⟩
    simpa using ih₂ hE₁ hE₂ ag₁ ag₂ hX hY (by simpa using cod₁ _ _ (Polarity.rel_src _ r.1 w))
      (by simpa using cod₂ _ _ (Polarity.rel_src _ w r.1)) (by simpa using r.2)

public theorem Sig.Sound.body {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) (X : Δ.idx c (Δ.stage c W) →ₚ PER D∞)
    (j : Fin (Δ c).arity) (r : i ~ i' ∈ₚ Δ.idx c (Δ.stage c W)) :
    ∃ R, ⊨[(Δ.stage c W).set c Δ[c].level _ X]
      Δ.bodyVal c j (Dinf.fam c) i ∼ Δ.bodyVal c j (Dinf.fam c) i' ∈[Δ[c].level] R :=
  (Sig.body_positive hΔ c j).decode (Sig.BodyEnv.set hΔ ih hW hc X r)
    (fun _ _ => Δ.fam_set c _ X) le_rfl

public theorem Sig.Sound.decodes {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    (X : Δ.idx c (Δ.stage c W) →ₚ PER D∞) (j : Fin (Δ c).arity) :
    Decodes ((Δ.stage c W).set c Δ[c].level _ X) (Δ.idx c (Δ.stage c W))
      (Δ.bodyVal c j (Dinf.fam c)) (Δ.bodyVal c j (Dinf.fam c)) :=
  fun _ _ r => ⟨_, ih.body hΔ hW hc X j r⟩

theorem Sig.fix_extend (hW : Δ.Admissible k W) (hc : c.val < k)
    (d : ⊨[(Δ.stage c W).set c Δ[c].level _ (Δ.fix c (Δ.stage c W))] u ∼ v ∈[Δ[c].level] R) :
    ⊨[W] u ∼ v ∈[Δ[c].level] R := by
  obtain ⟨hle, hag⟩ := Sig.fix_world hW hc
  exact Decode.extend hle hag d

theorem Sig.body_mono {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) {X Y : Δ.idx c (Δ.stage c W) →ₚ PER D∞}
    (hXY : X ≤ Y) (j : Fin (Δ c).arity) (r : i ~ i' ∈ₚ Δ.idx c (Δ.stage c W))
    (m : u ~ u' ∈ₚ Decode.per ((Δ.stage c W).set c Δ[c].level _ X)
      (Δ.bodyVal c j (Dinf.fam c) i) (Δ.bodyVal c j (Dinf.fam c) i')) :
    u ~ u' ∈ₚ Decode.per ((Δ.stage c W).set c Δ[c].level _ Y)
      (Δ.bodyVal c j (Dinf.fam c) i) (Δ.bodyVal c j (Dinf.fam c) i') := by
  obtain ⟨_, d₁⟩ := ih.body hΔ hW hc X j r
  obtain ⟨_, d₂⟩ := ih.body hΔ hW hc Y j r
  simp [Decode.per_eq d₁, Decode.per_eq d₂] at m ⊢
  exact (Sig.body_positive hΔ c j).decode_mono (Sig.BodyEnv.set hΔ ih hW hc X r)
    (Sig.BodyEnv.set hΔ ih hW hc Y r) (Env.agree_family _ _ i) (Env.agree_family _ _ i')
    (fun _ _ => Δ.fam_set c _ X) (fun _ _ => Δ.fam_set c _ Y) hXY d₁ d₂ m

public theorem Sig.read_mono {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) {X Y : Δ.idx c (Δ.stage c W) →ₚ PER D∞}
    (hXY : X ≤ Y) (i x y : D∞)
    (h : Δ.read c (Δ.stage c W) X i x y) : Δ.read c (Δ.stage c W) Y i x y := by
  obtain ⟨i', j, u, u', r, rfl, rfl, m⟩ := h
  exact ⟨i', j, u, u', r, rfl, rfl, Sig.body_mono hΔ ih hW hc hXY j r m⟩

public theorem Sig.fix_closed {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) :
    Δ.Closed c (Δ.stage c W) (Δ.fix c (Δ.stage c W)) :=
  fun i x y h _ hX => hX i x y (Sig.read_mono hΔ ih hW hc (Δ.fix_le hX) i x y h)

public theorem Sig.fix_intro {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) (j : Fin (Δ c).arity)
    (r : i ~ i' ∈ₚ Δ.idx c (Δ.stage c W))
    (h : ⊨[W] Δ.bodyVal c j (Dinf.fam c) i ∼ Δ.bodyVal c j (Dinf.fam c) i' ∈[K] R)
    (x : u ~ u' ∈ₚ R) :
    Dinf.inj c j u ~ Dinf.inj c j u' ∈ₚ (Δ.fix c (Δ.stage c W)) i := by
  obtain ⟨_, d⟩ := ih.body hΔ hW hc (Δ.fix c (Δ.stage c W)) j r
  obtain rfl := Decode.left_eq h (Sig.fix_extend hW hc d)
  exact Sig.fix_closed hΔ ih hW hc i _ _ ⟨i', j, u, u', r, rfl, rfl, by simpa [Decode.per_eq d]⟩

public theorem Sig.read_shift {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    {X : Δ.idx c (Δ.stage c W) →ₚ PER D∞} (j : Fin (Δ c).arity)
    (r : i ~ i' ∈ₚ Δ.idx c (Δ.stage c W)) (r' : i ~ i'' ∈ₚ Δ.idx c (Δ.stage c W))
    (r₀ : i₀ ~ i'' ∈ₚ Δ.idx c (Δ.stage c W))
    (m : u ~ u' ∈ₚ Decode.per ((Δ.stage c W).set c Δ[c].level _ X)
      (Δ.bodyVal c j (Dinf.fam c) i) (Δ.bodyVal c j (Dinf.fam c) i')) :
    ∃ R, (⊨[(Δ.stage c W).set c Δ[c].level _ X]
      Δ.bodyVal c j (Dinf.fam c) i₀ ∼ Δ.bodyVal c j (Dinf.fam c) i'' ∈[Δ[c].level] R) ∧
      u ~ u' ∈ₚ R := by
  obtain ⟨R, d⟩ := ih.body hΔ hW hc X j r₀
  exact ⟨R, d, by simpa [(ih.decodes hΔ hW hc X j).shift r r' r₀, Decode.per_eq d] using m⟩

public theorem Sig.read_fix {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) {X : Δ.idx c (Δ.stage c W) →ₚ PER D∞}
    (hX : X ≤ Δ.fix c (Δ.stage c W)) (j : Fin (Δ c).arity)
    (r : i ~ i' ∈ₚ Δ.idx c (Δ.stage c W)) (r' : i ~ i'' ∈ₚ Δ.idx c (Δ.stage c W))
    (r₀ : i₀ ~ i'' ∈ₚ Δ.idx c (Δ.stage c W))
    (m : u ~ u' ∈ₚ Decode.per ((Δ.stage c W).set c Δ[c].level _ X)
      (Δ.bodyVal c j (Dinf.fam c) i) (Δ.bodyVal c j (Dinf.fam c) i')) :
    ∃ RB, (⊨[W] Δ.bodyVal c j (Dinf.fam c) i₀ ∼ Δ.bodyVal c j (Dinf.fam c) i'' ∈[Δ[c].level] RB) ∧
      u ~ u' ∈ₚ RB := by
  obtain ⟨RB, dB, mB⟩ :=
    Sig.read_shift hΔ ih hW hc j r r' r₀ (Sig.body_mono hΔ ih hW hc hX j r m)
  exact ⟨RB, Sig.fix_extend hW hc dB, mB⟩

end Realizability
