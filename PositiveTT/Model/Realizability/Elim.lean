module

public import PositiveTT.Model.Realizability.Body
import PositiveTT.Model.Realizability.Valid
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties
public import PositiveTT.Typing.Positivity

namespace Realizability

open Realizability

theorem Positive.decode_act {Δ : Sig s} {X Y : I →ₚ PER D∞}
    (hB : Δ.prefix hk ∣ Γ ⊢[p, I₀, l] B) (hE₀ : Δ.BodyEnv hk R V₀ I₀ I l Γ ρ ρ')
    (hE₁ : Δ.BodyEnv hk R V₁ I₀ I l Γ σ σ')
    (ag : Env.Agree (Fin.last _) ρ σ) (ag' : Env.Agree (Fin.last _) ρ' σ')
    (hε : Env.Agree (Fin.last _) ε σ) (hε' : Env.Agree (Fin.last _) ε' σ')
    (hX : ∀ d d', d ~ d' ∈ₚ I →
      ⊨[V₀] Dinf.app (ρ.get (Fin.last _)) d ∼ Dinf.app (ρ'.get (Fin.last _)) d' ∈[k₀] X d)
    (hY : ∀ d d', d ~ d' ∈ₚ I →
      ⊨[V₁] Dinf.app (σ.get (Fin.last _)) d ∼ Dinf.app (σ'.get (Fin.last _)) d' ∈[k₁] Y d)
    (hg : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ X d → g d x ~ g' d' y ∈ₚ Y d)
    (h₀ : ⊨[V₀] ⟦ Δ ∣ B ⟧ᵈ ρ ∼ ⟦ Δ ∣ B ⟧ᵈ ρ' ∈[k₀] R₀)
    (h₁ : ⊨[V₁] ⟦ Δ ∣ B ⟧ᵈ σ ∼ ⟦ Δ ∣ B ⟧ᵈ σ' ∈[k₁] R₁) :
    ∀ ⦃x y⦄, x ~ y ∈ₚ p.src R₀ R₁ →
      ⟦ Δ ∣ B ∣ Fin.last _ ⟧ᵃ ε g x ~ ⟦ Δ ∣ B ∣ Fin.last _ ⟧ᵃ ε' g' y ∈ₚ p.src R₁ R₀ := by
  induction hB generalizing R₀ R₁ with
  | leaf hA =>
    obtain rfl := hE₀.leaf_eq hE₁ hA ag ag' h₀ h₁
    simp
  | @family _ _ a ha =>
    have r := hE₁.index_rel ha
    simp at h₀ h₁
    obtain rfl := Decode.left_eq h₀
      (hX _ _ (by simpa [ag.eval_castSucc, ag'.eval_castSucc] using r))
    obtain rfl := Decode.left_eq h₁ (hY _ _ r)
    intro x y rx
    simpa [Tm.actDen, Polarity.src, hε.eval_castSucc, hε'.eval_castSucc] using
      hg _ _ _ _ r (by simpa [Polarity.src, ag.eval_castSucc] using rx)
  | pi hA _ ih =>
    obtain ⟨A₀, F₀, dom₀, cod₀, rfl⟩ :=
      Decode.pi_inv (by simpa using h₀ : ⊨[V₀] Dinf.pi _ _ ∼ Dinf.pi _ _ ∈[_] R₀)
    obtain ⟨A₁, F₁, dom₁, cod₁, rfl⟩ :=
      Decode.pi_inv (by simpa using h₁ : ⊨[V₁] Dinf.pi _ _ ∼ Dinf.pi _ _ ∈[_] R₁)
    obtain rfl := hE₀.leaf_eq hE₁ hA ag ag' dom₀ dom₁
    intro x y r
    simp at r ⊢
    intro z z' rz
    simpa using ih (hE₀.cons hA dom₀ rz) (hE₁.cons hA dom₁ rz) (ag.cons_last z)
      (ag'.cons_last z') (hε.cons_last z) (hε'.cons_last z') (by simpa using hX)
      (by simpa using hY) (by simpa using cod₀ z z' rz) (by simpa using cod₁ z z' rz) (r z z' rz)
  | sigma hA _ ih =>
    obtain ⟨A₀, F₀, dom₀, cod₀, rfl⟩ :=
      Decode.sigma_inv (by simpa using h₀ : ⊨[V₀] Dinf.sigma _ _ ∼ Dinf.sigma _ _ ∈[_] R₀)
    obtain ⟨A₁, F₁, dom₁, cod₁, rfl⟩ :=
      Decode.sigma_inv (by simpa using h₁ : ⊨[V₁] Dinf.sigma _ _ ∼ Dinf.sigma _ _ ∈[_] R₁)
    obtain rfl := hE₀.leaf_eq hE₁ hA ag ag' dom₀ dom₁
    intro x y r
    simp at r ⊢
    refine ⟨r.1, ?_⟩
    simpa using ih (hE₀.cons hA dom₀ r.1) (hE₁.cons hA dom₁ r.1) (ag.cons_last _)
      (ag'.cons_last _) (hε.cons_last _) (hε'.cons_last _) (by simpa using hX)
      (by simpa using hY) (by simpa using cod₀ _ _ r.1) (by simpa using cod₁ _ _ r.1) r.2
  | @arr _ _ B₁ q _ _ _ ih₁ ih₂ =>
    obtain ⟨A₀, F₀, dom₀, cod₀, rfl⟩ :=
      Decode.pi_inv (by simpa using h₀ : ⊨[V₀] Dinf.pi _ _ ∼ Dinf.pi _ _ ∈[_] R₀)
    obtain ⟨A₁, F₁, dom₁, cod₁, rfl⟩ :=
      Decode.pi_inv (by simpa using h₁ : ⊨[V₁] Dinf.pi _ _ ∼ Dinf.pi _ _ ∈[_] R₁)
    intro x y r
    simp at r ⊢
    intro z z' rz
    have w : ⟦ Δ ∣ B₁ ∣ Fin.last _ ⟧ᵃ ε g z ~ ⟦ Δ ∣ B₁ ∣ Fin.last _ ⟧ᵃ ε' g' z' ∈ₚ q.src A₀ A₁ := by
      simpa using ih₁ hE₀ hE₁ ag ag' hε hε' hX hY dom₀ dom₁ (by simpa using rz)
    have i₂ := ih₂ hE₀ hE₁ ag ag' hε hε' hX hY (by simpa using cod₀ _ _ (Polarity.rel_src _ w rz))
      (by simpa using cod₁ _ _ (Polarity.rel_src _ rz w))
    simpa using i₂ (by simpa using r _ _ w)
  | prod _ _ ih₁ ih₂ =>
    obtain ⟨A₀, F₀, dom₀, cod₀, rfl⟩ :=
      Decode.sigma_inv (by simpa using h₀ : ⊨[V₀] Dinf.sigma _ _ ∼ Dinf.sigma _ _ ∈[_] R₀)
    obtain ⟨A₁, F₁, dom₁, cod₁, rfl⟩ :=
      Decode.sigma_inv (by simpa using h₁ : ⊨[V₁] Dinf.sigma _ _ ∼ Dinf.sigma _ _ ∈[_] R₁)
    intro x y r
    simp at r ⊢
    have w := ih₁ hE₀ hE₁ ag ag' hε hε' hX hY dom₀ dom₁ r.1
    refine ⟨w, ?_⟩
    have i₂ := ih₂ hE₀ hE₁ ag ag' hε hε' hX hY (by simpa using cod₀ _ _ (Polarity.rel_src _ r.1 w))
      (by simpa using cod₁ _ _ (Polarity.rel_src _ w r.1))
    simpa using i₂ (by simpa using r.2)

theorem Positive.act_cancel (hB : Θ ∣ Γ ⊢[p, I₀, q] B) (hfg : ∀ d y, g d (f d y) = y)
    (h : ⊨[W] ⟦ Δ ∣ B ⟧ᵈ ρ ∼ ⟦ Δ ∣ B ⟧ᵈ ρ' ∈[k] R) (r : x ~ y ∈ₚ R) :
    ⟦ Δ ∣ B ∣ Fin.last _ ⟧ᵃ ε (p.src g f) (⟦ Δ ∣ B ∣ Fin.last _ ⟧ᵃ ε (p.src f g) x) ~ y ∈ₚ R := by
  induction hB generalizing R x y with
  | leaf => simpa using r
  | family => simpa [Tm.actDen, Polarity.src, hfg] using r
  | pi _ _ ih =>
    obtain ⟨A, F, -, cod, rfl⟩ :=
      Decode.pi_inv (by simpa using h : ⊨[W] Dinf.pi _ _ ∼ Dinf.pi _ _ ∈[_] R)
    exact fun z z' rz => by simpa using ih (by simpa using cod z z' rz) (r z z' rz)
  | sigma _ _ ih =>
    obtain ⟨A, F, -, cod, rfl⟩ :=
      Decode.sigma_inv (by simpa using h : ⊨[W] Dinf.sigma _ _ ∼ Dinf.sigma _ _ ∈[_] R)
    exact ⟨by simpa using r.1, by simpa using ih (by simpa using cod _ _ r.1) r.2⟩
  | arr _ _ ih₁ ih₂ =>
    obtain ⟨A, F, dom, cod, rfl⟩ :=
      Decode.pi_inv (by simpa using h : ⊨[W] Dinf.pi _ _ ∼ Dinf.pi _ _ ∈[_] R)
    intro z z' rz
    have w := ih₁ (ε := ε) dom rz
    simp at w
    simpa [PERRespND.congr F (A.trans w (A.symm rz))] using
      ih₂ (by simpa using cod _ _ w) (r _ _ w)
  | prod _ _ ih₁ ih₂ =>
    obtain ⟨A, F, dom, cod, rfl⟩ :=
      Decode.sigma_inv (by simpa using h : ⊨[W] Dinf.sigma _ _ ∼ Dinf.sigma _ _ ∈[_] R)
    have w := ih₁ (ε := ε) dom r.1
    refine ⟨by simpa using w, ?_⟩
    simpa [PERRespND.congr F (A.trans w (A.symm r.1))] using ih₂ (by simpa using cod _ _ r.1) r.2

theorem Sig.fix_cancel {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) (j : Fin (Δ c).arity)
    (r : i ~ i' ∈ₚ Δ.idx c (Δ.stage c W))
    (h : ⊨[W] Δ.bodyVal c j (Dinf.fam c) i ∼ Δ.bodyVal c j (Dinf.fam c) i' ∈[K] R)
    (x : u ~ u' ∈ₚ R) :
    Dinf.inj c j (⟦ Δ ∣ (Δ c).body j ∣ Fin.last 1 ⟧ᵃ ε (ƛₛ _ y ↦ Dinf.fst y)
      (⟦ Δ ∣ (Δ c).body j ∣ Fin.last 1 ⟧ᵃ ε (Dinf.graph g) u)) ~ Dinf.inj c j u'
        ∈ₚ (Δ.fix c (Δ.stage c W)) i :=
  Sig.fix_intro hΔ ih hW hc j r h
    ((Sig.body_positive hΔ c j).act_cancel (fun _ _ => by simp [Dinf.graph]) h x)

public structure Sig.ElimData (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (Γ : Ctx k n) (P : Tm k (n + 2))
    (ℓ : Nat) (e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (W : World)
    (ρ : Bool → ValEnv n) : Prop where
  wf : ⊢ Δ
  sound : Δ.Sound (Fin.castLE hk c) (le_of_lt (Fin.castLE hk c).isLt)
  adm : Δ.Admissible k W
  models : ∀ a b, Δ ⊨[W] ρ a ≡ ρ b ∶ Γ
  motive : Δ ∣ Γ ∷ (Δ.prefix hk)[c].indexTy ∷ μ c # 0 ⊨[W] P ≡ P ∶ 𝓤 ℓ
  methods : ∀ a b j, Δ ∣ Γ ∷ (Δ.prefix hk)[c].indexTy ∷
    ((Δ.prefix hk)[c].body j [/ ⇡ ((Δ.prefix hk)[c].total P) , # 0 ]) ⊨[W]
    e a j ≡ e b j ∶ (Δ.prefix hk)[c].methodTy j P

public theorem Sig.ElimData.index {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ) :
    ⊨[W] Δ.indexVal (Fin.castLE hk c) ∼ Δ.indexVal (Fin.castLE hk c)
      ∈[Δ[Fin.castLE hk c].level] Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) :=
  h.sound.index h.wf h.adm c.isLt

public theorem Sig.ElimData.models_index {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ)
    (a b : Bool) (r : i ~ i' ∈ₚ Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) :
    Δ ⊨[W] ρ a ∷ i ≡ ρ b ∷ i' ∶ Γ ∷ (Δ.prefix hk)[c].indexTy :=
  (h.models a b).cons (by simpa [Sig.eval_indexTy] using h.index) r

public theorem Sig.ElimData.motive_dec {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ)
    (a b : Bool) (r : i ~ i' ∈ₚ Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (x : v ~ v' ∈ₚ (Δ.fix (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) i) :
    ∃ R, ⊨[W] ⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ i ∷ v) ∼ ⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ i' ∷ v') ∈[ℓ] R :=
  (h.motive.types ((h.models_index a b r).cons (τ := μ c # 0)
    (by simpa using Decode.mu (h.adm.fixed _ c.isLt) le_rfl r) x)).1

theorem Sig.ElimData.motive_mem {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ)
    (a b : Bool) (r : i ~ i' ∈ₚ Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (hy : y' ~ x ∈ₚ (Δ.fix (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) i)
    (hxy : x ~ y ∈ₚ (Δ.fix (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) i)
    (d : ⊨[W] ⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ i ∷ x') ∼ ⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ i' ∷ y') ∈[k'] R) (m : p ~ q ∈ₚ R) :
    p ~ q ∈ₚ Decode.per W (⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ i ∷ x)) (⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ i' ∷ y)) := by
  obtain ⟨_, d₀⟩ := h.motive_dec a b r hxy
  obtain ⟨_, d₁⟩ := h.motive_dec a b r (PER.symm _ hy)
  simpa [Decode.per_eq d₀, Decode.left_eq d₀ d₁, Decode.right_eq d₁ d] using m

public theorem Sig.ElimData.total {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ)
    (a b : Bool) (r : d ~ d' ∈ₚ Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) :
    ∃ R, (⊨[W] Dinf.app (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ a)) d ∼
      Dinf.app (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ b)) d' ∈[max Δ[Fin.castLE hk c].level ℓ] R) ∧
      ∀ x y p q, x ~ y ∈ₚ (Δ.fix (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) d →
        (Dinf.pair x p ~ Dinf.pair y q ∈ₚ R ↔
          p ~ q ∈ₚ Decode.per W (⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ d ∷ x)) (⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ d' ∷ y))) := by
  have dμ : ⊨[W] ⟦ Δ ∣ μ c # 0 ⟧ᵈ (ρ a ∷ d) ∼ ⟦ Δ ∣ μ c # 0 ⟧ᵈ (ρ b ∷ d')
      ∈[Δ[Fin.castLE hk c].level] (Δ.fix (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) d := by
    simpa using Decode.mu (h.adm.fixed _ c.isLt) le_rfl r
  obtain ⟨F, dS, hF⟩ := Decode.sigma_eval (dμ.cumul (le_max_left _ ℓ))
    fun x y rx => have ⟨R, e⟩ := h.motive_dec a b r rx; ⟨R, e.cumul (le_max_right _ ℓ)⟩
  refine ⟨_, by simpa [Decl.total] using dS, fun x y p q rx => ?_⟩
  obtain ⟨R, d⟩ := h.motive_dec a b r rx
  simp [Decode.per_eq d, ← hF x y _ _ rx d]
  exact ⟨fun hb => by simpa using hb.2, fun hb => ⟨by simpa using rx, by simpa using hb⟩⟩

theorem Sig.ElimData.decodes {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ) :
    Decodes W (Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
      (Dinf.app (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ false)))
      (Dinf.app (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ false))) := by
  intro _ _ r
  obtain ⟨R, d, -⟩ := h.total false false r
  exact ⟨_, R, d⟩

noncomputable def Sig.ElimData.tot {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ) :
    ((Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) →ₚ PER D∞) :=
  h.decodes.fam

theorem Sig.ElimData.tot_dec {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ)
    (a b : Bool) (r : d ~ d' ∈ₚ Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) :
    ⊨[W] Dinf.app (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ a)) d ∼
      Dinf.app (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ b)) d' ∈[max Δ[Fin.castLE hk c].level ℓ]
        h.tot d := by
  have rd := PER.refl_left _ r
  obtain ⟨R, e, -⟩ := h.total a b r
  obtain ⟨R₀, e₀, -⟩ := h.total false a rd
  obtain ⟨R₁, e₁, -⟩ := h.total false false rd
  simpa [Sig.ElimData.tot, h.decodes.fib_eq rd e₁, Decode.left_eq e₁ e₀,
    Decode.mid_eq e₀ e] using e

theorem Sig.ElimData.tot_fib {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ)
    (a b : Bool) (r : d ~ d' ∈ₚ Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (hx : x ~ y ∈ₚ (Δ.fix (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) d) :
    Dinf.pair x p ~ Dinf.pair y q ∈ₚ h.tot d ↔
      p ~ q ∈ₚ Decode.per W (⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ d ∷ x)) (⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ d' ∷ y)) := by
  obtain ⟨R, e, hR⟩ := h.total a b r
  simpa [Decode.left_eq (h.tot_dec a b r) e] using hR x y p q hx


noncomputable def Sig.ElimData.pred {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ) :
    ((Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) →ₚ PER D∞) :=
  (Decode.decoding W).recFam (Δ.fix (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) false
    (fun a i v => ⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ i ∷ v)) (fun a i v => Δ.recVal hk c (e a) (ρ a) i v)
    fun a b _ _ _ _ r x => have ⟨R, d⟩ := h.motive_dec a b r x; ⟨ℓ, R, d⟩

theorem Sig.ElimData.closed {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ) :
    Δ.Closed (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) h.pred := by
  have hc : (Fin.castLE hk c).val < k := c.isLt
  intro i x y hr
  refine ⟨Sig.fix_closed h.wf h.sound h.adm hc i x y
    (Sig.read_mono (X := h.pred) h.wf h.sound h.adm hc (fun _ _ _ g => g.1) i x y hr),
    fun a b i₀ i₁ hi₀ hi₁ => ?_⟩
  obtain ⟨i', j, u, u', r, rfl, rfl, m⟩ := hr
  have i₀₁ := PER.trans _ (PER.symm _ hi₀) hi₁
  have pos := Sig.body_positive h.wf (Fin.castLE hk c) j
  obtain ⟨_, dA, mA⟩ := Sig.read_shift h.wf h.sound h.adm hc j r hi₁ i₀₁ m
  have hE := Sig.BodyEnv.stage h.wf h.sound h.adm hc (Δ.stage_le _ W)
    (Δ.stage_agree h.adm.levels _) i₀₁
    (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ a)) (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ b))
  obtain ⟨_, dT⟩ := pos.decode hE (X := h.tot) (fun _ _ rd => h.tot_dec a b rd) (le_max_left _ ℓ)
  obtain ⟨_, _, dm, xm⟩ := h.methods a b j _ _ ((h.models_index a b i₀₁).cons
    (by rwa [Sig.eval_argTotal Δ hk c j P (ρ a), Sig.eval_argTotal Δ hk c j P (ρ b)])
    (pos.decode_act (Sig.BodyEnv.set h.wf h.sound h.adm hc h.pred i₀₁) hE
      (Env.agree_family (Dinf.fam c) _ i₀) (Env.agree_family (Dinf.fam c) _ i₁)
      (Env.agree_family (Dinf.fam c) _ i₀) (Env.agree_family (Dinf.fam c) _ i₁)
      (X := h.pred) (Y := h.tot) (g := Dinf.graph (Δ.recVal hk c (e a) (ρ a)))
      (g' := Dinf.graph (Δ.recVal hk c (e b) (ρ b)))
      (fun _ _ => Δ.fam_set _ _ h.pred)
      (fun _ _ rd => h.tot_dec a b rd)
      (fun d d' _ _ rd xy => by
        simpa [Dinf.graph] using (h.tot_fib a b rd xy.1).2 (xy.2 a b d d' (PER.refl_left _ rd) rd))
      dA dT mA))
  obtain ⟨RB, dB, mB⟩ :=
    Sig.read_fix (X := h.pred) h.wf h.sound h.adm hc (fun _ _ _ g => g.1) j r hi₁ i₀₁ m
  rw [Sig.eval_methodTy Δ hk c j P (ρ a), Sig.eval_methodTy Δ hk c j P (ρ b)] at dm
  refine h.motive_mem a b i₀₁
    (Sig.fix_cancel h.wf h.sound h.adm hc j i₀₁ dB (ε := ∅ ∷ Dinf.fam c ∷ i₁)
      (g := Δ.recVal hk c (e b) (ρ b)) (RB.symm mB))
    (Sig.fix_intro h.wf h.sound h.adm hc j i₀₁ dB mB) dm ?_
  simpa [Sig.recVal_fix Δ hk c (e a) (ρ a) j, Sig.recVal_fix Δ hk c (e b) (ρ b) j] using xm

public theorem Sig.ElimData.induction {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ)
    (r : i ~ i' ∈ₚ Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (x : v ~ v' ∈ₚ (Δ.fix (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) i) (a b : Bool) :
    Δ.recVal hk c (e a) (ρ a) i v ~ Δ.recVal hk c (e b) (ρ b) i' v' ∈ₚ
      Decode.per W (⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ i ∷ v)) (⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ i' ∷ v')) :=
  (x h.pred h.closed).2 a b i i' (PER.refl_left _ r) r

@[expose]
public noncomputable def Sig.etaFam (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (hW : Δ.Admissible k W)
    (ρ : Bool → ValEnv n) : ((Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) →ₚ PER D∞) :=
  (Decode.decoding W).recFam (Δ.fix (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) none
    (fun _ i _ => Dinf.mu c i)
    (fun a i v => a.elim v fun b => Δ.recVal hk c
      (Δ.prefix hk)[c].etaMethods (ρ b) i v)
    fun _ _ _ _ _ _ r _ => ⟨_, _, Decode.mu (hW.fixed (Fin.castLE hk c) c.isLt) le_rfl r⟩

public theorem Sig.eta_closed {Δ : Sig s} {hk : k ≤ s} {c : Fin k} (hΔ : ⊢ Δ)
    (ih : Δ.Sound (Fin.castLE hk c) (le_of_lt (Fin.castLE hk c).isLt)) (hW : Δ.Admissible k W)
    (ρ : Bool → ValEnv n) :
    Δ.Closed (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) (Δ.etaFam hk c hW ρ) := by
  have hc : (Fin.castLE hk c).val < k := c.isLt
  intro i x y hr
  refine ⟨Sig.fix_closed hΔ ih hW hc i x y
    (Sig.read_mono (X := Δ.etaFam hk c hW ρ) hΔ ih hW hc (fun _ _ _ g => g.1) i x y hr),
    fun a b i₀ i₁ hi₀ hi₁ => ?_⟩
  obtain ⟨i', j, u, u', r, rfl, rfl, m⟩ := hr
  have i₀₁ := PER.trans _ (PER.symm _ hi₀) hi₁
  obtain ⟨RB, dB, mB⟩ :=
    Sig.read_fix (X := Δ.etaFam hk c hW ρ) hΔ ih hW hc (fun _ _ _ g => g.1) j r hi₁ i₀₁ m
  have t := Sig.fix_intro hΔ ih hW hc j i₀₁ dB mB
  have dmu : ⊨[W] Dinf.mu c i₀ ∼ Dinf.mu c i₁ ∈[Δ[Fin.castLE hk c].level]
      (Δ.fix (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) i₀ :=
    Decode.mu (hW.fixed (Fin.castLE hk c) c.isLt) le_rfl i₀₁
  simp [Decode.per_eq dmu]
  refine PER.trans _ ?_ (PER.trans _ (PER.symm _ t) ?_)
  · cases a with
    | none => exact t
    | some b =>
      simpa [Sig.recVal_fix Δ hk c _ (ρ b) j, Decl.etaMethods, Sig.eval_comap Δ hk c j] using
        Sig.fix_cancel hΔ ih hW hc j i₀₁ dB (ε := ∅ ∷ Dinf.fam c ∷ i₀)
          (g := Δ.recVal hk c _ (ρ b)) mB
  · cases b with
    | none => exact t
    | some b =>
      simpa [Sig.recVal_fix Δ hk c _ (ρ b) j, Decl.etaMethods, Sig.eval_comap Δ hk c j] using
        PER.symm _ (Sig.fix_cancel hΔ ih hW hc j i₀₁ dB (ε := ∅ ∷ Dinf.fam c ∷ i₁)
          (g := Δ.recVal hk c _ (ρ b)) (PER.symm _ mB))

public theorem Sig.ElimData.ofPair {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e₁ e₂ : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (hΔ : ⊢ Δ)
    (ih : Δ.Sound (Fin.castLE hk c) (le_of_lt (Fin.castLE hk c).isLt)) (hW : Δ.Admissible k W)
    (hρ : Δ ⊨[W] ρ₁ ≡ ρ₂ ∶ Γ)
    (vP : Δ ∣ Γ ∷ (Δ.prefix hk)[c].indexTy ∷ μ c # 0 ⊨[W] P ≡ P ∶ 𝓤 ℓ)
    (ve : ∀ j, Δ ∣ Γ ∷ (Δ.prefix hk)[c].indexTy ∷
      ((Δ.prefix hk)[c].body j [/ ⇡ ((Δ.prefix hk)[c].total P) , # 0 ]) ⊨[W]
      e₁ j ≡ e₂ j ∶ (Δ.prefix hk)[c].methodTy j P) :
    Δ.ElimData hk c Γ P ℓ (fun a => cond a e₂ e₁) W (fun a => cond a ρ₂ ρ₁) where
  wf := hΔ
  sound := ih
  adm := hW
  models a b := by
    cases a <;> cases b
    · exact hρ.refl_left
    · exact hρ
    · exact hρ.symm
    · exact hρ.symm.refl_left
  motive := vP
  methods a b j := by
    cases a <;> cases b
    · exact (ve j).trans (ve j).symm
    · exact ve j
    · exact (ve j).symm
    · exact (ve j).symm.trans (ve j)

end Realizability
