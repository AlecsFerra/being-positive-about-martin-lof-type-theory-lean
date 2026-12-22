module

public import PositiveTT.Model.WeakHeadNormalization.Elim
public import PositiveTT.Typing.Action
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.Congruence
import PositiveTT.Typing.Embed
import PositiveTT.Typing.Regularity
import PositiveTT.Typing.TypingProperties

namespace WeakHeadNormalization

open WeakHeadNormalization

attribute [local simp] Tm.subst_lift_subst1 Tm.subst_lift_subst2

public theorem ValidIn.cons (v : Δ ∣ Γ ⊨[W] τ ≡ τ' ∶ 𝓤 ℓ) (hσ : Δ ⊨[W] σ₁ ≡ σ₂ ∶ Γ)
    (d : Δ ⊨[W] τ.subst σ₁ ∼ T ∈[ℓ'] R) (r : a ~ b ∈ₚ R) :
    Δ ⊨[W] σ₁.extend a ≡ σ₂.extend b ∶ Γ ∷ τ := by
  obtain ⟨_, d'⟩ := v.refl_left.types hσ
  obtain rfl := d.left_eq d'
  exact hσ.cons d' r

public theorem ValidIn.subst1 (v : Δ ∣ Γ ∷ τ ⊨[W] t ≡ t' ∶ υ) (h : Δ ∣ Γ ⊨[W] m ≡ m' ∶ τ) :
    Δ ∣ Γ ⊨[W] t [/ m ] ≡ t' [/ m' ] ∶ υ [/ m ] := fun σ₁ σ₂ hσ => by
  obtain ⟨_, _, d, r⟩ := h _ _ hσ
  obtain ⟨_, _, d', r'⟩ := h.refl_left _ _ hσ
  obtain ⟨_, _, e, x⟩ := v _ _ (hσ.cons d r)
  obtain ⟨_, _, e', -⟩ := v _ _ (hσ.cons d' r')
  obtain rfl := e.left_eq e'
  exact ⟨_, _, by simpa using e', by simpa using x⟩

public theorem ValidIn.pi (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ Π̶ τ₁ υ₁ ≡ Π̶ τ₂ υ₂ ∶ 𝓤 (max ℓ₁ ℓ₂))
    (v : Δ ∣ Γ ⊨[W] τ₁ ≡ τ₂ ∶ 𝓤 ℓ₁) (v' : Δ ∣ Γ ∷ τ₁ ⊨[W] υ₁ ≡ υ₂ ∶ 𝓤 ℓ₂) :
    Δ ∣ Γ ⊨[W] Π̶ τ₁ υ₁ ≡ Π̶ τ₂ υ₂ ∶ 𝓤 (max ℓ₁ ℓ₂) := .of_type fun _ _ hσ =>
  have ⟨_, d⟩ := v.types hσ
  have ⟨_, e, _⟩ := Decode.pi (d.cumul (le_max_left _ ℓ₂))
    (fun _ _ r => have ⟨_, e⟩ := v'.types (v.cons hσ d r)
      ⟨_, by simpa using e.cumul (le_max_right ℓ₁ _)⟩) (hσ.congr hΔ hΓ h)
  ⟨_, e⟩

public theorem ValidIn.sigma (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ)
    (h : Δ ∣ Γ ⊢ Σ̶ τ₁ υ₁ ≡ Σ̶ τ₂ υ₂ ∶ 𝓤 (max ℓ₁ ℓ₂)) (v : Δ ∣ Γ ⊨[W] τ₁ ≡ τ₂ ∶ 𝓤 ℓ₁)
    (v' : Δ ∣ Γ ∷ τ₁ ⊨[W] υ₁ ≡ υ₂ ∶ 𝓤 ℓ₂) :
    Δ ∣ Γ ⊨[W] Σ̶ τ₁ υ₁ ≡ Σ̶ τ₂ υ₂ ∶ 𝓤 (max ℓ₁ ℓ₂) := .of_type fun _ _ hσ =>
  have ⟨_, d⟩ := v.types hσ
  have ⟨_, e, _⟩ := Decode.sigma (d.cumul (le_max_left _ ℓ₂))
    (fun _ _ r => have ⟨_, e⟩ := v'.types (v.cons hσ d r)
      ⟨_, by simpa using e.cumul (le_max_right ℓ₁ _)⟩) (hσ.congr hΔ hΓ h)
  ⟨_, e⟩

public theorem ValidIn.lam (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ ƛ t₁ ≡ ƛ t₂ ∶ Π̶ τ υ)
    (ht : Δ ∣ Γ ∷ τ ⊢ t₁ ≡ t₂ ∶ υ) (vT : Δ ∣ Γ ⊨[W] Π̶ τ υ ≡ Π̶ τ υ ∶ 𝓤 ℓ)
    (v : Δ ∣ Γ ∷ τ ⊨[W] t₁ ≡ t₂ ∶ υ) (vτ : Δ ∣ Γ ⊨[W] τ ≡ τ ∶ 𝓤 ℓ') :
    Δ ∣ Γ ⊨[W] ƛ t₁ ≡ ƛ t₂ ∶ Π̶ τ υ := fun σ₁ σ₂ hσ => by
  obtain ⟨_, d⟩ := vT.types hσ
  obtain ⟨_, _, dom, cod, rfl⟩ := d.pi_inv
  refine ⟨_, _, d, .intro (hσ.congr hΔ hΓ h) (.lam _) (.lam _), fun a b r => ?_⟩
  obtain ⟨_, _, e, x⟩ := v _ _ (vτ.cons hσ dom r)
  have c := cod a b r
  obtain rfl := c.left_eq (by simpa using e)
  have ra := dom.saturated.escape r
  have rb := dom.symm.saturated.escape (PER.symm _ r)
  exact c.elim_expand (.step (.lamβ (ht.wf_left.subst hσ.left.lift) ra.wf_left) (.appLam _ _))
    (.step (.lamβ (ht.wf_right.subst hσ.right.lift) rb.wf_left) (.appLam _ _)) (by simpa using x)

public theorem ValidIn.app (vf : Δ ∣ Γ ⊨[W] t₁ ≡ t₂ ∶ Π̶ τ υ) (va : Δ ∣ Γ ⊨[W] m₁ ≡ m₂ ∶ τ) :
    Δ ∣ Γ ⊨[W] t₁ m₁ ≡ t₂ m₂ ∶ υ [/ m₁ ] := fun σ₁ σ₂ hσ => by
  obtain ⟨_, _, d, x⟩ := vf _ _ hσ
  obtain ⟨_, _, dom, cod, rfl⟩ := d.pi_inv
  obtain ⟨_, _, e, r⟩ := va _ _ hσ
  obtain ⟨_, _, e', r'⟩ := va.refl_left _ _ hσ
  obtain rfl := dom.left_eq e
  obtain rfl := dom.left_eq e'
  exact ⟨_, _, by simpa using cod _ _ r', by simpa using x.2 _ _ r⟩

public theorem ValidIn.lamβ (h : Δ ∣ Γ ⊢ (ƛ t) m ≡ t [/ m ] ∶ υ [/ m ])
    (v : Δ ∣ Γ ∷ τ ⊨[W] t ≡ t ∶ υ)
    (vm : Δ ∣ Γ ⊨[W] m ≡ m ∶ τ) : Δ ∣ Γ ⊨[W] (ƛ t) m ≡ t [/ m ] ∶ υ [/ m ] :=
  .step h (fun σ => by simpa using HeadStep.appLam (Δ := Δ) (t.subst σ.lift) (m.subst σ))
    (v.subst1 vm)

public theorem ValidIn.lamη (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ t ∶ Π̶ τ υ)
    (v : Δ ∣ Γ ⊨[W] t ≡ t ∶ Π̶ τ υ) : Δ ∣ Γ ⊨[W] t ≡ ƛ (⇡ t # 0) ∶ Π̶ τ υ := fun σ₁ σ₂ hσ => by
  obtain ⟨_, _, d, x⟩ := v _ _ hσ
  have ty := h.subst hσ.right
  obtain ⟨_, _, dom, cod, rfl⟩ := d.pi_inv
  have e := hσ.congr hΔ hΓ (.lamη h)
  refine ⟨_, _, d, ⟨e, x.1.left, .intro e.wf_right (.lam _)⟩, fun a b r => ?_⟩
  have rb := dom.symm.saturated.escape (PER.symm _ r)
  exact (cod a b r).expand_right (.step
    (by simpa [Tm.subst1] using DefEq.lamβ (.app_zero ty) rb.wf_left) (by
      simpa [Tm.subst1] using HeadStep.appLam (Δ := Δ) (⇡ (t.subst σ₂) # 0) b)) (x.2 a b r)

public theorem ValidIn.pair (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ ⸨ a₁ , b₁ ⸩ ≡ ⸨ a₂ , b₂ ⸩ ∶ Σ̶ τ υ)
    (ha : Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ τ) (hb : Δ ∣ Γ ⊢ b₁ ≡ b₂ ∶ υ [/ a₁ ]) (hυ : Δ ∣ Γ ⊢ υ [/ a₁ ] ≡ υ [/ a₂ ] ∶ 𝓤 q)
    (vT : Δ ∣ Γ ⊨[W] Σ̶ τ υ ≡ Σ̶ τ υ ∶ 𝓤 ℓ) (va : Δ ∣ Γ ⊨[W] a₁ ≡ a₂ ∶ τ)
    (vb : Δ ∣ Γ ⊨[W] b₁ ≡ b₂ ∶ υ [/ a₁ ]) :
    Δ ∣ Γ ⊨[W] ⸨ a₁ , b₁ ⸩ ≡ ⸨ a₂ , b₂ ⸩ ∶ Σ̶ τ υ := fun σ₁ σ₂ hσ => by
  obtain ⟨_, d⟩ := vT.types hσ
  obtain ⟨_, F, dom, cod, rfl⟩ := d.sigma_inv
  obtain ⟨_, _, e, r⟩ := va _ _ hσ
  obtain ⟨_, _, e', r'⟩ := vb _ _ hσ
  obtain rfl := dom.left_eq e
  have c := cod _ _ r
  obtain rfl := c.left_eq (by simpa using e')
  have a₁' := (ha.subst hσ.left).wf_left
  have a₂' := (ha.subst hσ.right).wf_right
  have b₁' := (hb.subst hσ.left).wf_left
  have b₂' := ((hb.wf_right.conv hυ).subst hσ.right).wf_right
  have m := dom.elim_expand
    (.step (.fstβ a₁' (υ := υ.subst σ₁.lift) (by simpa using b₁')) (.fstPair _ _))
    (.step (.fstβ a₂' (υ := υ.subst σ₂.lift) (by simpa using b₂')) (.fstPair _ _)) r
  refine ⟨_, _, d, .intro (hσ.congr hΔ hΓ h) (.pair _ _) (.pair _ _), m, ?_⟩
  have e := F.congr (dom.saturated.expand
    (.step (.fstβ a₁' (υ := υ.subst σ₁.lift) (by simpa using b₁')) (.fstPair _ _))
      (PER.refl_left _ r))
  refine e ▸ c.elim_expand
    (.step (.sndβ a₁' (υ := υ.subst σ₁.lift) (by simpa using b₁')) (.sndPair _ _))
    (.step (.sndβ a₂' (υ := υ.subst σ₂.lift) (by simpa using b₂')) (.sndPair _ _)) r'

public theorem ValidIn.fst (v : Δ ∣ Γ ⊨[W] p₁ ≡ p₂ ∶ Σ̶ τ υ) : Δ ∣ Γ ⊨[W] pr₁ p₁ ≡ pr₁ p₂ ∶ τ :=
  fun σ₁ σ₂ hσ => by
    obtain ⟨_, _, d, x⟩ := v _ _ hσ
    obtain ⟨_, _, dom, -, rfl⟩ := d.sigma_inv
    exact ⟨_, _, dom, x.2.1⟩

public theorem ValidIn.snd (v : Δ ∣ Γ ⊨[W] p₁ ≡ p₂ ∶ Σ̶ τ υ) :
    Δ ∣ Γ ⊨[W] pr₂ p₁ ≡ pr₂ p₂ ∶ υ [/ pr₁ p₁ ] := fun σ₁ σ₂ hσ => by
  obtain ⟨_, _, d, x⟩ := v _ _ hσ
  obtain ⟨_, _, d', x'⟩ := v.refl_left _ _ hσ
  obtain rfl := d.left_eq d'
  obtain ⟨_, _, -, cod, rfl⟩ := d.sigma_inv
  exact ⟨_, _, by simpa using cod _ _ x'.2.1, x.2.2⟩

public theorem ValidIn.pairη (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ p ∶ Σ̶ τ υ)
    (v : Δ ∣ Γ ⊨[W] p ≡ p ∶ Σ̶ τ υ) : Δ ∣ Γ ⊨[W] p ≡ ⸨ pr₁ p , pr₂ p ⸩ ∶ Σ̶ τ υ := fun σ₁ σ₂ hσ => by
  obtain ⟨_, _, d, x⟩ := v _ _ hσ
  have ty := h.subst hσ.right
  obtain ⟨_, _, dom, cod, rfl⟩ := d.sigma_inv
  have e := hσ.congr hΔ hΓ (.pairη h)
  exact ⟨_, _, d, ⟨e, x.1.left, .intro e.wf_right (.pair _ _)⟩,
    dom.expand_right (.step (.fstβ (.fst ty) (.snd ty)) (.fstPair _ _)) x.2.1,
    (cod _ _ x.2.1).expand_right (.step (.sndβ (.fst ty) (.snd ty)) (.sndPair _ _)) x.2.2⟩

public theorem ValidIn.topElim {Ψ : Ctx s m} {W : World Ψ} (hC : Δ ∣ Γ ∷ ⊤̶ ⊢ C ∶ 𝓤 ℓ)
    (hd : Δ ∣ Γ ⊢ d₁ ≡ d₂ ∶ C [/ ⋆ ])
    (vC : Δ ∣ Γ ∷ ⊤̶ ⊨[W] C ≡ C ∶ 𝓤 ℓ) (vd : Δ ∣ Γ ⊨[W] d₁ ≡ d₂ ∶ C [/ ⋆ ])
    (vt : Δ ∣ Γ ⊨[W] t₁ ≡ t₂ ∶ ⊤̶) : Δ ∣ Γ ⊨[W] Tm.topElim d₁ t₁ ≡ Tm.topElim d₂ t₂ ∶ C [/ t₁ ] :=
  fun σ₁ σ₂ hσ => by
    have dT := Decode.top Δ W
    obtain ⟨_, _, e, r⟩ := vt _ _ hσ
    obtain ⟨_, _, e', r'⟩ := vt.refl_left _ _ hσ
    obtain rfl := e.left_eq dT
    obtain rfl := e'.left_eq dT
    have m : (⋆ : Tm _ m) ~ ⋆ ∈ₚ TopRel Δ Ψ :=
      ⟨⟨_, .rfl .star, .inl rfl⟩, _, .rfl .star, .inl rfl⟩
    obtain ⟨_, D₀⟩ := vC.types (hσ.cons e' r')
    obtain ⟨_, D⟩ := vC.types (hσ.cons dT r)
    obtain ⟨_, D₁⟩ := vC.types (hσ.cons dT ⟨r.1, m.2⟩)
    obtain ⟨_, D₂⟩ := vC.types (hσ.cons dT m)
    obtain rfl := D₀.left_eq D
    obtain rfl := D₀.left_eq D₁
    obtain rfl := D₁.right_eq D₂
    obtain ⟨_, _, e, z⟩ := vd _ _ hσ
    obtain rfl := D₂.left_eq (by simpa using e)
    obtain ⟨_, E₁⟩ := vC.types (hσ.refl_left.cons (R := TopRel Δ Ψ) (by simpa using dT) ⟨m.1, r.1⟩)
    obtain ⟨_, E₂⟩ := vC.types (hσ.refl_right.cons (R := TopRel Δ Ψ) (by simpa using dT) ⟨m.1, r.2⟩)
    obtain ⟨⟨_, hx, nx⟩, _, hy, ny⟩ := r
    have b₁ := Reduces.topElim (hC.subst hσ.left.lift)
      (by simpa using (hd.subst hσ.left).wf_left) (by simpa using E₁.escape) hx nx
    have b₂ := Reduces.topElim (hC.subst hσ.right.lift)
      (by simpa using (hd.subst hσ.right).wf_right) (by simpa using E₂.escape) hy ny
    exact ⟨_, _, by simpa using D₀, D.elim_expand (by simpa using b₁) (by simpa using b₂) z⟩

public theorem ValidIn.topη (v : Δ ∣ Γ ⊨[W] t ≡ t ∶ ⊤̶) :
    Δ ∣ Γ ⊨[W] t ≡ ⋆ ∶ ⊤̶ := fun σ₁ σ₂ hσ => by
  have dT := Decode.top Δ W
  obtain ⟨_, _, e, r⟩ := v _ _ hσ
  obtain rfl := e.left_eq dT
  exact ⟨_, _, dT, r.1, _, .rfl .star, .inl rfl⟩

public theorem ValidIn.id (vτ : Δ ∣ Γ ⊨[W] τ₁ ≡ τ₂ ∶ 𝓤 ℓ) (va : Δ ∣ Γ ⊨[W] a₁ ≡ a₂ ∶ τ₁)
    (vb : Δ ∣ Γ ⊨[W] b₁ ≡ b₂ ∶ τ₁) : Δ ∣ Γ ⊨[W] Id τ₁ a₁ b₁ ≡ Id τ₂ a₂ b₂ ∶ 𝓤 ℓ :=
  .of_type fun σ₁ σ₂ hσ => by
    obtain ⟨_, d⟩ := vτ.types hσ
    obtain ⟨_, _, e, r⟩ := va _ _ hσ
    obtain ⟨_, _, e', r'⟩ := vb _ _ hσ
    obtain rfl := d.left_eq e
    obtain rfl := d.left_eq e'
    exact ⟨_, d.id r r'⟩

public theorem ValidIn.refl (h : Δ ∣ Γ ⊢ refl ∶ Id τ a a) (vτ : Δ ∣ Γ ⊨[W] τ ≡ τ ∶ 𝓤 ℓ)
    (va : Δ ∣ Γ ⊨[W] a ≡ a ∶ τ) : Δ ∣ Γ ⊨[W] refl ≡ refl ∶ Id τ a a := fun σ₁ σ₂ hσ => by
  obtain ⟨_, d⟩ := vτ.types hσ
  obtain ⟨_, _, e, r⟩ := va _ _ hσ
  obtain rfl := d.left_eq e
  have t := h.subst hσ.left
  exact ⟨_, _, d.id r r, _, _, .rfl t, .rfl t, t, .inl ⟨.refl, .refl, rfl, rfl, PER.refl_left _ r⟩⟩

theorem ValRel.refl_rel (h : Δ ∣ Ψ ⊢ refl ∶ Id τ a b) (r : a ~ b ∈ₚ A)
    (hx : Δ ∣ Ψ ⊢ x ⇘ refl ∶ Id τ a b) (hy : Δ ∣ Ψ ⊢ y ⇘ refl ∶ Id τ a b) :
    x ~ y ∈ₚ ValRel Δ Ψ (Id τ a b) (Single refl (a ~ b ∈ₚ A)) :=
  ⟨_, _, hx, hy, h, .inl ⟨.refl, .refl, rfl, rfl, r⟩⟩

public theorem ValidIn.j {W : World Ψ} (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (hτ : Δ ∣ Γ ⊢ τ ∶ 𝓤 q)
    (ha : Δ ∣ Γ ⊢ a ∶ τ)
    (hC : Δ ∣ Γ ∷ τ ∷ Id ⇡ τ ⇡ a # 0 ⊢ C ∶ 𝓤 ℓ)
    (hd : Δ ∣ Γ ⊢ d₁ ≡ d₂ ∶ C [/ a , refl ]) (hp : Δ ∣ Γ ⊢ p₁ ≡ p₂ ∶ Id τ a b)
    (vC : Δ ∣ Γ ∷ τ ∷ Id ⇡ τ ⇡ a # 0 ⊨[W] C ≡ C ∶ 𝓤 ℓ) (vd : Δ ∣ Γ ⊨[W] d₁ ≡ d₂ ∶ C [/ a , refl ])
    (vp : Δ ∣ Γ ⊨[W] p₁ ≡ p₂ ∶ Id τ a b) : Δ ∣ Γ ⊨[W] J d₁ p₁ ≡ J d₂ p₂ ∶ C [/ b , p₁ ] :=
  fun σ₁ σ₂ hσ => by
    obtain ⟨_, _, e, r⟩ := vp _ _ hσ
    obtain ⟨_, _, e', r'⟩ := vp.refl_left _ _ hσ
    obtain rfl := e.left_eq e'
    have hs := e.escape
    obtain ⟨A, dτ, ra, rb, rfl⟩ := e.id_inv
    have E : ∀ {u v x y}, u ~ v ∈ₚ A →
        x ~ y ∈ₚ ValRel Δ Ψ (Id (τ.subst σ₁) (a.subst σ₁) u) (Single refl (a.subst σ₁ ~ u ∈ₚ A)) →
        ∃ R, Δ ⊨[W] C.subst ((σ₁.extend u).extend x) ∼ C.subst ((σ₂.extend v).extend y) ∈[ℓ] R :=
      fun r m => vC.types ((hσ.cons dτ r).cons (by simpa using dτ.id ra r) m)
    obtain ⟨_, D₀⟩ := E rb r'
    obtain ⟨_, D⟩ := E rb r
    obtain rfl := D₀.left_eq D
    refine ⟨_, _, by simpa using D₀, ?_⟩
    have c₁ := hC.subst hσ.left.lift.lift
    have c₂ := hC.subst hσ.right.lift.lift
    have t₁ := (hd.subst hσ.left).wf_left
    have t₂ := (hd.subst hσ.right).wf_right
    obtain ⟨_, _, hx, hy, tr, n⟩ := r
    have b₁ := Reduces.j (by simpa using c₁) (by simpa using t₁) hx
    have b₂ := Reduces.j (by simpa using c₂) (by simpa using t₂) (hy.conv hs)
    simp at b₁ b₂
    rcases n with ⟨-, -, rfl, rfl, ab⟩ | ⟨nx, ny⟩
    · have hr := DefEq.refl (dτ.escape.wf_left) (dτ.saturated.escape ra).wf_left
      have raa := PER.refl_left _ ra
      obtain ⟨_, D₁⟩ := E (PER.trans _ (PER.symm _ ab) ra) (ValRel.refl_rel tr ab hx (.rfl tr))
      obtain ⟨_, D₂⟩ := E ra (ValRel.refl_rel hr raa (.rfl hr) (.rfl hr))
      obtain rfl := D₀.left_eq D₁
      obtain rfl := D₁.right_eq D₂
      obtain ⟨_, _, e, z⟩ := vd _ _ hσ
      obtain rfl := D₂.left_eq (by simpa using e)
      have g₁ := DefEq.jβ (hτ.subst hσ.left) (ha.subst hσ.left) (by simpa using c₁)
        (by simpa using t₁)
      have g₂ := DefEq.jβ (hτ.subst hσ.right) (ha.subst hσ.right) (by simpa using c₂)
        (by simpa using t₂)
      simp at g₁ g₂
      exact D.elim_expand b₁ b₂ (D₂.elim_expand (.step g₁ (.jRefl _)) (.step g₂ (.jRefl _)) z)
    · exact D.neutral_expand b₁ b₂ (by simpa using hσ.congr hΔ hΓ (.j hC hd hp)) nx.j ny.j

attribute [local simp] Tm.subst_lift_subst1 Tm.subst_lift_subst2

public theorem Sig.Sound.index_world (h : Sig.Sound Δ Ψ S c) :
    Δ ⊨[Sig.world Δ Ψ S] Δ[c].indexTy ∼ Δ[c].indexTy ∈[Δ[c].level] Sig.index Δ Ψ S c :=
  (Sig.above_world Δ Ψ S c).decode h.index_stage

public theorem Sig.Sound.index_rel (h : Sig.Sound Δ Ψ S c)
    (v : Δ ∣ Γ ⊨[Sig.world Δ Ψ S] j ≡ j' ∶ Δ[c].indexTy) (hσ : Δ ⊨[Sig.world Δ Ψ S] σ₁ ≡ σ₂ ∶ Γ) :
    j.subst σ₁ ~ j'.subst σ₂ ∈ₚ Sig.index Δ Ψ S c := by
  obtain ⟨_, _, d, r⟩ := v _ _ hσ
  obtain rfl := h.index_world.left_eq (by simpa using d)
  exact r

public theorem ValidIn.mu (h : Sig.Sound Δ Ψ S c)
    (v : Δ ∣ Γ ⊨[Sig.world Δ Ψ S] a₁ ≡ a₂ ∶ Δ[c].indexTy) :
    Δ ∣ Γ ⊨[Sig.world Δ Ψ S] μ c a₁ ≡ μ c a₂ ∶ 𝓤 Δ[c].level :=
  .of_type fun _ _ hσ => ⟨_, h.mu (h.index_rel v hσ)⟩

public theorem Sig.Sound.val_rel (h : Sig.Sound Δ Ψ S c)
    (vj : Δ ∣ Γ ⊨[Sig.world Δ Ψ S] j ≡ j ∶ Δ[c].indexTy)
    (v : Δ ∣ Γ ⊨[Sig.world Δ Ψ S] t ≡ t' ∶ μ c j) (hσ : Δ ⊨[Sig.world Δ Ψ S] σ₁ ≡ σ₂ ∶ Γ) :
    t.subst σ₁ ~ t'.subst σ₂ ∈ₚ Sig.val Δ Ψ S c (j.subst σ₁) := by
  obtain ⟨_, _, d, r⟩ := v _ _ hσ
  obtain rfl := (h.mu (h.index_rel vj hσ)).left_eq d
  exact r

public theorem ValidIn.ctor {j : Tm s n} (h : Sig.Sound Δ Ψ S c) (k : Fin Δ[c].arity)
    (vj : Δ ∣ Γ ⊨[Sig.world Δ Ψ S] j ≡ j ∶ Δ[c].indexTy)
    (v : Δ ∣ Γ ⊨[Sig.world Δ Ψ S] t ≡ t' ∶ Δ[c].body k [/ ƛ (μ c # 0) , j ]) :
    Δ ∣ Γ ⊨[Sig.world Δ Ψ S] Tm.ctor c k t ≡ Tm.ctor c k t' ∶ μ c j := fun σ₁ σ₂ hσ => by
  have r := h.index_rel vj hσ
  obtain ⟨_, _, d, x⟩ := v _ _ hσ
  simp [Tm.subst2_subst] at d
  exact ⟨_, _, h.mu r, h.val_ctor k r ⟨_, _, d, x⟩⟩

theorem Sig.Sound.env₂ (h : Sig.Sound Δ Ψ S c) (hσ : Δ ⊨[Sig.world Δ Ψ S] σ₁ ≡ σ₂ ∶ Γ)
    (r : i ~ i' ∈ₚ Sig.index Δ Ψ S c) (m : x ~ y ∈ₚ Sig.val Δ Ψ S c i) :
    Δ ⊨[Sig.world Δ Ψ S] (σ₁.extend i).extend x ≡ (σ₂.extend i').extend y ∶ Γ ∷ Δ[c].indexTy ∷ μ c # 0 :=
  (hσ.cons (by simpa using h.index_world) r).cons (by simpa using h.mu r) m

public theorem Sig.method_arg_typed (hΔ : ⊢ Δ) (c : Fin _) (k : Fin Δ[c].arity)
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ) :
    Δ ∣ Γ ∷ Δ[c].indexTy ⊢ Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ] ∶ 𝓤 (max Δ[c].level ℓ) :=
  Sig.body_inst_typed hΔ c k
    (by simpa [Tm.weaken, Tm.rename_eq_subst] using
      (Sig.total_fam hΔ c hP).weaken (υ := Δ[c].indexTy))
    (le_max_left _ _) (by simpa using DefEq.var (.here (Γ := Γ) (τ := Δ[c].indexTy)))

theorem Sig.Sound.elimData {Δ : Sig s} {e : Bool → Fin Δ[c].arity → Tm s (n + 2)}
    {σ : Bool → Subst n m s} (h : Sig.Sound Δ Ψ S c) (hΓ : Δ ⊢ Γ)
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ a k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ e false k ≡ e a k ∶ Δ[c].methodTy k P)
    (vP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊨[Sig.world Δ Ψ S] P ≡ P ∶ 𝓤 ℓ)
    (ve : ∀ a k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊨[Sig.world Δ Ψ S] e false k ≡ e a k ∶ Δ[c].methodTy k P)
    (hσ : ∀ a, Δ ⊨[Sig.world Δ Ψ S] σ false ≡ σ a ∶ Γ) :
    Sig.ElimData Δ Ψ S c (P.subst (σ false).lift.lift) ℓ fun a k =>
      (e a k).subst (σ a).lift.lift := by
  have hI := Sig.indexTy_typed h.wf c Γ
  have C := fun a => ((hσ a).defEq hΓ).lift hI
  have hP' : ∀ a, Δ ∣ Ψ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P.subst (σ false).lift.lift ≡ P.subst (σ a).lift.lift ∶ 𝓤 ℓ :=
    fun a => by simpa using ((C a).lift (.family_typed Γ c)).congr .u hP
  have hr : ∀ a {i i' x y}, i ~ i' ∈ₚ Sig.index Δ Ψ S c → x ~ y ∈ₚ Sig.val Δ Ψ S c i →
      ∃ R, Δ ⊨[Sig.world Δ Ψ S] P.subst (σ false).lift.lift [/ i , x ] ∼ P.subst (σ a).lift.lift [/ i' , y ] ∈[ℓ] R :=
    fun a _ _ _ _ r m => by simpa using vP.types (h.env₂ (hσ a) r m)
  have E : ∀ a k,
      Δ ∣ Ψ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total (P.subst (σ false).lift.lift)) , # 0 ]) ⊢ (e false k).subst (σ false).lift.lift ≡ (e a k).subst (σ a).lift.lift ∶ Δ[c].methodTy k (P.subst (σ false).lift.lift) := by
    intro a k
    simpa [Tm.subst2_subst] using ((C a).lift (Sig.method_arg_typed h.wf c k hP)).congr₂
      (Sig.methodTy_typed h.wf c k hP) (he a k)
  have V : ∀ a k {i i' u v R}, i ~ i' ∈ₚ Sig.index Δ Ψ S c →
      (∃ ℓ' T, Δ ⊨[Sig.world Δ Ψ S] Δ[c].body k [/ Δ[c].total (P.subst (σ false).lift.lift) , i ] ∼ T ∈[ℓ'] R) →
      u ~ v ∈ₚ R → ∃ ℓ' R',
        (Δ ⊨[Sig.world Δ Ψ S] Δ[c].methodTy k (P.subst (σ false).lift.lift) [/ i , u ] ∼ Δ[c].methodTy k (P.subst (σ a).lift.lift) [/ i' , v ] ∈[ℓ'] R') ∧
        (e false k).subst (σ false).lift.lift [/ i , u ] ~ (e a k).subst (σ a).lift.lift [/ i' , v ] ∈ₚ R' := by
    intro a k i i' u v R r ⟨_, _, d⟩ m
    obtain ⟨_, D⟩ := h.bodyVal_total (hP' a) (hr a) k r
    obtain rfl := d.left_eq D
    have hE := ((hσ a).cons (τ := Δ[c].indexTy) (by simpa using h.index_world) r).cons
      (a₁ := u) (a₂ := v)
      (τ := Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) (by simpa [Tm.subst2_subst] using D) m
    obtain ⟨_, _, dM, x⟩ := ve a k _ _ hE
    exact ⟨_, _, by simpa [← Decl.methodTy_subst] using dM, by simpa using x⟩
  refine ⟨⟨h, hP' false, hr false⟩, fun a b k => (E a k).symm.trans (E b k), ?_⟩
  intro a b k i i' u v R r d m
  obtain ⟨_, _, d₀, -⟩ := V false k r ⟨_, _, d⟩ m
  obtain ⟨_, _, d₁, x₁⟩ := V a k (PER.refl_left _ r) ⟨_, _, d⟩ (PER.refl_left _ m)
  obtain ⟨_, _, d₂, x₂⟩ := V b k r ⟨_, _, d⟩ m
  obtain rfl := d₀.left_eq d₁
  obtain rfl := d₀.left_eq d₂
  exact ⟨_, _, d₀, PER.trans _ (PER.symm _ x₁) x₂⟩

public theorem ValidIn.elim (h : Sig.Sound Δ Ψ S c)
    (hΓ : Δ ⊢ Γ) (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ e₁ k ≡ e₂ k ∶ Δ[c].methodTy k P)
    (vP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊨[Sig.world Δ Ψ S] P ≡ P ∶ 𝓤 ℓ)
    (ve : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊨[Sig.world Δ Ψ S] e₁ k ≡ e₂ k ∶ Δ[c].methodTy k P)
    (vj : Δ ∣ Γ ⊨[Sig.world Δ Ψ S] j₁ ≡ j₂ ∶ Δ[c].indexTy)
    (vt : Δ ∣ Γ ⊨[Sig.world Δ Ψ S] t₁ ≡ t₂ ∶ μ c j₁) :
    Δ ∣ Γ ⊨[Sig.world Δ Ψ S] Tm.elim c Δ[c].arity e₁ j₁ t₁ ≡ Tm.elim c Δ[c].arity e₂ j₂ t₂ ∶ P [/ j₁ , t₁ ] :=
  fun σ₁ σ₂ hσ => by
    have r := h.index_rel vj hσ
    have r' := h.index_rel vj.refl_left hσ
    have m := h.val_rel vj.refl_left vt hσ
    have m' := h.val_rel vj.refl_left vt.refl_left hσ
    have D := h.elimData (e := fun a => cond a e₂ e₁) (σ := fun a => cond a σ₂ σ₁) hΓ hP
      (fun a k => by cases a <;> first | exact (he k).wf_left | exact he k) vP
      (fun a k => by cases a <;> first | exact (ve k).refl_left | exact ve k)
      (fun a => by cases a <;> first | exact hσ.refl_left | exact hσ)
    obtain ⟨_, d⟩ := D.motive_rel r m
    obtain ⟨_, d'⟩ := vP.types (h.env₂ hσ r' m')
    have z := D.induction false true r m
    rw [d.per_eq] at z
    obtain rfl := d.left_eq (by simpa using d')
    exact ⟨_, _, by simpa using d', by simpa using z⟩

public theorem ValidIn.elimη {j : Tm s n} (h : Sig.Sound Δ Ψ S c)
    (v : Δ ∣ Γ ⊨[Sig.world Δ Ψ S] t ≡ t ∶ μ c j) :
    Δ ∣ Γ ⊨[Sig.world Δ Ψ S] Tm.elim c Δ[c].arity Δ[c].etaMethods j t ≡ t ∶ μ c j := fun σ₁ σ₂ hσ => by
  obtain ⟨_, _, d, x⟩ := v _ _ hσ
  obtain ⟨_, _, entry, r, -⟩ := Decode.mu_inv d
  cases (Sig.world_apply Δ Ψ h.mem).symm.trans entry
  obtain rfl := (h.mu r).left_eq d
  exact ⟨_, _, d, by simpa using h.eta_rel r x⟩

public theorem ValidIn.ctorβ {j : Tm s n} (k : Fin Δ[c].arity)
    (h : Δ ∣ Γ ⊢ Tm.elim c Δ[c].arity e j (Tm.ctor c k u) ≡ e k [/ j , Δ[c].map k e j u ] ∶ P [/ j , Tm.ctor c k u ])
    (v : Δ ∣ Γ ⊨[W] Tm.elim c Δ[c].arity e j (Tm.ctor c k u) ≡ Tm.elim c Δ[c].arity e j (Tm.ctor c k u) ∶ P [/ j , Tm.ctor c k u ]) :
    Δ ∣ Γ ⊨[W] Tm.elim c Δ[c].arity e j (Tm.ctor c k u) ≡ e k [/ j , Δ[c].map k e j u ] ∶ P [/ j , Tm.ctor c k u ] :=
  .unstep h (fun σ => by
    simpa [Tm.subst2_subst, Sig.elimArg_eq] using
      HeadStep.elimCtor (Δ := Δ) (c := c) (c₂ := c) k
        (fun i => (e i).subst σ.lift.lift) (j.subst σ) (u.subst σ)) v

theorem ValidIn.cumul (v : Δ ∣ Γ ⊨[W] τ₁ ≡ τ₂ ∶ 𝓤 ℓ) (hl : ℓ ≤ ℓ') : Δ ∣ Γ ⊨[W] τ₁ ≡ τ₂ ∶ 𝓤 ℓ' :=
  .of_type fun _ _ hσ => (v.types hσ).imp fun _ d => d.cumul hl

theorem ValidIn.star : Δ ∣ Γ ⊨[W] ⋆ ≡ ⋆ ∶ ⊤̶ := fun _ _ _ =>
  ⟨_, _, Decode.top Δ W, ⟨_, .rfl .star, .inl rfl⟩, _, .rfl .star, .inl rfl⟩

theorem DefEq.subst1_type (hΓ : Δ ⊢ Γ) (hτ : Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ) (hυ : Δ ∣ Γ ∷ τ ⊢ υ ∶ 𝓤 ℓ')
    (ha : Δ ∣ Γ ⊢ a₁ ≡ a₂ ∶ τ) : Δ ∣ Γ ⊢ υ [/ a₁ ] ≡ υ [/ a₂ ] ∶ 𝓤 ℓ' :=
  DefEq.subst_congr (hΓ.cons hτ) .u hυ (.single ha.wf_left) (.single ha.wf_right) fun hx => by
    rcases hx.inv rfl with ⟨rfl, rfl⟩ | ⟨_, _, rfl, rfl, hy⟩
    · simpa using ha
    · simpa using DefEq.var hy

theorem DefEq.valid_prefix {Δ : Sig s} (hΔ : ⊢ Δ) (hk : k ≤ s)
    (sound : ∀ c : Fin k, Sig.Sound Δ Ψ S (c.castLE hk)) (e : Δ₀ = Δ.prefix hk)
    (h : Δ₀ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ) (hΓ : Δ ⊢ Ctx.embed hk Γ) :
    Δ ∣ Ctx.embed hk Γ ⊨[Sig.world Δ Ψ S] t₁.embed hk ≡ t₂.embed hk ∶ τ.embed hk := by
  induction h with
  | symm _ ih => exact (ih e hΓ).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ e hΓ).trans (ih₂ e hΓ)
  | conv _ _ ih ihτ => exact (ih e hΓ).conv (ihτ e hΓ)
  | cumul _ hl ih => exact (ih e hΓ).cumul hl
  | var hx => exact fun _ _ hσ => hσ _ _ (hx.embed hk)
  | u => exact .of_type fun _ _ _ => ⟨_, Decode.univ Δ _ _⟩
  | top => exact .of_type fun _ _ _ => ⟨_, Decode.top Δ _⟩
  | star => exact .star
  | topElim hC hd _ ihC ihd iht =>
    subst e
    have hC := hC.embed hk
    have hd := hd.embed hk
    have vC := ihC rfl (by simpa using hΓ.cons .top)
    have vd := ihd rfl hΓ
    simp [-Sig.prefix] at hC hd vC vd ⊢
    exact .topElim hC hd vC vd (iht rfl hΓ)
  | topβ hC hd _ ihd =>
    subst e
    exact .step ((DefEq.topβ hC hd).embed hk) (fun _ => .topElimStar _) (ihd rfl hΓ)
  | topη _ ih => exact .topη (ih e hΓ)
  | pi hτ hυ ihτ ihυ =>
    subst e
    exact .pi hΔ hΓ ((DefEq.pi hτ hυ).embed hk) (ihτ rfl hΓ)
      (by simpa [-Sig.prefix] using ihυ rfl (by simpa using hΓ.cons (hτ.embed hk).wf_left))
  | sigma hτ hυ ihτ ihυ =>
    subst e
    exact .sigma hΔ hΓ ((DefEq.sigma hτ hυ).embed hk) (ihτ rfl hΓ)
      (by simpa [-Sig.prefix] using ihυ rfl (by simpa using hΓ.cons (hτ.embed hk).wf_left))
  | lam hυ hτ ht ihυ ihτ iht =>
    subst e
    have hΓ' := hΓ.cons (hτ.embed hk)
    have ht' := ht.embed hk
    have vυ := ihυ rfl (by simpa using hΓ')
    have vt := iht rfl (by simpa using hΓ')
    simp [-Sig.prefix] at ht' vυ vt
    exact .lam hΔ hΓ ((DefEq.lam hυ hτ ht).embed hk) ht'
      (.pi hΔ hΓ ((DefEq.pi hτ hυ).embed hk) (ihτ rfl hΓ) vυ) vt (ihτ rfl hΓ)
  | app _ _ iht ihm => simpa [-Sig.prefix] using (iht e hΓ).app (ihm e hΓ)
  | lamβ ht hm iht ihm =>
    subst e
    have ⟨_, hτ⟩ := (hm.embed hk).type_wf hΔ hΓ
    have h := (DefEq.lamβ ht hm).embed hk
    have vt := iht rfl (by simpa using hΓ.cons hτ)
    simp [-Sig.prefix] at h vt ⊢
    exact .lamβ h vt (ihm rfl hΓ)
  | lamη h ih =>
    subst e
    simpa [-Sig.prefix] using ValidIn.lamη hΔ hΓ (h.embed hk) (ih rfl hΓ)
  | pair hτ hυ ha hb ihτ ihυ iha ihb =>
    subst e
    have hΓ' := hΓ.cons (hτ.embed hk)
    have hυ' := hυ.embed hk
    have hb' := hb.embed hk
    have vυ := ihυ rfl (by simpa using hΓ')
    have vb := ihb rfl hΓ
    simp [-Sig.prefix] at hυ' hb' vυ vb
    exact .pair hΔ hΓ ((DefEq.pair hτ hυ ha hb).embed hk) (ha.embed hk) hb'
      (DefEq.subst1_type hΓ (hτ.embed hk) hυ' (ha.embed hk))
      (.sigma hΔ hΓ ((DefEq.sigma hτ hυ).embed hk) (ihτ rfl hΓ) vυ) (iha rfl hΓ) vb
  | fst _ ih => exact (ih e hΓ).fst
  | snd _ ih => simpa [-Sig.prefix] using (ih e hΓ).snd
  | fstβ ha hb iha _ =>
    subst e
    exact .step ((DefEq.fstβ ha hb).embed hk) (fun _ => .fstPair _ _) (iha rfl hΓ)
  | sndβ ha hb _ ihb =>
    subst e
    exact .step ((DefEq.sndβ ha hb).embed hk) (fun _ => .sndPair _ _) (ihb rfl hΓ)
  | pairη h ih =>
    subst e
    exact .pairη hΔ hΓ (h.embed hk) (ih rfl hΓ)
  | id _ _ _ ihτ iha ihb => exact .id (ihτ e hΓ) (iha e hΓ) (ihb e hΓ)
  | «refl» hτ ha ihτ iha =>
    subst e
    exact .refl ((DefEq.refl hτ ha).embed hk) (ihτ rfl hΓ) (iha rfl hΓ)
  | j hC hd hp ihC ihd ihp =>
    subst e
    have ⟨_, hI⟩ := (hp.embed hk).type_wf hΔ hΓ
    have ⟨⟨_, hτ⟩, ha, _⟩ := (hI.inversion hΔ).1
    have hC := hC.embed hk
    have hd := hd.embed hk
    have vC := ihC rfl (by simpa using (hΓ.cons hτ).cons (.id hτ.weaken ha.weaken (.var .here)))
    have vd := ihd rfl hΓ
    simp [-Sig.prefix] at hC hd vC vd ⊢
    exact .j hΔ hΓ hτ ha hC hd (by simpa [-Sig.prefix] using hp.embed hk) vC vd (ihp rfl hΓ)
  | jβ hτ ha hC hd _ _ _ ihd =>
    subst e
    exact .step ((DefEq.jβ hτ ha hC hd).embed hk) (fun _ => .jRefl _) (ihd rfl hΓ)
  | mu _ ih =>
    subst e
    simpa [-Sig.prefix] using ValidIn.mu (sound _) (by simpa [-Sig.prefix] using ih rfl hΓ)
  | ctor _ _ ihj iht =>
    subst e
    simpa [-Sig.prefix] using ValidIn.ctor (sound _) _
      (by simpa [-Sig.prefix] using ihj rfl hΓ) (by simpa [-Sig.prefix] using iht rfl hΓ)
  | elim hP he _ _ ihP ihe ihj iht =>
    subst e
    have hP := hP.embed hk
    have he := fun k => (he k).embed hk
    have vP := ihP rfl
    have ve := fun k => ihe k rfl
    have vj := ihj rfl hΓ
    have vt := iht rfl hΓ
    simp [-Sig.prefix] at hP he vP ve vj vt ⊢
    exact .elim (sound _) hΓ hP he
      (vP ((hΓ.cons (Sig.indexTy_typed hΔ _ _)).cons (.family_typed _ _)))
      (fun k => ve k ((hΓ.cons (Sig.indexTy_typed hΔ _ _)).cons (Sig.method_arg_typed hΔ _ k hP)))
      vj vt
  | @ctorβ _ _ _ _ _ _ _ c k _ hP he hj hu ihP ihe ihj ihu =>
    subst e
    have h := (DefEq.ctorβ hP he hj hu).embed hk
    have hP := hP.embed hk
    have he := fun k => (he k).embed hk
    have vP := ihP rfl
    have ve := fun k => ihe k rfl
    have vj := ihj rfl hΓ
    have vu := ihu rfl hΓ
    simp [-Sig.prefix] at h hP he vP ve vj vu ⊢
    exact .ctorβ (c := c.castLE hk) k h (.elim (sound c) hΓ hP he
      (vP ((hΓ.cons (Sig.indexTy_typed hΔ _ _)).cons (.family_typed _ _)))
      (fun k => ve k ((hΓ.cons (Sig.indexTy_typed hΔ _ _)).cons (Sig.method_arg_typed hΔ _ k hP)))
      vj (.ctor (sound c) k vj vu))
  | elimη _ ih =>
    subst e
    have v := ih rfl hΓ
    simp [-Sig.prefix] at v ⊢
    exact .elimη (sound _) v

theorem Positive.valid {Δ : Sig s} (hΔ : ⊢ Δ) (hk : k ≤ s)
    (sound : ∀ c : Fin k, Sig.Sound Δ Ψ S (c.castLE hk)) (h : Δ.prefix hk ∣ Γ ⊢[p, I, ℓ] B)
    (hΓ : Δ ⊢ Ctx.embed hk Γ) :
    PositiveIn Δ (Sig.world Δ Ψ S) (I.embed hk) ℓ (Ctx.embed hk Γ) p (B.embed hk) := by
  induction h with
  | leaf hA =>
    simpa using PositiveIn.leaf (hA.embed hk) (DefEq.valid_prefix hΔ hk sound rfl hA hΓ)
  | family ha =>
    simpa using PositiveIn.family (by simpa using ha.embed hk)
      (by simpa using DefEq.valid_prefix hΔ hk sound rfl ha hΓ)
  | pi hA _ ih =>
    simpa using PositiveIn.pi (hA.embed hk) (DefEq.valid_prefix hΔ hk sound rfl hA hΓ)
      (by simpa using ih (by simpa using hΓ.cons (hA.embed hk)))
  | sigma hA _ ih =>
    simpa using PositiveIn.sigma (hA.embed hk) (DefEq.valid_prefix hΔ hk sound rfl hA hΓ)
      (by simpa using ih (by simpa using hΓ.cons (hA.embed hk)))
  | arr _ _ ih₁ ih₂ => simpa using PositiveIn.arr (ih₁ hΓ) (ih₂ hΓ)
  | prod _ _ ih₁ ih₂ => simpa using PositiveIn.prod (ih₁ hΓ) (ih₂ hΓ)

public theorem Sig.sound {Δ : Sig s} (hΔ : ⊢ Δ) (hΨ : Δ ⊢ Ψ) (c : Fin s) (S : Set (Fin s))
    (hc : c ∈ S)
    (hS : ∀ m < c, m ∈ S) : Sig.Sound Δ Ψ S c := by
  have hk := Nat.le_of_lt c.isLt
  have sound : ∀ m : Fin c.val, Sig.Sound Δ Ψ (Sig.below Δ c S ∪ {m | m < c}) (m.castLE hk) :=
    fun m => Sig.sound hΔ hΨ _ _ (.inr m.isLt) fun _ hn => .inr (hn.trans m.isLt)
  have wf := WfSig.entry_wf hΔ c
  have hI := Sig.index_typed hΔ c
  refine ⟨hΔ, hΨ, hc, hS, ?_, fun k => ?_⟩
  · have v := (DefEq.valid_prefix hΔ hk sound rfl wf.index (by simpa using .nil)).types
      (σ₁ := Subst.nil) (σ₂ := Subst.nil) (by simpa using Models.nil)
    rw [← Decl.index_subst _ Subst.nil]
    simpa [Sig.decl, Sig.prior] using v
  · have h := Positive.valid hΔ hk sound (Sig.body_positive hΔ c k) (by
      simpa using WfCtx.cons .nil (by simpa using wf.index.embed hk))
    simp [-Sig.prefix] at h
    exact Sig.decl_body_zero Δ c k ▸ h
termination_by c.val
decreasing_by exact m.isLt

theorem Ctx.embed_rfl (Γ : Ctx s n) : Ctx.embed le_rfl Γ = Γ := funext fun _ => Tm.embed_rfl _

public theorem DefEq.valid (hΔ : ⊢ Δ) (hΨ : Δ ⊢ Ψ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ) :
    Δ ∣ Γ ⊨[Sig.world Δ Ψ Set.univ] t₁ ≡ t₂ ∶ τ := by
  have v := DefEq.valid_prefix hΔ le_rfl (S := Set.univ)
    (fun c => Sig.sound hΔ hΨ c _ trivial fun _ _ => trivial) rfl h
    (by simpa [Ctx.embed_rfl] using hΓ)
  simpa [Ctx.embed_rfl] using v

public theorem Models.neutral (hΔ : ⊢ Δ) (hΨ : Δ ⊢ Ψ) (hΓ : Δ ⊢ Γ)
    (hσ : Subst.WellTyped Δ σ Γ Ψ) (hn : ∀ x, (σ x).Neutral) :
    Δ ⊨[Sig.world Δ Ψ Set.univ] σ ≡ σ ∶ Γ := by
  induction hΓ with
  | nil => exact .nil
  | cons hΓ hτ ih =>
    have m := ih hσ.tail fun x => hn x.succ
    obtain ⟨_, d⟩ := (DefEq.valid hΔ hΨ hΓ hτ).types m
    exact Subst.extend_tail σ ▸ m.cons d (d.saturated.neutral hσ.head (hn 0) (hn 0))

public theorem DefEq.valid_id (hΔ : ⊢ Δ) (hΨ : Δ ⊢ Ψ) (h : Δ ∣ Ψ ⊢ t₁ ≡ t₂ ∶ τ) :
    ∃ ℓ R, (Δ ⊨[Sig.world Δ Ψ Set.univ] τ ∼ τ ∈[ℓ] R) ∧ t₁ ~ t₂ ∈ₚ R := by
  simpa using DefEq.valid hΔ hΨ hΨ h Subst.id Subst.id (.neutral hΔ hΨ hΨ .id .var)

end WeakHeadNormalization
