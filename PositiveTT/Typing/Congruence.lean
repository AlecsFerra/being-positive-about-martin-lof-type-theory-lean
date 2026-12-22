module

public import PositiveTT.Typing.Substitution
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

theorem Tm.subst_lift_tail (t : Tm s (k + 1)) (τ : Subst (k + 1) m s) :
    t.subst τ.tail.lift [/ τ 0 ] = t.subst τ := by
  rw [Tm.subst_lift_subst1, Subst.extend_tail]

theorem DefEq.subst_congr_core (hΞ : Δ ⊢ Ξ) (hT : Δ ∣ Ξ ⊢ T ∶ 𝓤 q) (ht : Δ ∣ Ξ ⊢ t ∶ T)
    (h₀ : Subst.WellTyped Δ τ₀ Ξ Ψ) (h₁ : Subst.WellTyped Δ τ₁ Ξ Ψ)
    (h : ∀ {x K}, Ξ ∋ x ∶ K → Δ ∣ Ψ ⊢ τ₀ x ≡ τ₁ x ∶ K.subst τ₀)
    (hTc : Δ ∣ Ψ ⊢ T.subst τ₁ ≡ T.subst τ₀ ∶ 𝓤 q) :
    Δ ∣ Ψ ⊢ t.subst τ₀ ≡ t.subst τ₁ ∶ T.subst τ₀ := by
  induction hΞ generalizing Ψ q with
  | nil =>
    have e : τ₁ = τ₀ := funext fun x => x.elim0
    subst e
    exact DefEq.subst ht h₀
  | cons hΞ hK ih =>
    have h' : ∀ {x K}, _ ∋ x ∶ K → Δ ∣ Ψ ⊢ τ₀.tail x ≡ τ₁.tail x ∶ K.subst τ₀.tail :=
      fun hx => by simpa [Tm.weaken_subst_tail] using h hx.there
    have hP := ih (DefEq.u (ℓ := max _ q)) (DefEq.pi hK hT) h₀.tail h₁.tail h'
      (by simpa using DefEq.u)
    have hΛ := ih (DefEq.pi hK hT) (DefEq.lam hT hK ht) h₀.tail h₁.tail h' hP.symm
    have happ := DefEq.app hΛ (by simpa [Tm.weaken_subst_tail] using h LookupCtx.here)
    have hβ₀ := DefEq.lamβ (DefEq.subst ht h₀.tail.lift) h₀.head
    have hβ₁ := DefEq.lamβ (DefEq.subst ht h₁.tail.lift) h₁.head
    simp [Tm.subst_lift_tail] at happ hβ₀ hβ₁
    exact hβ₀.symm.trans (happ.trans (hβ₁.conv hTc))

public theorem DefEq.subst_congr (hΞ : Δ ⊢ Ξ) (hT : Δ ∣ Ξ ⊢ T ∶ 𝓤 q) (ht : Δ ∣ Ξ ⊢ t ∶ T)
    (h₀ : Subst.WellTyped Δ τ₀ Ξ Ψ) (h₁ : Subst.WellTyped Δ τ₁ Ξ Ψ)
    (h : ∀ {x K}, Ξ ∋ x ∶ K → Δ ∣ Ψ ⊢ τ₀ x ≡ τ₁ x ∶ K.subst τ₀) :
    Δ ∣ Ψ ⊢ t.subst τ₀ ≡ t.subst τ₁ ∶ T.subst τ₀ :=
  DefEq.subst_congr_core hΞ hT ht h₀ h₁ h
    (DefEq.subst_congr_core hΞ DefEq.u hT h₀ h₁ h (by simpa using DefEq.u)).symm

public structure DefEqSubst (Δ : Sig s) (Γ : Ctx s n) (ρ ρ' : Subst n m s) (Ψ : Ctx s m) :
    Prop where
  ctx : Δ ⊢ Γ
  left : Subst.WellTyped Δ ρ Γ Ψ
  right : Subst.WellTyped Δ ρ' Γ Ψ
  conv : ∀ {x K}, Γ ∋ x ∶ K → Δ ∣ Ψ ⊢ ρ x ≡ ρ' x ∶ K.subst ρ

notation:40 Δ:41 "∣" Ψ:41 "⊨" ρ:41 "≡" ρ':41 "∶" Γ:41 => DefEqSubst Δ Γ ρ ρ' Ψ

public theorem DefEqSubst.congr (h : Δ ∣ Ψ ⊨ ρ ≡ ρ' ∶ Γ) (hT : Δ ∣ Γ ⊢ T ∶ 𝓤 q)
    (ht : Δ ∣ Γ ⊢ t ∶ T) : Δ ∣ Ψ ⊢ t.subst ρ ≡ t.subst ρ' ∶ T.subst ρ :=
  DefEq.subst_congr h.ctx hT ht h.left h.right h.conv

public theorem DefEqSubst.lift (h : Δ ∣ Ψ ⊨ ρ ≡ ρ' ∶ Γ) (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 q) :
    Δ ∣ Ψ ∷ A.subst ρ ⊨ ρ.lift ≡ ρ'.lift ∶ Γ ∷ A where
  ctx := .cons h.ctx hA
  left := h.left.lift
  right := h.right.lift_conv (.conv (.var .here) (.weaken (h.congr .u hA)))
  conv hx := by
    rcases hx.inv rfl with ⟨rfl, rfl⟩ | ⟨_, _, rfl, rfl, hy⟩
    · simpa using DefEq.var (Δ := Δ) (.here (Γ := Ψ) (τ := A.subst ρ))
    · simpa using DefEq.weaken (υ := A.subst ρ) (h.conv hy)

public theorem DefEqSubst.congr₂ (h : Δ ∣ Ψ ⊨ ρ ≡ ρ' ∶ Γ) (hT : Δ ∣ Γ ⊢ T ∶ 𝓤 q)
    (ht : Δ ∣ Γ ⊢ t ≡ t' ∶ T) : Δ ∣ Ψ ⊢ t.subst ρ ≡ t'.subst ρ' ∶ T.subst ρ :=
  (ht.subst h.left).trans (h.congr hT ht.wf_right)

public theorem DefEqSubst.refl (hΓ : Δ ⊢ Γ) (hρ : Subst.WellTyped Δ ρ Γ Ψ) : Δ ∣ Ψ ⊨ ρ ≡ ρ ∶ Γ :=
  ⟨hΓ, hρ, hρ, fun hx => by simpa using DefEq.subst (.var hx) hρ⟩

public theorem DefEqSubst.extend (h : Δ ∣ Ψ ⊨ ρ ≡ ρ' ∶ Γ) (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 q)
    (hu : Δ ∣ Ψ ⊢ u ≡ v ∶ A.subst ρ) : Δ ∣ Ψ ⊨ ρ.extend u ≡ ρ'.extend v ∶ Γ ∷ A where
  ctx := .cons h.ctx hA
  left := h.left.extend hu.wf_left
  right := h.right.extend (hu.wf_right.conv (h.congr .u hA))
  conv hx := by
    rcases hx.inv rfl with ⟨rfl, rfl⟩ | ⟨_, _, rfl, rfl, hy⟩
    · simpa [Tm.weaken_subst_extend] using hu
    · simpa [Tm.weaken_subst_extend] using h.conv hy

public theorem DefEq.subst1_congr (hT : Δ ∣ Γ ∷ τ ⊢ T ∶ 𝓤 ℓ) (hΓ : Δ ⊢ Γ) (hτ : Δ ∣ Γ ⊢ τ ∶ 𝓤 q)
    (ha : Δ ∣ Γ ⊢ a ≡ a' ∶ τ) : Δ ∣ Γ ⊢ T [/ a ] ≡ T [/ a' ] ∶ 𝓤 ℓ :=
  ((DefEqSubst.refl hΓ .id).extend hτ (by simpa using ha)).congr .u hT

public theorem DefEq.subst2_congr (hT : Δ ∣ Γ ∷ τ ∷ υ ⊢ T ∶ 𝓤 ℓ) (hΓ : Δ ⊢ Γ)
    (hτ : Δ ∣ Γ ⊢ τ ∶ 𝓤 q) (hυ : Δ ∣ Γ ∷ τ ⊢ υ ∶ 𝓤 q') (ha : Δ ∣ Γ ⊢ a ≡ a' ∶ τ)
    (hb : Δ ∣ Γ ⊢ b ≡ b' ∶ υ [/ a ]) : Δ ∣ Γ ⊢ T [/ a , b ] ≡ T [/ a' , b' ] ∶ 𝓤 ℓ :=
  (((DefEqSubst.refl hΓ .id).extend hτ (by simpa using ha)).extend hυ hb).congr .u hT
