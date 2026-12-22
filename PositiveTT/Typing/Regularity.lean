module

public import PositiveTT.Typing.Eliminator
public import PositiveTT.Typing.Embed
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

@[simp, expose]
public def Tm.Inversion (Δ : Sig s) (Γ : Ctx s n) : Tm s n → Prop
| Π̶ τ υ | Σ̶ τ υ => (∃ ℓ, Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ) ∧ ∃ ℓ, Δ ∣ Γ ∷ τ ⊢ υ ∶ 𝓤 ℓ
| Id τ a b => (∃ ℓ, Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ) ∧ (Δ ∣ Γ ⊢ a ∶ τ) ∧ Δ ∣ Γ ⊢ b ∶ τ
| μ c i => Δ ∣ Γ ⊢ i ∶ Δ[c].indexTy
| _ => True

theorem Tm.Inversion.subst {t : Tm s n} (h : t.Inversion Δ Γ) (hσ : Subst.WellTyped Δ σ Γ Ψ)
    (hv : ∀ x, (σ x).Inversion Δ Ψ) : (t.subst σ).Inversion Δ Ψ := by
  cases t with
  | var x => exact hv x
  | pi | sigma => exact ⟨h.1.imp fun _ d => d.subst hσ, h.2.imp fun _ d => d.subst hσ.lift⟩
  | id => exact ⟨h.1.imp fun _ d => d.subst hσ, h.2.1.subst hσ, h.2.2.subst hσ⟩
  | mu => simpa using DefEq.subst h hσ
  | _ => trivial

theorem Tm.Inversion.act (B : Tm s m) (h : t.Inversion Δ Γ) :
    (B.act i θ ⸨ a , b ⸩ t).Inversion Δ Γ := by
  unfold Tm.act
  split <;> first | exact h | (split_ifs <;> first | exact h | trivial)

public theorem DefEq.conv_ctx (h : Δ ∣ Γ ∷ τ₁ ⊢ t ≡ t' ∶ υ) (hτ : Δ ∣ Γ ⊢ τ₁ ≡ τ₂ ∶ 𝓤 ℓ) :
    Δ ∣ Γ ∷ τ₂ ⊢ t ≡ t' ∶ υ := by
  have hσ : Subst.WellTyped Δ Subst.id.lift (Γ ∷ τ₁) (Γ ∷ τ₂) :=
    Subst.WellTyped.id.lift_conv (by simpa using (DefEq.var .here).conv hτ.symm.weaken)
  simpa using h.subst hσ

public theorem DefEq.inversion (hΔ : ⊢ Δ) (h : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ) :
    t₁.Inversion Δ Γ ∧ t₂.Inversion Δ Γ := by
  induction h with
  | symm _ ih => exact (ih hΔ).symm
  | trans _ _ ih₁ ih₂ => exact ⟨(ih₁ hΔ).1, (ih₂ hΔ).2⟩
  | conv _ _ ih | cumul _ _ ih => exact ih hΔ
  | pi hτ hυ | sigma hτ hυ =>
    exact ⟨⟨⟨_, hτ.wf_left⟩, _, hυ.wf_left⟩, ⟨_, hτ.wf_right⟩, _, hυ.wf_right.conv_ctx hτ⟩
  | id hτ ha hb =>
    exact ⟨⟨⟨_, hτ.wf_left⟩, ha.wf_left, hb.wf_left⟩,
      ⟨_, hτ.wf_right⟩, ha.wf_right.conv hτ, hb.wf_right.conv hτ⟩
  | mu hi => exact ⟨hi.wf_left, hi.wf_right⟩
  | lamβ ht hm iht ihm =>
    exact ⟨trivial, (iht hΔ).1.subst (.single hm) fun x => by
      induction x using Fin.cases <;> first | exact (ihm hΔ).1 | trivial⟩
  | topη _ ih | lamη _ ih | pairη _ ih => exact ⟨(ih hΔ).1, trivial⟩
  | topβ _ _ _ ih | fstβ _ _ ih | sndβ _ _ _ ih | jβ _ _ _ _ _ _ _ ih | elimη _ ih =>
    exact ⟨trivial, (ih hΔ).1⟩
  | @ctorβ _ _ _ _ _ _ _ c k e hP he hj hu _ ihe ihj ihu =>
    have hm := Sig.map_typed hΔ c k e hP he hj hu
    exact ⟨trivial, (ihe k hΔ).1.subst (.double hj (by simpa [Tm.subst1] using hm)) fun x => by
      induction x using Fin.cases with
      | zero => exact (ihu hΔ).1.act _
      | succ x => induction x using Fin.cases <;> first | exact (ihj hΔ).1 | trivial⟩
  | _ => exact ⟨trivial, trivial⟩

public theorem LookupCtx.wf (hΓ : Δ ⊢ Γ) (hx : Γ ∋ x ∶ τ) : ∃ ℓ, Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ := by
  induction hΓ with
  | nil => exact nomatch hx
  | cons _ hτ ih =>
    rcases hx.inv rfl with ⟨rfl, rfl⟩ | ⟨_, _, rfl, rfl, hy⟩
    · exact ⟨_, hτ.weaken⟩
    · exact (ih hy).imp fun _ h => h.weaken

public theorem DefEq.type_wf (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ) :
    ∃ ℓ, Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ := by
  induction h with
  | symm _ ih | trans _ _ ih => exact ih hΔ hΓ
  | conv _ hτ => exact ⟨_, hτ.wf_right⟩
  | var hx => exact hx.wf hΓ
  | star | topη => exact ⟨_, .top⟩
  | topElim hC _ ht => exact ⟨_, hC.subst1 ht.wf_left⟩
  | topβ _ _ _ ih | lamη _ ih | fstβ _ _ ih | sndβ _ _ _ ih | pairη _ ih | elimη _ ih =>
    exact ih hΔ hΓ
  | lam hυ hτ => exact ⟨_, .pi hτ hυ⟩
  | app _ hm ih =>
    obtain ⟨_, hT⟩ := ih hΔ hΓ
    exact (hT.inversion hΔ).1.2.imp fun _ h => h.subst1 hm.wf_left
  | lamβ _ hm iht ihm =>
    obtain ⟨_, hτ⟩ := ihm hΔ hΓ
    exact (iht hΔ (.cons hΓ hτ)).imp fun _ h => h.subst1 hm
  | pair hτ hυ => exact ⟨_, .sigma hτ hυ⟩
  | fst _ ih =>
    obtain ⟨_, hT⟩ := ih hΔ hΓ
    exact (hT.inversion hΔ).1.1
  | snd hp ih =>
    obtain ⟨_, hT⟩ := ih hΔ hΓ
    exact (hT.inversion hΔ).1.2.imp fun _ h => h.subst1 (.fst hp.wf_left)
  | «refl» hτ ha => exact ⟨_, .id hτ ha ha⟩
  | j hC _ hp _ _ ih =>
    obtain ⟨_, hI⟩ := ih hΔ hΓ
    exact ⟨_, hC.subst2 (hI.inversion hΔ).1.2.2 (by simpa [Tm.subst1] using hp.wf_left)⟩
  | jβ _ _ _ _ _ _ _ ih => exact ih hΔ hΓ
  | mu => exact ⟨_, .u⟩
  | ctor hj => exact ⟨_, .mu hj⟩
  | elim hP _ hj ht => exact ⟨_, hP.subst2 hj.wf_left (by simpa [Tm.subst1] using ht.wf_left)⟩
  | ctorβ hP _ hj hu => exact ⟨_, hP.subst2 hj (by simpa [Tm.subst1] using DefEq.ctor hj hu)⟩
  | _ => exact ⟨_, .u⟩

public theorem DefEq.type_inversion (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ) :
    τ.Inversion Δ Γ :=
  have ⟨_, hτ⟩ := h.type_wf hΔ hΓ
  (hτ.inversion hΔ).1
