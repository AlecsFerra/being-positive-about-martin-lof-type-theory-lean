module

public import PositiveTT.Typing.Regularity
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

section

set_option hygiene false

notation:40 Δ:41 "∣" Γ:41 "⊢" τ:41 "≼" υ:41 => Cumul Δ Γ τ υ

public inductive Cumul (Δ : Sig s) (Γ : Ctx s n) (τ : Tm s n) : Tm s n → Prop where
  | refl : Δ ∣ Γ ⊢ τ ≼ τ
  | conv : Δ ∣ Γ ⊢ τ ≼ υ₁ → Δ ∣ Γ ⊢ υ₁ ≡ υ₂ ∶ 𝓤 ℓ → Δ ∣ Γ ⊢ τ ≼ υ₂
  | cumul : Δ ∣ Γ ⊢ τ ≼ 𝓤 ℓ₁ → ℓ₁ ≤ ℓ₂ → Δ ∣ Γ ⊢ τ ≼ 𝓤 ℓ₂

end

public theorem DefEq.of_cumul (h : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ) (hτ : Δ ∣ Γ ⊢ τ ≼ υ) :
    Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ υ := by
  induction hτ with
  | «refl» => exact h
  | conv _ e ih => exact ih.conv e
  | cumul _ hl ih => exact ih.cumul hl

public theorem DefEq.cumulative (h : Δ ∣ Γ ⊢ τ ≡ υ ∶ 𝓤 ℓ) : Δ ∣ Γ ⊢ τ ≼ υ :=
  .conv .refl h

theorem Cumul.trans (h₁ : Δ ∣ Γ ⊢ τ₁ ≼ τ₂) (h₂ : Δ ∣ Γ ⊢ τ₂ ≼ τ₃) : Δ ∣ Γ ⊢ τ₁ ≼ τ₃ := by
  induction h₂ with
  | «refl» => exact h₁
  | conv _ e ih => exact ih.conv e
  | cumul _ hl ih => exact ih.cumul hl

theorem Cumul.subst (h : Δ ∣ Γ ⊢ τ ≼ υ) (hσ : Subst.WellTyped Δ σ Γ Ψ) :
    Δ ∣ Ψ ⊢ τ.subst σ ≼ υ.subst σ := by
  induction h with
  | «refl» => exact .refl
  | conv _ e ih => exact ih.conv (e.subst hσ)
  | cumul _ hl ih => exact ih.cumul hl

public theorem Cumul.cases (h : Δ ∣ Γ ⊢ τ ≼ υ) :
    τ = υ ∨ (∃ ℓ, Δ ∣ Γ ⊢ τ ≡ υ ∶ 𝓤 ℓ) ∨ ∃ i ℓ, Δ ∣ Γ ⊢ τ ≡ 𝓤 i ∶ 𝓤 ℓ := by
  induction h with
  | «refl» => exact .inl rfl
  | @conv _ _ q _ e ih =>
    rcases ih with rfl | ⟨ℓ, h⟩ | h
    · exact .inr (.inl ⟨_, e⟩)
    · exact .inr (.inl ⟨max ℓ q, (h.cumul (le_max_left _ _)).trans (e.cumul (le_max_right _ _))⟩)
    · exact .inr (.inr h)
  | cumul _ _ ih =>
    rcases ih with rfl | ⟨_, h⟩ | h
    · exact .inr (.inr ⟨_, _, .u⟩)
    · exact .inr (.inr ⟨_, _, h⟩)
    · exact .inr (.inr h)

public inductive Tm.Rule (Δ : Sig s) (Γ : Ctx s n) : Tm s n → Tm s n → Prop where
  | var : Γ ∋ x ∶ τ → Tm.Rule Δ Γ (# x) τ
  | u : Tm.Rule Δ Γ (𝓤 ℓ) (𝓤 (ℓ + 1))
  | top : Tm.Rule Δ Γ ⊤̶ (𝓤 0)
  | star : Tm.Rule Δ Γ ⋆ ⊤̶
  | topElim : Δ ∣ Γ ∷ ⊤̶ ⊢ C ∶ 𝓤 ℓ → Δ ∣ Γ ⊢ d ∶ C [/ ⋆ ] → Δ ∣ Γ ⊢ t ∶ ⊤̶ →
      Tm.Rule Δ Γ (Tm.topElim d t) (C [/ t ])
  | pi : Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ₁ → Δ ∣ Γ ∷ τ ⊢ υ ∶ 𝓤 ℓ₂ → Tm.Rule Δ Γ (Π̶ τ υ) (𝓤 (max ℓ₁ ℓ₂))
  | lam : Δ ∣ Γ ∷ τ ⊢ υ ∶ 𝓤 ℓ₂ → Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ₁ → Δ ∣ Γ ∷ τ ⊢ t ∶ υ →
      Tm.Rule Δ Γ (ƛ t) (Π̶ τ υ)
  | app : Δ ∣ Γ ⊢ t ∶ Π̶ τ υ → Δ ∣ Γ ⊢ m ∶ τ → Tm.Rule Δ Γ (Tm.app t m) (υ [/ m ])
  | sigma : Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ₁ → Δ ∣ Γ ∷ τ ⊢ υ ∶ 𝓤 ℓ₂ → Tm.Rule Δ Γ (Σ̶ τ υ) (𝓤 (max ℓ₁ ℓ₂))
  | pair : Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ₁ → Δ ∣ Γ ∷ τ ⊢ υ ∶ 𝓤 ℓ₂ → Δ ∣ Γ ⊢ a ∶ τ → Δ ∣ Γ ⊢ b ∶ υ [/ a ] →
      Tm.Rule Δ Γ ⸨ a , b ⸩ (Σ̶ τ υ)
  | fst : Δ ∣ Γ ⊢ p ∶ Σ̶ τ υ → Tm.Rule Δ Γ (pr₁ p) τ
  | snd : Δ ∣ Γ ⊢ p ∶ Σ̶ τ υ → Tm.Rule Δ Γ (pr₂ p) (υ [/ pr₁ p ])
  | id : Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ → Δ ∣ Γ ⊢ a ∶ τ → Δ ∣ Γ ⊢ b ∶ τ → Tm.Rule Δ Γ (Id τ a b) (𝓤 ℓ)
  | refl : Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ → Δ ∣ Γ ⊢ a ∶ τ → Tm.Rule Δ Γ refl (Id τ a a)
  | j : Δ ∣ Γ ∷ τ ∷ Id ⇡ τ ⇡ a # 0 ⊢ C ∶ 𝓤 ℓ → Δ ∣ Γ ⊢ d ∶ C [/ a , refl ] →
      Δ ∣ Γ ⊢ p ∶ Id τ a b → Tm.Rule Δ Γ (J d p) (C [/ b , p ])
  | mu : Δ ∣ Γ ⊢ i ∶ Δ[c].indexTy → Tm.Rule Δ Γ (μ c i) (𝓤 Δ[c].level)
  | ctor {k : Fin Δ[c].arity} : Δ ∣ Γ ⊢ i ∶ Δ[c].indexTy →
      Δ ∣ Γ ⊢ t ∶ Δ[c].body k [/ ƛ (μ c # 0) , i ] → Tm.Rule Δ Γ (Tm.ctor c k t) (μ c i)
  | elim {e : Fin Δ[c].arity → Tm s (n + 2)} : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ →
      (∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ e k ∶ Δ[c].methodTy k P) →
      Δ ∣ Γ ⊢ i ∶ Δ[c].indexTy → Δ ∣ Γ ⊢ t ∶ μ c i →
      Tm.Rule Δ Γ (Tm.elim c Δ[c].arity e i t) (P [/ i , t ])

@[expose]
public def Tm.Generated (Δ : Sig s) (Γ : Ctx s n) (t τ : Tm s n) : Prop :=
  ∃ υ, Tm.Rule Δ Γ t υ ∧ Δ ∣ Γ ⊢ υ ≼ τ

theorem Tm.Rule.generated (h : Tm.Rule Δ Γ t τ) : Tm.Generated Δ Γ t τ := ⟨_, h, .refl⟩

theorem Tm.Generated.of_cumul (h : Tm.Generated Δ Γ t τ) (hτ : Δ ∣ Γ ⊢ τ ≼ υ) :
    Tm.Generated Δ Γ t υ :=
  h.imp fun _ h => ⟨h.1, h.2.trans hτ⟩

theorem Tm.Rule.subst (h : Tm.Rule Δ Γ t τ) (hσ : Subst.WellTyped Δ σ Γ Ψ)
    (hv : ∀ {x τ}, Γ ∋ x ∶ τ → (σ x).Generated Δ Ψ (τ.subst σ)) :
    (t.subst σ).Generated Δ Ψ (τ.subst σ) := by
  cases h with
  | var hx => exact hv hx
  | u => exact Tm.Rule.u.generated
  | top => exact Tm.Rule.top.generated
  | star => exact Tm.Rule.star.generated
  | topElim hC hd ht =>
    simpa using (Tm.Rule.topElim (hC.subst hσ.lift) (by simpa using hd.subst hσ)
      (ht.subst hσ)).generated
  | pi hτ hυ => exact (Tm.Rule.pi (hτ.subst hσ) (hυ.subst hσ.lift)).generated
  | lam hυ hτ ht =>
    exact (Tm.Rule.lam (hυ.subst hσ.lift) (hτ.subst hσ) (ht.subst hσ.lift)).generated
  | app ht hm => simpa using (Tm.Rule.app (ht.subst hσ) (hm.subst hσ)).generated
  | sigma hτ hυ => exact (Tm.Rule.sigma (hτ.subst hσ) (hυ.subst hσ.lift)).generated
  | pair hτ hυ ha hb =>
    exact (Tm.Rule.pair (hτ.subst hσ) (hυ.subst hσ.lift) (ha.subst hσ)
      (by simpa using hb.subst hσ)).generated
  | fst hp => exact (Tm.Rule.fst (hp.subst hσ)).generated
  | snd hp => simpa using (Tm.Rule.snd (hp.subst hσ)).generated
  | id hτ ha hb => exact (Tm.Rule.id (hτ.subst hσ) (ha.subst hσ) (hb.subst hσ)).generated
  | «refl» hτ ha => exact (Tm.Rule.refl (hτ.subst hσ) (ha.subst hσ)).generated
  | j hC hd hp =>
    simpa using (Tm.Rule.j (by simpa using hC.subst hσ.lift.lift) (by simpa using hd.subst hσ)
      (hp.subst hσ)).generated
  | mu hi => simpa using (Tm.Rule.mu (by simpa using hi.subst hσ)).generated
  | ctor hi ht =>
    simpa using (Tm.Rule.ctor (by simpa using hi.subst hσ) (by simpa using ht.subst hσ)).generated
  | elim hP he hi ht =>
    simpa using (Tm.Rule.elim (by simpa using hP.subst hσ.lift.lift)
      (fun k => by simpa [Tm.subst2_subst] using (he k).subst hσ.lift.lift)
      (by simpa using hi.subst hσ) (by simpa using ht.subst hσ)).generated

theorem Tm.Generated.subst (h : Tm.Generated Δ Γ t τ) (hσ : Subst.WellTyped Δ σ Γ Ψ)
    (hv : ∀ {x τ}, Γ ∋ x ∶ τ → (σ x).Generated Δ Ψ (τ.subst σ)) :
    (t.subst σ).Generated Δ Ψ (τ.subst σ) :=
  have ⟨_, r, hτ⟩ := h
  (r.subst hσ hv).of_cumul (hτ.subst hσ)

theorem Tm.Generated.or_act (B : Tm s (n + 1)) (ρ : Subst n m s)
    (hB : B.occurs (Fin.last n) = true →
      (B.act (Fin.last n) θ f t).Generated Δ Ψ (B.subst (ρ.inst F₁)))
    (ht : Tm.Generated Δ Ψ t (B.subst (ρ.inst F₀))) :
    (B.act (Fin.last n) θ f t).Generated Δ Ψ (B.subst (ρ.inst F₁)) := by
  cases h : B.occurs (Fin.last n)
  · simpa [Tm.act_of_not_occurs _ h, B.subst_inst_agree h ρ F₁ F₀] using ht
  · exact hB h

theorem Positive.act_generated (hB : Δ ∣ Γ ⊢⁺[I, ℓ] B)
    (hE : ActEnv Δ I L₀ L₁ Γ ρ ρ F₀ F₁ Ψ f) (h₀ : ℓ ≤ L₀) (h₁ : ℓ ≤ L₁)
    (hθ : (Subst.ren Ren.castSucc).comp θ = ρ) (ht : Δ ∣ Ψ ⊢ t ∶ B.subst (ρ.inst F₀))
    (hf : ∀ {a}, Δ ∣ Ψ ⊢ a ∶ I.ofClosed → Δ ∣ Ψ ⊢ t ∶ F₀ a →
      (f [/ a , t ]).Generated Δ Ψ (F₁ a))
    (g : Tm.Generated Δ Ψ t (B.subst (ρ.inst F₀))) :
    (B.act (Fin.last _) θ f t).Generated Δ Ψ (B.subst (ρ.inst F₁)) := by
  refine .or_act B ρ (fun hocc => ?_) g
  cases hB with
  | leaf => simp [Tm.occurs_castSucc] at hocc
  | family ha =>
    simp [hθ] at ht ⊢
    exact hf (by simpa [-Tm.ofClosed, Tm.ofClosed_subst] using ha.subst hE.left) (by simpa using ht)
  | pi hA hB =>
    simp at hocc ht
    simp [hocc]
    exact (Tm.Rule.lam (by simpa [Polarity.src] using (hE.lift hA).typed hB h₀ h₁ ⁺)
      (hA.subst hE.left) (by
        simpa [Polarity.src] using Positive.act_congr _ _ hB (hE.lift hA) h₀ h₁ θ.lift θ.lift
          (by simp [hθ]) (by simp [hθ]) (by simpa [Polarity.src] using ht.app_zero))).generated
  | sigma hA hB =>
    simp at hocc ht
    simp [hocc]
    exact (Tm.Rule.pair (hA.subst hE.left)
      (by simpa [Polarity.src] using (hE.lift hA).typed hB h₀ h₁ ⁺) ht.fst (by
        simpa [Polarity.src] using Positive.act_congr _ _ hB (hE.extend hA ht.fst) h₀ h₁ _ _
          (by simp [hθ]) (by simp [hθ]) (by simpa [Polarity.src] using ht.snd))).generated
  | @arr _ _ B₁ _ B₂ hB₁ hB₂ =>
    simp at hocc ht
    simp [hocc]
    have hW := hE.weaken (C := B₁.subst (ρ.inst F₁))
    have hx := Positive.act_congr _ _ hB₁ hW h₀ h₁ θ.weaken θ.weaken (by simp [hθ]) (by simp [hθ])
      (by simpa [Polarity.src, Polarity.flip] using DefEq.var (.here (τ := B₁.subst (ρ.inst F₁))))
    refine (Tm.Rule.lam (DefEq.weaken (hE.typed hB₂ h₀ h₁ ⁺)) (hE.typed hB₁ h₀ h₁ ⁺) ?_).generated
    have hu := ht.app_weaken (by simpa [Polarity.src, Polarity.flip] using hx)
    simpa [Polarity.src] using Positive.act_congr _ _ hB₂ hW h₀ h₁ θ.weaken θ.weaken
      (by simp [hθ]) (by simp [hθ]) (by simpa [Polarity.src] using hu)
  | prod hB₁ hB₂ =>
    simp at hocc ht
    simp [hocc]
    exact (Tm.Rule.pair (by simpa [Polarity.src] using hE.typed hB₁ h₀ h₁ ⁺)
      (DefEq.weaken (hE.typed hB₂ h₀ h₁ ⁺))
      (Positive.act_congr _ _ hB₁ hE h₀ h₁ θ θ hθ hθ ht.fst) (by
        simpa [Polarity.src] using Positive.act_congr _ _ hB₂ hE h₀ h₁ θ θ hθ hθ
          (by simpa [Polarity.src] using ht.snd))).generated

theorem Sig.map_generated (hΔ : ⊢ Δ) (c : Fin _) (k : Fin Δ[c].arity)
    (e : Fin Δ[c].arity → Tm _ (n + 2)) (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ e k ∶ Δ[c].methodTy k P)
    (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy) (hu : Δ ∣ Γ ⊢ u ∶ Δ[c].body k [/ ƛ (μ c # 0) , j ])
    (g : Tm.Generated Δ Γ u (Δ[c].body k [/ ƛ (μ c # 0) , j ])) :
    Tm.Generated Δ Γ (Δ[c].map k e j u) (Δ[c].body k [/ Δ[c].total P , j ]) := by
  have hE := Sig.section_env hΔ c e hP he hj
  have hB := Sig.decl_positive hΔ c k
  have h := Positive.act_generated (θ := Subst.pair (ƛ (μ c # 0)) j) hB hE le_rfl (le_max_left _ _)
    (by simp [Subst.pair_eq_inst]) (by simpa [Sig.decl_body_subst2, Subst.pair_eq_inst] using hu)
    (fun ha ht => ?_) (by simpa [Sig.decl_body_subst2, Subst.pair_eq_inst] using g)
  · simpa [Decl.map, Sig.decl_body_subst2, Subst.pair_eq_inst] using h
  · have hu := ht.conv (Sig.mu_app c ha)
    have hT := Sig.total_app c hP ha
    simp [Tm.subst2]
    refine (Tm.Rule.generated (.pair (.mu ha) (hP.subst (Subst.WellTyped.single ha).lift) hu
      ?_)).of_cumul (DefEq.cumulative hT.symm)
    simpa using ((DefEq.recursor_typed (Sig.indexTy_typed hΔ c _) hP he).app ha).app hu

theorem DefEq.pair_const (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (ha : Δ ∣ Γ ⊢ a ∶ τ) (hb : Δ ∣ Γ ⊢ b ∶ υ) :
    Δ ∣ Γ ⊢ ⸨ a , b ⸩ ∶ Σ̶ τ ⇡ υ :=
  have ⟨_, hτ⟩ := ha.type_wf hΔ hΓ
  have ⟨_, hυ⟩ := hb.type_wf hΔ hΓ
  .pair hτ hυ.weaken ha (by simpa using hb)

public theorem DefEq.generated (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ) :
    Tm.Generated Δ Γ t₁ τ ∧ Tm.Generated Δ Γ t₂ τ := by
  induction h with
  | symm _ ih => exact (ih hΔ hΓ).symm
  | trans _ _ ih₁ ih₂ => exact ⟨(ih₁ hΔ hΓ).1, (ih₂ hΔ hΓ).2⟩
  | conv _ e ih => exact (ih hΔ hΓ).imp (·.of_cumul e.cumulative) (·.of_cumul e.cumulative)
  | cumul _ hl ih =>
    exact (ih hΔ hΓ).imp (·.of_cumul (.cumul .refl hl)) (·.of_cumul (.cumul .refl hl))
  | var hx => exact ⟨(Tm.Rule.var hx).generated, (Tm.Rule.var hx).generated⟩
  | u => exact ⟨Tm.Rule.u.generated, Tm.Rule.u.generated⟩
  | top => exact ⟨Tm.Rule.top.generated, Tm.Rule.top.generated⟩
  | star => exact ⟨Tm.Rule.star.generated, Tm.Rule.star.generated⟩
  | topElim hC hd ht =>
    exact ⟨(Tm.Rule.topElim hC hd.wf_left ht.wf_left).generated,
      (Tm.Rule.topElim hC hd.wf_right ht.wf_right).generated.of_cumul
        (hC.subst1_congr hΓ .top ht).symm.cumulative⟩
  | topβ hC hd _ ih =>
    exact ⟨(Tm.Rule.topElim hC hd .star).generated, (ih hΔ hΓ).1⟩
  | topη _ ih => exact ⟨(ih hΔ hΓ).1, Tm.Rule.star.generated⟩
  | pi hτ hυ =>
    exact ⟨(Tm.Rule.pi hτ.wf_left hυ.wf_left).generated,
      (Tm.Rule.pi hτ.wf_right (hυ.wf_right.conv_ctx hτ)).generated⟩
  | sigma hτ hυ =>
    exact ⟨(Tm.Rule.sigma hτ.wf_left hυ.wf_left).generated,
      (Tm.Rule.sigma hτ.wf_right (hυ.wf_right.conv_ctx hτ)).generated⟩
  | lam hυ hτ ht =>
    exact ⟨(Tm.Rule.lam hυ hτ ht.wf_left).generated, (Tm.Rule.lam hυ hτ ht.wf_right).generated⟩
  | app ht hm =>
    have ⟨⟨_, hτ⟩, _, hυ⟩ := ht.type_inversion hΔ hΓ
    exact ⟨(Tm.Rule.app ht.wf_left hm.wf_left).generated,
      (Tm.Rule.app ht.wf_right hm.wf_right).generated.of_cumul
        (hυ.subst1_congr hΓ hτ hm).symm.cumulative⟩
  | lamβ ht hm iht ihm =>
    have ⟨_, hτ⟩ := hm.type_wf hΔ hΓ
    have ⟨_, hυ⟩ := ht.type_wf hΔ (.cons hΓ hτ)
    refine ⟨(Tm.Rule.app (.lam hυ hτ ht) hm).generated,
      (iht hΔ (.cons hΓ hτ)).1.subst (.single hm) fun hx => ?_⟩
    rcases hx.inv rfl with ⟨rfl, rfl⟩ | ⟨_, _, rfl, rfl, hy⟩
    · simpa using (ihm hΔ hΓ).1
    · simpa using (Tm.Rule.var hy).generated
  | lamη ht ih =>
    have ⟨⟨_, hτ⟩, _, hυ⟩ := ht.type_inversion hΔ hΓ
    exact ⟨(ih hΔ hΓ).1, (Tm.Rule.lam hυ hτ ht.app_zero).generated⟩
  | pair hτ hυ ha hb =>
    exact ⟨(Tm.Rule.pair hτ hυ ha.wf_left hb.wf_left).generated,
      (Tm.Rule.pair hτ hυ ha.wf_right
        (hb.wf_right.conv (hυ.subst1_congr hΓ hτ ha))).generated⟩
  | fst hp => exact ⟨(Tm.Rule.fst hp.wf_left).generated, (Tm.Rule.fst hp.wf_right).generated⟩
  | snd hp =>
    have ⟨⟨_, hτ⟩, _, hυ⟩ := hp.type_inversion hΔ hΓ
    exact ⟨(Tm.Rule.snd hp.wf_left).generated, (Tm.Rule.snd hp.wf_right).generated.of_cumul
      (hυ.subst1_congr hΓ hτ (.fst hp)).symm.cumulative⟩
  | fstβ ha hb iha =>
    exact ⟨(Tm.Rule.fst (DefEq.pair_const hΔ hΓ ha hb)).generated, (iha hΔ hΓ).1⟩
  | sndβ ha hb _ ihb =>
    exact ⟨by simpa using (Tm.Rule.snd (DefEq.pair_const hΔ hΓ ha hb)).generated, (ihb hΔ hΓ).1⟩
  | pairη hp ih =>
    have ⟨⟨_, hτ⟩, _, hυ⟩ := hp.type_inversion hΔ hΓ
    exact ⟨(ih hΔ hΓ).1, (Tm.Rule.pair hτ hυ hp.fst hp.snd).generated⟩
  | id hτ ha hb =>
    exact ⟨(Tm.Rule.id hτ.wf_left ha.wf_left hb.wf_left).generated,
      (Tm.Rule.id hτ.wf_right (ha.wf_right.conv hτ) (hb.wf_right.conv hτ)).generated⟩
  | «refl» hτ ha => exact ⟨(Tm.Rule.refl hτ ha).generated, (Tm.Rule.refl hτ ha).generated⟩
  | j hC hd hp =>
    have ⟨⟨_, hτ⟩, ha, hb⟩ := hp.type_inversion hΔ hΓ
    exact ⟨(Tm.Rule.j hC hd.wf_left hp.wf_left).generated,
      (Tm.Rule.j hC hd.wf_right hp.wf_right).generated.of_cumul
        (hC.subst2_congr hΓ hτ (.id hτ.weaken ha.weaken (.var .here)) hb
          (by simpa [Tm.subst1] using hp)).symm.cumulative⟩
  | jβ hτ ha hC hd _ _ _ ih =>
    exact ⟨(Tm.Rule.j hC hd (.refl hτ ha)).generated, (ih hΔ hΓ).1⟩
  | mu hi => exact ⟨(Tm.Rule.mu hi.wf_left).generated, (Tm.Rule.mu hi.wf_right).generated⟩
  | ctor hj ht =>
    exact ⟨(Tm.Rule.ctor hj ht.wf_left).generated, (Tm.Rule.ctor hj ht.wf_right).generated⟩
  | @elim _ _ _ _ _ _ _ _ _ c _ _ hP he hj ht =>
    exact ⟨(Tm.Rule.elim hP (fun k => (he k).wf_left) hj.wf_left ht.wf_left).generated,
      (Tm.Rule.elim hP (fun k => (he k).wf_right) hj.wf_right
        (ht.wf_right.conv (.mu hj))).generated.of_cumul
          (Sig.motive_congr hΔ c hΓ hP hj ht).symm.cumulative⟩
  | @ctorβ _ _ _ _ _ _ _ c k e hP he hj hu _ ihe ihj ihu =>
    have hC := (hΓ.cons (Sig.indexTy_typed hΔ c _)).cons (Sig.method_arg_typed hΔ c k hP)
    have hm := Sig.map_typed hΔ c k e hP he hj hu
    have hc := Sig.motive_congr hΔ c hΓ hP hj (.ctor hj (Sig.comap_map hΔ c k e hP he hj hu))
    refine ⟨(Tm.Rule.elim hP he hj (.ctor hj hu)).generated, .of_cumul ?_ hc.cumulative⟩
    have h := (ihe k hΔ hC).1.subst (.double hj (by simpa [Tm.subst1] using hm)) fun hx => ?_
    · simpa [Decl.methodTy, Tm.subst2] using h
    · rcases hx.inv rfl with ⟨rfl, rfl⟩ | ⟨_, _, rfl, rfl, hy⟩
      · simpa using Sig.map_generated hΔ c k e hP he hj hu (ihu hΔ hΓ).1
      · rcases hy.inv rfl with ⟨rfl, rfl⟩ | ⟨_, _, rfl, rfl, hz⟩
        · simpa using (ihj hΔ hΓ).1
        · simpa using (Tm.Rule.var hz).generated
  | @elimη _ _ _ _ c _ ht ih =>
    exact ⟨(Tm.Rule.elim (Sig.mu_motive_typed c) (fun k => Sig.method_ctor_typed hΔ c k
      (Sig.mu_motive_typed c)) (ht.type_inversion hΔ hΓ) ht).generated, (ih hΔ hΓ).1⟩
