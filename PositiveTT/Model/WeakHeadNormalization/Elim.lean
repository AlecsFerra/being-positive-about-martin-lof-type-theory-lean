module

public import PositiveTT.Model.WeakHeadNormalization.Body
public import PositiveTT.Typing.Action
public import PositiveTT.Typing.Regularity
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.Recursor
import PositiveTT.Typing.TypingProperties

namespace WeakHeadNormalization

open WeakHeadNormalization

theorem Tm.weakenMap_subst_single (f : Tm s (n + 2)) (a : Tm s n) :
    f.weakenMap.subst (Subst.single a).lift.lift = f := by
  have e : (Subst.ren Ren.succ).comp (Subst.single a) = Subst.id := rfl
  simp [Tm.weakenMap, Subst.ren_comp_lift, e]

@[simp]
theorem Tm.app_subst1 (g a : Tm s (n + 1)) (z : Tm s n) : (g a) [/ z ] = (g [/ z ]) (a [/ z ]) :=
  rfl

@[simp]
theorem Tm.var_subst1 (z : Tm s n) : (# 0 : Tm s (n + 1)) [/ z ] = z := rfl

@[simp]
theorem Tm.act_lift_subst1 (B : Tm s (k + 1)) (θ : Subst k n s) (f : Tm s (n + 2))
    (t : Tm s (n + 1)) (z : Tm s n) :
    B.act i θ.lift f.weakenMap t [/ z ] = B.act i (θ.extend z) f (t [/ z ]) := by
  simp [Tm.subst1, Subst.lift_comp_single, Tm.weakenMap_subst_single]

@[simp]
theorem Subst.weaken_comp_single (θ : Subst k n s) (z : Tm s n) :
    θ.weaken.comp (Subst.single z) = θ :=
  funext fun x => Tm.weaken_subst_single (θ x) z

@[simp]
theorem Tm.act_weaken_subst1 (B : Tm s k) (θ : Subst k n s) (f : Tm s (n + 2))
    (t : Tm s (n + 1)) (z : Tm s n) :
    B.act i θ.weaken f.weakenMap t [/ z ] = B.act i θ f (t [/ z ]) := by
  simp [Tm.subst1, Tm.weakenMap_subst_single]

theorem Tm.occurs_weaken (t : Tm s k) (i : Fin k) : (⇡ t).occurs i.succ = t.occurs i :=
  Tm.occurs_rename t Ren.succ (fun _ _ => Fin.succ_inj.mp) i

public theorem Positive.act_pi (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 ℓ) (hB : Δ ∣ Γ ∷ A ⊢[p, I, ℓ] B)
    (hE : ActEnv Δ I L₀ L₁ Γ ρ ρ F₀ F₁ Ψ f)
    (h₀ : ℓ ≤ L₀) (h₁ : ℓ ≤ L₁)
    (hθ : (Subst.ren Ren.castSucc).comp θ = ρ)
    (ht : Δ ∣ Ψ ⊢ t ∶ Π̶ (A.subst ρ) (B.subst (ρ.lift.inst ⇡ (p.src F₀ F₁))))
    (hz : Δ ∣ Ψ ⊢ z ∶ A.subst ρ) :
    Δ ∣ Ψ ⊢ (Π̶ (A.rename Ren.castSucc) B).act (Fin.last _) θ f t z ⇘ B.act (Fin.last _) (θ.extend z) f (t z) ∶ B.subst ((ρ.extend z).inst (p.src F₁ F₀)) := by
  by_cases hocc : B.occurs (Fin.last _) = true
  · have h := Positive.act_congr _ _ hB (hE.lift hA) h₀ h₁ θ.lift θ.lift (by simp [hθ])
      (by simp [hθ]) (by simpa using DefEq.app_zero ht)
    simp [hocc]
    exact .step (by simpa using DefEq.lamβ h hz) (.of_eq (.appLam _ z) (by simp))
  · simp at hocc
    have h := DefEq.app ht hz
    simp at h
    simp [hocc, Tm.act_of_not_occurs _ hocc]
    exact .rfl (B.subst_inst_agree hocc _ _ _ ▸ h)

public theorem Positive.act_arr (hB₁ : Δ ∣ Γ ⊢[p.flip, I, ℓ] B₁)
    (hB₂ : Δ ∣ Γ ⊢[p, I, ℓ] B₂) (hE : ActEnv Δ I L₀ L₁ Γ ρ ρ F₀ F₁ Ψ f)
    (h₀ : ℓ ≤ L₀) (h₁ : ℓ ≤ L₁)
    (hθ : (Subst.ren Ren.castSucc).comp θ = ρ)
    (ht : Δ ∣ Ψ ⊢ t ∶ Π̶ (B₁.subst (ρ.inst (p.src F₀ F₁))) ⇡ (B₂.subst (ρ.inst (p.src F₀ F₁))))
    (hz : Δ ∣ Ψ ⊢ z ∶ B₁.subst (ρ.inst (p.src F₁ F₀))) :
    Δ ∣ Ψ ⊢ (Π̶ B₁ ⇡ B₂).act (Fin.last _) θ f t z ⇘ B₂.act (Fin.last _) θ f (t (B₁.act (Fin.last _) θ f z)) ∶ B₂.subst (ρ.inst (p.src F₁ F₀)) := by
  by_cases hocc : (Π̶ B₁ ⇡ B₂).occurs (Fin.last _) = true
  · have hE' := hE.weaken (C := B₁.subst (ρ.inst (p.src F₁ F₀)))
    have hy := Positive.act_congr _ _ hB₁ hE' h₀ h₁ θ.weaken θ.weaken (by simp [hθ]) (by simp [hθ])
      (by simpa using DefEq.var LookupCtx.here)
    simp at hy
    have h := Positive.act_congr _ _ hB₂ hE' h₀ h₁ θ.weaken θ.weaken (by simp [hθ]) (by simp [hθ])
      (by simpa using DefEq.app_weaken ht hy)
    simp at hocc
    simp [hocc]
    exact .step (by simpa using DefEq.lamβ h hz) (.of_eq (.appLam _ z) (by simp))
  · simp at hocc
    have h₂ := (Tm.occurs_weaken B₂ (Fin.last _)).symm.trans hocc.2
    have h := DefEq.app ht (B₁.subst_inst_agree hocc.1 _ _ _ ▸ hz)
    simp at h
    simp [hocc, Tm.act_of_not_occurs _ hocc.1, Tm.act_of_not_occurs _ h₂]
    exact .rfl (B₂.subst_inst_agree h₂ _ _ _ ▸ h)

public theorem Positive.act_sigma (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 ℓ)
    (hB : Δ ∣ Γ ∷ A ⊢[p, I, ℓ] B) (hE : ActEnv Δ I L₀ L₁ Γ ρ ρ F₀ F₁ Ψ f)
    (h₀ : ℓ ≤ L₀) (h₁ : ℓ ≤ L₁)
    (hθ : (Subst.ren Ren.castSucc).comp θ = ρ)
    (ht : Δ ∣ Ψ ⊢ t ∶ Σ̶ (A.subst ρ) (B.subst (ρ.lift.inst ⇡ (p.src F₀ F₁)))) :
    (Δ ∣ Ψ ⊢ pr₁ ((Σ̶ (A.rename Ren.castSucc) B).act (Fin.last _) θ f t) ⇘ pr₁ t ∶ A.subst ρ) ∧
    Δ ∣ Ψ ⊢ pr₂ ((Σ̶ (A.rename Ren.castSucc) B).act (Fin.last _) θ f t) ⇘ B.act (Fin.last _) (θ.extend (pr₁ t)) f (pr₂ t) ∶ B.subst ((ρ.extend (pr₁ t)).inst (p.src F₁ F₀)) := by
  have hs := DefEq.snd ht
  simp at hs
  by_cases hocc : B.occurs (Fin.last _) = true
  · have h := Positive.act_congr _ _ hB (hE.extend hA (.fst ht)) h₀ h₁ (θ.extend (pr₁ t))
      (θ.extend (pr₁ t)) (by simp [hθ]) (by simp [hθ]) hs
    have h' : Δ ∣ Ψ ⊢ B.act (Fin.last _) (θ.extend (pr₁ t)) f (pr₂ t) ∶ (B.subst (ρ.lift.inst ⇡ (p.src F₁ F₀))) [/ pr₁ t ] := by
      simpa using h
    simp [hocc]
    exact ⟨.step (.fstβ (.fst ht) h') (.fstPair _ _),
      .step (by simpa using DefEq.sndβ (.fst ht) h') (.sndPair _ _)⟩
  · simp at hocc
    simp [hocc, Tm.act_of_not_occurs _ hocc]
    exact ⟨.rfl (.fst ht), .rfl (B.subst_inst_agree hocc _ _ _ ▸ hs)⟩

public theorem Positive.act_prod (hB₁ : Δ ∣ Γ ⊢[p, I, ℓ] B₁)
    (hB₂ : Δ ∣ Γ ⊢[p, I, ℓ] B₂) (hE : ActEnv Δ I L₀ L₁ Γ ρ ρ F₀ F₁ Ψ f)
    (h₀ : ℓ ≤ L₀) (h₁ : ℓ ≤ L₁)
    (hθ : (Subst.ren Ren.castSucc).comp θ = ρ)
    (ht : Δ ∣ Ψ ⊢ t ∶ Σ̶ (B₁.subst (ρ.inst (p.src F₀ F₁))) ⇡ (B₂.subst (ρ.inst (p.src F₀ F₁)))) :
    (Δ ∣ Ψ ⊢ pr₁ ((Σ̶ B₁ ⇡ B₂).act (Fin.last _) θ f t) ⇘ B₁.act (Fin.last _) θ f (pr₁ t) ∶ B₁.subst (ρ.inst (p.src F₁ F₀))) ∧
    Δ ∣ Ψ ⊢ pr₂ ((Σ̶ B₁ ⇡ B₂).act (Fin.last _) θ f t) ⇘ B₂.act (Fin.last _) θ f (pr₂ t) ∶ B₂.subst (ρ.inst (p.src F₁ F₀)) := by
  have hs := DefEq.snd ht
  simp at hs
  have k₁ := Positive.act_congr _ _ hB₁ hE h₀ h₁ θ θ hθ hθ (.fst ht)
  have k₂ := Positive.act_congr _ _ hB₂ hE h₀ h₁ θ θ hθ hθ hs
  by_cases hocc : (Σ̶ B₁ ⇡ B₂).occurs (Fin.last _) = true
  · simp at hocc
    simp [hocc]
    exact ⟨.step (.fst_pair k₁ k₂) (.fstPair _ _), .step (.snd_pair k₁ k₂) (.sndPair _ _)⟩
  · simp at hocc
    have h₂ := (Tm.occurs_weaken B₂ (Fin.last _)).symm.trans hocc.2
    simp [Tm.act_of_not_occurs _ hocc.1, Tm.act_of_not_occurs _ h₂] at k₁ k₂
    simp [hocc, Tm.act_of_not_occurs _ hocc.1, Tm.act_of_not_occurs _ h₂]
    exact ⟨.rfl k₁, .rfl k₂⟩

@[simp]
theorem Polarity.src_inst (p : Polarity) (B : Tm s (n + 1)) (ρ : Subst n m s) (F G : Tm s m) :
    p.src (B.subst (ρ.inst F)) (B.subst (ρ.inst G)) = B.subst (ρ.inst (p.src F G)) := by
  cases p <;> rfl

theorem Polarity.escape (p : Polarity) (h₀ : Saturated Δ Ψ T₀ R₀) (h₁ : Saturated Δ Ψ T₁ R₁)
    (r : x ~ y ∈ₚ p.src R₀ R₁) : Δ ∣ Ψ ⊢ x ≡ y ∶ p.src T₀ T₁ := by
  cases p
  · exact h₀.escape r
  · exact h₁.escape r

theorem Polarity.whnf (p : Polarity) (h₀ : Saturated Δ Ψ T₀ R₀)
    (h₁ : Saturated Δ Ψ T₁ R₁) (r : x ~ y ∈ₚ p.src R₀ R₁) : Δ ∣ Ψ ⊢ x ⇓ ∶ p.src T₀ T₁ := by
  cases p
  · exact h₀.whnf r
  · exact h₁.whnf r

theorem Tm.act_pi_intro (A : Tm s (n + 1)) (B : Tm s (n + 2)) (θ : Subst (n + 1) m s)
    (f : Tm s (m + 2)) (t : Tm s m) (h : (Π̶ A B).occurs (Fin.last _) = true) :
    ((Π̶ A B).act (Fin.last _) θ f t).IsIntro := by
  simp at h
  simp [h]
  constructor

theorem Tm.act_sigma_intro (A : Tm s (n + 1)) (B : Tm s (n + 2)) (θ : Subst (n + 1) m s)
    (f : Tm s (m + 2)) (t : Tm s m) (h : (Σ̶ A B).occurs (Fin.last _) = true) :
    ((Σ̶ A B).act (Fin.last _) θ f t).IsIntro := by
  simp at h
  simp [h]
  constructor

theorem Whnf.act {B : Tm s (n + 1)} {ρ : Subst n m s}
    (h : Δ ∣ Ψ ⊢ t ⇓ ∶ B.subst (ρ.inst F))
    (ht : Δ ∣ Ψ ⊢ B.act (Fin.last _) θ f t ∶ B.subst (ρ.inst G))
    (hi : B.occurs (Fin.last _) = true → (B.act (Fin.last _) θ f t).IsIntro) :
    Δ ∣ Ψ ⊢ B.act (Fin.last _) θ f t ⇓ ∶ B.subst (ρ.inst G) := by
  by_cases hocc : B.occurs (Fin.last _) = true
  · exact .intro ht (hi hocc)
  · simp at hocc
    simpa [Tm.act_of_not_occurs _ hocc] using B.subst_inst_agree hocc _ _ _ ▸ h

public theorem Decode.elim_expand {W : World Ψ} (d : Δ ⊨[W] T₁ ∼ T₂ ∈[ℓ] R)
    (hx : Δ ∣ Ψ ⊢ x ⇘ x' ∶ T₁)
    (hy : Δ ∣ Ψ ⊢ y ⇘ y' ∶ T₂) (r : x' ~ y' ∈ₚ R) : x ~ y ∈ₚ R :=
  d.saturated.expand hx (R.symm (d.symm.saturated.expand hy (R.symm r)))

public theorem Decode.neutral_expand {W : World Ψ} (d : Δ ⊨[W] T₁ ∼ T₂ ∈[ℓ] R)
    (hx : Δ ∣ Ψ ⊢ x ⇘ x' ∶ T₁) (hy : Δ ∣ Ψ ⊢ y ⇘ y' ∶ T₂) (h : Δ ∣ Ψ ⊢ x ≡ y ∶ T₁)
    (nx : x'.Neutral) (ny : y'.Neutral) : x ~ y ∈ₚ R :=
  d.elim_expand hx hy (d.saturated.neutral
    (hx.2.symm.trans (h.trans (hy.2.conv d.escape.symm))) nx ny)

theorem Polarity.elim_expand {W W' : World Ψ} (p : Polarity) (d₀ : Δ ⊨[W] T₀ ∼ T₀' ∈[ℓ] R₀)
    (d₁ : Δ ⊨[W'] T₁ ∼ T₁' ∈[ℓ'] R₁) (hx : Δ ∣ Ψ ⊢ x ⇘ x' ∶ p.src T₀ T₁)
    (hy : Δ ∣ Ψ ⊢ y ⇘ y' ∶ p.src T₀' T₁') (r : x' ~ y' ∈ₚ p.src R₀ R₁) : x ~ y ∈ₚ p.src R₀ R₁ := by
  cases p
  · exact Decode.elim_expand d₀ hx hy r
  · exact Decode.elim_expand d₁ hx hy r

@[expose]
public def ActCongr (Δ : Sig s) (Ψ : Ctx s m) (I : Tm s 0) (ℓ : Nat) (F₀ F₁ : Tm s m)
    (f f' : Tm s (m + 2)) :
    Prop :=
  ∀ {n p x y} {Γ : Ctx s n} {B : Tm s (n + 1)} {ρ ρ' : Subst n m s} {θ θ' : Subst (n + 1) m s},
    Δ ∣ Ψ ⊨ ρ ≡ ρ' ∶ Γ → Δ ∣ Γ ⊢[p, I, ℓ] B → (Subst.ren Ren.castSucc).comp θ = ρ →
    (Subst.ren Ren.castSucc).comp θ' = ρ' → Δ ∣ Ψ ⊢ x ≡ y ∶ B.subst (ρ.inst (p.src F₀ F₁)) →
    Δ ∣ Ψ ⊢ B.act (Fin.last n) θ f x ≡ B.act (Fin.last n) θ' f' y ∶ B.subst (ρ.inst (p.src F₁ F₀))

public structure FamMap (Δ : Sig s) {Ψ : Ctx s m} (I : Tm s 0) (A : PER (Tm s m)) (ℓ : Nat)
    (V₀ V₁ : World Ψ)
    (L₀ L₁ : Nat) (F₀ F₁ : Tm s m) (X Y : A →ₚ PER (Tm s m)) (f f' : Tm s (m + 2)) : Prop where
  le₀ : ℓ ≤ L₀
  le₁ : ℓ ≤ L₁
  left : ActEnv Δ I L₀ L₁ ∅ Subst.nil Subst.nil F₀ F₁ Ψ f
  right : ActEnv Δ I L₀ L₁ ∅ Subst.nil Subst.nil F₀ F₁ Ψ f'
  congr : ActCongr Δ Ψ I ℓ F₀ F₁ f f'
  dom : ∀ d d', d ~ d' ∈ₚ A → Δ ⊨[V₀] F₀ d ∼ F₀ d' ∈[L₀] X d
  cod : ∀ d d', d ~ d' ∈ₚ A → Δ ⊨[V₁] F₁ d ∼ F₁ d' ∈[L₁] Y d
  rel : ∀ d d' x y, d ~ d' ∈ₚ A → x ~ y ∈ₚ X d → f [/ d , x ] ~ f' [/ d' , y ] ∈ₚ Y d

public theorem ActEnv.closed (h : ActEnv Δ I L₀ L₁ Γ₀ ρ₀ ρ₀ F₀ F₁ Ψ f) (hΓ : Δ ⊢ Γ)
    (hI : ∃ q, Δ ∣ Γ ⊢ I.ofClosed ∶ 𝓤 q) (hρ : Subst.WellTyped Δ ρ Γ Ψ) :
    ActEnv Δ I L₀ L₁ Γ ρ ρ F₀ F₁ Ψ f :=
  ⟨.refl hΓ hρ, hI, h.fam₀, h.fam₁, h.map⟩

theorem Sig.BodyEnv.act {W V : World Ψ} (E : Sig.BodyEnv Δ W V I A ℓ Γ ρ ρ')
    (h : ActEnv Δ I L₀ L₁ Γ₀ ρ₀ ρ₀ F₀ F₁ Ψ f) : ActEnv Δ I L₀ L₁ Γ ρ ρ F₀ F₁ Ψ f :=
  ActEnv.closed h E.ctx (E.index Γ) E.models.left

theorem Polarity.typed {Ψ : Ctx s m} {V₀ V₁ : World Ψ} {B : Tm s (n + 1)} {ρ : Subst n m s}
    (p : Polarity)
    (d₀ : Δ ⊨[V₀] B.subst (ρ.inst F₀) ∼ T₀ ∈[k₀] R₀)
    (d₁ : Δ ⊨[V₁] B.subst (ρ.inst F₁) ∼ T₁ ∈[k₁] R₁) (r : x ~ y ∈ₚ p.src R₀ R₁) :
    Δ ∣ Ψ ⊢ x ≡ y ∶ B.subst (ρ.inst (p.src F₀ F₁)) := by
  simpa using p.escape d₀.saturated d₁.saturated r

theorem FamMap.typed {Ψ : Ctx s m} {W V V₀ V₁ : World Ψ}
    (M : FamMap Δ I A ℓ V₀ V₁ L₀ L₁ F₀ F₁ X Y f f') (hB : Δ ∣ Γ ⊢[p, I, ℓ] B)
    (E : Sig.BodyEnv Δ W V I A ℓ Γ ρ ρ') (hθ : (Subst.ren Ren.castSucc).comp θ = ρ)
    (hθ' : (Subst.ren Ren.castSucc).comp θ' = ρ')
    (d₀ : Δ ⊨[V₀] B.subst (ρ.inst F₀) ∼ B.subst (ρ'.inst F₀) ∈[k₀] R₀)
    (d₁ : Δ ⊨[V₁] B.subst (ρ.inst F₁) ∼ B.subst (ρ'.inst F₁) ∈[k₁] R₁)
    (r : x ~ y ∈ₚ p.src R₀ R₁) (hi : ∀ θ f (t : Tm s m),
      B.occurs (Fin.last _) = true → (B.act (Fin.last _) θ f t).IsIntro) :
    (Δ ∣ Ψ ⊢ x ∶ B.subst (ρ.inst (p.src F₀ F₁))) ∧
      (Δ ∣ Ψ ⊢ y ∶ B.subst (ρ'.inst (p.src F₀ F₁))) ∧
      Δ ∣ Ψ ⊢ B.act (Fin.last _) θ f x ≡ₕ B.act (Fin.last _) θ' f' y ∶ p.src (B.subst (ρ.inst F₁)) (B.subst (ρ.inst F₀)) := by
  have h := p.typed d₀ d₁ r
  have hz := M.congr E.conv hB hθ hθ' h
  have hx := p.whnf d₀.saturated d₁.saturated r
  have hy := p.whnf d₀.saturated d₁.saturated (PER.symm _ r)
  simp at hx hy ⊢
  exact ⟨h.wf_left, by simpa using (p.typed d₀.symm d₁.symm (PER.symm _ r)).wf_left,
    hz, hx.act hz.wf_left (hi _ _ _), hy.act hz.wf_right (hi _ _ _)⟩

public theorem PositiveIn.act (hB : PositiveIn Δ W I ℓ Γ p B) (E₀ : Sig.BodyEnv Δ W V₀ I A ℓ Γ ρ ρ')
    (E₁ : Sig.BodyEnv Δ W V₁ I A ℓ Γ ρ ρ') (M : FamMap Δ I A ℓ V₀ V₁ L₀ L₁ F₀ F₁ X Y f f')
    (hθ : (Subst.ren Ren.castSucc).comp θ = ρ) (hθ' : (Subst.ren Ren.castSucc).comp θ' = ρ')
    (d₀ : Δ ⊨[V₀] B.subst (ρ.inst F₀) ∼ B.subst (ρ'.inst F₀) ∈[k₀] R₀)
    (d₁ : Δ ⊨[V₁] B.subst (ρ.inst F₁) ∼ B.subst (ρ'.inst F₁) ∈[k₁] R₁)
    (r : x ~ y ∈ₚ p.src R₀ R₁) :
    B.act (Fin.last _) θ f x ~ B.act (Fin.last _) θ' f' y ∈ₚ p.src R₁ R₀ := by
  induction hB generalizing R₀ R₁ x y with
  | leaf _ vC =>
    obtain rfl := E₀.leaf_eq E₁ vC (by simpa using d₀) (by simpa using d₁)
    simpa using r
  | family _ va =>
    simp at d₀ d₁
    obtain rfl := d₀.left_eq (M.dom _ _ (E₀.index_rel va))
    obtain rfl := d₁.left_eq (M.cod _ _ (E₀.index_rel va))
    simpa [Polarity.src, hθ, hθ'] using M.rel _ _ _ _ (E₀.index_rel va) r
  | @pi _ _ _ q _ hC vC hB ih =>
    obtain ⟨tx, ty, tz⟩ := M.typed (.pi hC hB.positive) E₀ hθ hθ' d₀ d₁ r (Tm.act_pi_intro _ _)
    simp at d₀ d₁ tx ty
    obtain ⟨_, _, dom₀, cod₀, rfl⟩ := d₀.pi_inv
    obtain ⟨_, _, dom₁, cod₁, rfl⟩ := d₁.pi_inv
    obtain rfl := E₀.leaf_eq E₁ vC dom₀ dom₁
    simp [-Tm.act] at r tz ⊢
    refine ⟨tz, fun z z' rz => ?_⟩
    have e₀ := cod₀ z z' rz
    have e₁ := cod₁ z z' rz
    simp at e₀ e₁
    have bx := Positive.act_pi hC hB.positive (E₀.act M.left) M.le₀ M.le₁ hθ tx
      (dom₀.saturated.escape rz).wf_left
    have hy := Positive.act_pi hC hB.positive (E₀.symm.act M.right) M.le₀ M.le₁ hθ' ty
      (dom₀.symm.saturated.escape rz).wf_right
    exact q.elim_expand e₁ e₀ (by simpa [-Tm.act] using bx) (by simpa [-Tm.act] using hy)
      (ih (E₀.cons hC vC dom₀ rz) (E₁.cons hC vC dom₁ rz) (by simp [hθ]) (by simp [hθ']) e₀ e₁
        (r.2 z z' rz))
  | @sigma _ _ _ q _ hC vC hB ih =>
    obtain ⟨tx, ty, tz⟩ := M.typed (.sigma hC hB.positive) E₀ hθ hθ' d₀ d₁ r
      (Tm.act_sigma_intro _ _)
    simp at d₀ d₁ tx ty
    obtain ⟨_, F, dom₀, cod₀, rfl⟩ := d₀.sigma_inv
    obtain ⟨_, G, dom₁, cod₁, rfl⟩ := d₁.sigma_inv
    obtain rfl := E₀.leaf_eq E₁ vC dom₀ dom₁
    simp [-Tm.act] at r tz ⊢
    obtain ⟨-, r₁, r₂⟩ := r
    have bx := Positive.act_sigma hC hB.positive (E₀.act M.left) M.le₀ M.le₁ hθ tx
    have hy := Positive.act_sigma hC hB.positive (E₀.symm.act M.right) M.le₀ M.le₁ hθ' ty
    have h := dom₀.saturated.expand bx.1 (PER.refl_left _ r₁)
    have e₀ := cod₀ _ _ r₁
    have e₁ := cod₁ _ _ r₁
    simp at e₀ e₁
    refine ⟨tz, Decode.elim_expand dom₀ bx.1 hy.1 r₁, ?_⟩
    rw [F.congr h, G.congr h]
    exact q.elim_expand e₁ e₀ (by simpa [-Tm.act] using bx.2) (by simpa [-Tm.act] using hy.2)
      (ih (E₀.cons hC vC dom₀ r₁) (E₁.cons hC vC dom₁ r₁) (by simp [hθ]) (by simp [hθ']) e₀ e₁ r₂)
  | @arr _ _ _ q _ hB₁ hB₂ ih₁ ih₂ =>
    obtain ⟨tx, ty, tz⟩ :=
      M.typed (.arr hB₁.positive hB₂.positive) E₀ hθ hθ' d₀ d₁ r (Tm.act_pi_intro _ _)
    simp at d₀ d₁ tx ty
    obtain ⟨_, F, dom₀, cod₀, rfl⟩ := d₀.pi_inv
    obtain ⟨_, G, dom₁, cod₁, rfl⟩ := d₁.pi_inv
    simp [-Tm.act] at r tz ⊢
    refine ⟨tz, fun z z' rz => ?_⟩
    have w := ih₁ E₀ E₁ hθ hθ' dom₀ dom₁ (by simpa using rz)
    simp at w
    have e₀ := cod₀ _ _ (q.rel_src w rz)
    have e₁ := cod₁ _ _ (q.rel_src rz w)
    simp at e₀ e₁
    have bx := Positive.act_arr hB₁.positive hB₂.positive (E₀.act M.left) M.le₀ M.le₁ hθ
      tx (q.typed dom₁ dom₀ rz).wf_left
    have hy := Positive.act_arr hB₁.positive hB₂.positive (E₀.symm.act M.right) M.le₀ M.le₁ hθ'
      ty (q.typed dom₁.symm dom₀.symm (PER.symm _ rz)).wf_left
    have h := q.elim_expand e₁ e₀ (by simpa [-Tm.act] using bx) (by simpa [-Tm.act] using hy)
      (ih₂ E₀ E₁ hθ hθ' e₀ e₁ (by simpa using r.2 _ _ w))
    simpa [-Tm.act] using h
  | @prod _ _ q _ _ hB₁ hB₂ ih₁ ih₂ =>
    obtain ⟨tx, ty, tz⟩ :=
      M.typed (.prod hB₁.positive hB₂.positive) E₀ hθ hθ' d₀ d₁ r (Tm.act_sigma_intro _ _)
    simp at d₀ d₁ tx ty
    obtain ⟨_, F, dom₀, cod₀, rfl⟩ := d₀.sigma_inv
    obtain ⟨_, G, dom₁, cod₁, rfl⟩ := d₁.sigma_inv
    simp [-Tm.act] at r tz ⊢
    obtain ⟨-, r₁, r₂⟩ := r
    have bx := Positive.act_prod hB₁.positive hB₂.positive (E₀.act M.left) M.le₀ M.le₁ hθ tx
    have hy := Positive.act_prod hB₁.positive hB₂.positive (E₀.symm.act M.right) M.le₀ M.le₁ hθ' ty
    have w := q.elim_expand dom₁ dom₀
      (by simpa [-Tm.act] using bx.1) (by simpa [-Tm.act] using hy.1)
      (ih₁ E₀ E₁ hθ hθ' dom₀ dom₁ r₁)
    have e₀ := cod₀ _ _ (q.rel_src r₁ w)
    have e₁ := cod₁ _ _ (q.rel_src w r₁)
    simp [-Tm.act] at e₀ e₁
    refine ⟨tz, w, ?_⟩
    have h := q.elim_expand e₁ e₀ (by simpa [-Tm.act] using bx.2) (by simpa [-Tm.act] using hy.2)
      (ih₂ E₀ E₁ hθ hθ' e₀ e₁ (by simpa [-Tm.act] using r₂))
    simpa [-Tm.act] using h

public structure FamRetract (Δ : Sig s) {Ψ : Ctx s m} (I : Tm s 0) (A : PER (Tm s m)) (ℓ : Nat)
    (V₀ V₁ V₂ : World Ψ) (L₀ L₁ : Nat) (F₀ F₁ : Tm s m) (X Y Z : A →ₚ PER (Tm s m))
    (f g : Tm s (m + 2)) : Prop where
  map : FamMap Δ I A ℓ V₀ V₁ L₀ L₁ F₀ F₁ X Y f f
  comap : FamMap Δ I A ℓ V₁ V₂ L₁ L₀ F₁ F₀ Y Z g g
  retract : Retract Δ I Ψ F₀ f g
  cancel : ∀ d d' w y, d ~ d' ∈ₚ A → y ~ y ∈ₚ X d → w ~ f [/ d' , y ] ∈ₚ Y d →
    g [/ d , w ] ~ y ∈ₚ Z d

theorem PositiveIn.act_map (hB : PositiveIn Δ W I ℓ Γ p B) (E₀ : Sig.BodyEnv Δ W V₀ I A ℓ Γ ρ ρ')
    (E₁ : Sig.BodyEnv Δ W V₁ I A ℓ Γ ρ ρ') (E₂ : Sig.BodyEnv Δ W V₂ I A ℓ Γ ρ ρ')
    (M : FamRetract Δ I A ℓ V₀ V₁ V₂ L₀ L₁ F₀ F₁ X Y Z f g)
    (hθ : (Subst.ren Ren.castSucc).comp θ = ρ) (hθ' : (Subst.ren Ren.castSucc).comp θ' = ρ')
    (d₀ : Δ ⊨[V₀] B.subst (ρ.inst F₀) ∼ B.subst (ρ'.inst F₀) ∈[k₀] R₀)
    (d₁ : Δ ⊨[V₁] B.subst (ρ.inst F₁) ∼ B.subst (ρ'.inst F₁) ∈[k₁] R₁)
    (d₂ : Δ ⊨[V₂] B.subst (ρ.inst F₀) ∼ B.subst (ρ'.inst F₀) ∈[k₂] R₂)
    (r : x ~ y ∈ₚ p.src R₀ R₂) :
    B.act (Fin.last _) θ (p.src f g) x ~ B.act (Fin.last _) θ' (p.src f g) y ∈ₚ R₁ := by
  cases p
  · exact hB.act E₀ E₁ M.map hθ hθ' d₀ d₁ r
  · exact hB.act E₁ E₂ M.comap hθ hθ' d₁ d₂ r

theorem PositiveIn.act_comap (hB : PositiveIn Δ W I ℓ Γ p B) (E₀ : Sig.BodyEnv Δ W V₀ I A ℓ Γ ρ ρ')
    (E₁ : Sig.BodyEnv Δ W V₁ I A ℓ Γ ρ ρ') (E₂ : Sig.BodyEnv Δ W V₂ I A ℓ Γ ρ ρ')
    (M : FamRetract Δ I A ℓ V₀ V₁ V₂ L₀ L₁ F₀ F₁ X Y Z f g)
    (hθ : (Subst.ren Ren.castSucc).comp θ = ρ) (hθ' : (Subst.ren Ren.castSucc).comp θ' = ρ')
    (d₀ : Δ ⊨[V₀] B.subst (ρ.inst F₀) ∼ B.subst (ρ'.inst F₀) ∈[k₀] R₀)
    (d₁ : Δ ⊨[V₁] B.subst (ρ.inst F₁) ∼ B.subst (ρ'.inst F₁) ∈[k₁] R₁)
    (d₂ : Δ ⊨[V₂] B.subst (ρ.inst F₀) ∼ B.subst (ρ'.inst F₀) ∈[k₂] R₂)
    (r : x ~ y ∈ₚ R₁) :
    B.act (Fin.last _) θ (p.src g f) x ~ B.act (Fin.last _) θ' (p.src g f) y ∈ₚ p.src R₂ R₀ := by
  cases p
  · exact (hB.act E₁ E₂ M.comap hθ hθ' d₁ d₂ r :)
  · exact (hB.act E₀ E₁ M.map hθ hθ' d₀ d₁ r :)

theorem Polarity.le {ℓ a b : Nat} (p : Polarity) (h₀ : ℓ ≤ a) (h₁ : ℓ ≤ b) : ℓ ≤ p.src a b := by
  cases p <;> assumption

theorem FamRetract.map_env {W V V₀ V₁ V₂ : World Ψ}
    (M : FamRetract Δ I A ℓ V₀ V₁ V₂ L₀ L₁ F₀ F₁ X Y Z f g)
    (E : Sig.BodyEnv Δ W V I A ℓ Γ ρ ρ')
    (p : Polarity) : ActEnv Δ I (p.src L₀ L₁) (p.src L₁ L₀) Γ ρ ρ (p.src F₀ F₁) (p.src F₁ F₀) Ψ
      (p.src f g) :=
  (E.act M.map.left).pick (E.act M.comap.left) p

theorem FamRetract.comap_env {W V V₀ V₁ V₂ : World Ψ}
    (M : FamRetract Δ I A ℓ V₀ V₁ V₂ L₀ L₁ F₀ F₁ X Y Z f g)
    (E : Sig.BodyEnv Δ W V I A ℓ Γ ρ ρ')
    (p : Polarity) : ActEnv Δ I (p.src L₁ L₀) (p.src L₀ L₁) Γ ρ ρ (p.src F₁ F₀) (p.src F₀ F₁) Ψ
      (p.src g f) :=
  (E.act M.comap.left).pick (E.act M.map.left) p

theorem Polarity.expand (p : Polarity) (h₀ : Saturated Δ Ψ T R₀) (h₁ : Saturated Δ Ψ T R₁)
    (hx : Δ ∣ Ψ ⊢ x ⇘ x' ∶ T) (r : x' ~ y ∈ₚ p.src R₀ R₁) : x ~ y ∈ₚ p.src R₀ R₁ := by
  cases p
  · exact h₀.expand hx r
  · exact h₁.expand hx r

public theorem Decode.expand_right {W : World Ψ} (d : Δ ⊨[W] T₁ ∼ T₂ ∈[ℓ] R)
    (hy : Δ ∣ Ψ ⊢ y ⇘ y' ∶ T₂)
    (r : x ~ y' ∈ₚ R) : x ~ y ∈ₚ R :=
  R.symm (d.symm.saturated.expand hy (R.symm r))

public theorem Decode.reduce_right {W : World Ψ} (d : Δ ⊨[W] T₁ ∼ T₂ ∈[ℓ] R)
    (hy : Δ ∣ Ψ ⊢ y ⇘ y' ∶ T₂)
    (r : x ~ y ∈ₚ R) : x ~ y' ∈ₚ R :=
  R.symm (d.symm.saturated.reduce hy (R.symm r))

theorem FamRetract.typed {Ψ : Ctx s m} {W V V₀ V₁ V₂ : World Ψ}
    (M : FamRetract Δ I A ℓ V₀ V₁ V₂ L₀ L₁ F₀ F₁ X Y Z f g)
    (hB : Δ ∣ Γ ⊢[p, I, ℓ] B) (E : Sig.BodyEnv Δ W V I A ℓ Γ ρ ρ')
    (hθ : (Subst.ren Ren.castSucc).comp θ = ρ) (hθ' : (Subst.ren Ren.castSucc).comp θ' = ρ')
    (d₀ : Δ ⊨[V₀] B.subst (ρ.inst F₀) ∼ B.subst (ρ'.inst F₀) ∈[k₀] R₀)
    (d₁ : Δ ⊨[V₁] B.subst (ρ.inst F₁) ∼ B.subst (ρ'.inst F₁) ∈[k₁] R₁)
    (d₂ : Δ ⊨[V₂] B.subst (ρ.inst F₀) ∼ B.subst (ρ'.inst F₀) ∈[k₂] R₂)
    (r : y ~ y ∈ₚ p.src R₀ R₂) (hw : w ~ B.act (Fin.last _) θ' (p.src f g) y ∈ₚ R₁)
    (hi : ∀ θ f (t : Tm s m),
      B.occurs (Fin.last _) = true → (B.act (Fin.last _) θ f t).IsIntro) :
    (Δ ∣ Ψ ⊢ y ∶ B.subst (ρ'.inst F₀)) ∧ (Δ ∣ Ψ ⊢ w ∶ B.subst (ρ.inst F₁)) ∧
      Δ ∣ Ψ ⊢ B.act (Fin.last _) θ (p.src g f) w ≡ₕ y ∶ B.subst (ρ.inst F₀) := by
  have ty : Δ ∣ Ψ ⊢ y ∶ B.subst (ρ'.inst F₀) := by simpa using p.typed d₀.symm d₂.symm r
  have tw := d₁.saturated.escape hw
  have hz : Δ ∣ Ψ ⊢ B.act (Fin.last _) θ (p.src g f) w ≡ y ∶ B.subst (ρ.inst F₀) := by
    refine .trans ?_ ((Positive.act_cancel _ hB (E.symm.act M.map.left)
      (E.symm.act M.comap.left) M.map.le₀ M.map.le₁ M.retract θ' hθ' ty).conv d₀.escape.symm)
    cases p
    · exact M.comap.congr E.conv hB hθ hθ' tw
    · exact M.map.congr E.conv hB hθ hθ' tw
  exact ⟨ty, tw.wf_left, hz, (d₁.saturated.whnf hw).act hz.wf_left (hi _ _ _),
    by simpa using p.whnf d₀.saturated d₂.saturated r⟩

public theorem PositiveIn.cancel (hB : PositiveIn Δ W I ℓ Γ p B)
    (E₀ : Sig.BodyEnv Δ W V₀ I A ℓ Γ ρ ρ')
    (E₁ : Sig.BodyEnv Δ W V₁ I A ℓ Γ ρ ρ') (E₂ : Sig.BodyEnv Δ W V₂ I A ℓ Γ ρ ρ')
    (M : FamRetract Δ I A ℓ V₀ V₁ V₂ L₀ L₁ F₀ F₁ X Y Z f g)
    (hθ : (Subst.ren Ren.castSucc).comp θ = ρ) (hθ' : (Subst.ren Ren.castSucc).comp θ' = ρ')
    (d₀ : Δ ⊨[V₀] B.subst (ρ.inst F₀) ∼ B.subst (ρ'.inst F₀) ∈[k₀] R₀)
    (d₁ : Δ ⊨[V₁] B.subst (ρ.inst F₁) ∼ B.subst (ρ'.inst F₁) ∈[k₁] R₁)
    (d₂ : Δ ⊨[V₂] B.subst (ρ.inst F₀) ∼ B.subst (ρ'.inst F₀) ∈[k₂] R₂)
    (r : y ~ y ∈ₚ p.src R₀ R₂) (hw : w ~ B.act (Fin.last _) θ' (p.src f g) y ∈ₚ R₁) :
    B.act (Fin.last _) θ (p.src g f) w ~ y ∈ₚ p.src R₂ R₀ := by
  induction hB generalizing R₀ R₁ R₂ w y with
  | leaf _ vC =>
    simp at d₀ d₁ d₂ hw ⊢
    obtain rfl := E₀.leaf_eq E₁ vC d₀ d₁
    obtain rfl := E₀.leaf_eq E₂ vC d₀ d₂
    simpa using hw
  | family _ va =>
    simp at d₀ d₁ d₂
    obtain rfl := d₀.left_eq (M.map.dom _ _ (E₀.index_rel va))
    obtain rfl := d₁.left_eq (M.map.cod _ _ (E₀.index_rel va))
    obtain rfl := d₂.left_eq (M.comap.cod _ _ (E₀.index_rel va))
    simpa [Polarity.src, hθ] using M.cancel _ _ _ _ (E₀.index_rel va) r
      (by simpa [Polarity.src, hθ'] using hw)
  | @pi _ _ _ q _ hC vC hB ih =>
    obtain ⟨ty, tw, tz⟩ := M.typed (.pi hC hB.positive) E₀ hθ hθ' d₀ d₁ d₂ r hw
      (Tm.act_pi_intro _ _)
    simp at d₀ d₁ d₂ tw ty
    obtain ⟨_, F, dom₀, cod₀, rfl⟩ := d₀.pi_inv
    obtain ⟨_, _, dom₁, cod₁, rfl⟩ := d₁.pi_inv
    obtain ⟨_, H, dom₂, cod₂, rfl⟩ := d₂.pi_inv
    obtain rfl := E₀.leaf_eq E₁ vC dom₀ dom₁
    obtain rfl := E₀.leaf_eq E₂ vC dom₀ dom₂
    simp [-Tm.act] at r tz ⊢
    refine ⟨tz, fun z z' rz => ?_⟩
    have e₀ := cod₀ z z' rz
    have e₁ := cod₁ z z' rz
    have e₂ := cod₂ z z' rz
    simp at e₀ e₁ e₂
    have bw := Positive.act_pi hC hB.positive (M.comap_env E₀ q) (q.le M.map.le₁ M.map.le₀)
      (q.le M.map.le₀ M.map.le₁) hθ (t := w) (by simpa using tw)
      (dom₀.saturated.escape rz).wf_left
    have hy := Positive.act_pi hC hB.positive (M.map_env E₀.symm q) (q.le M.map.le₀ M.map.le₁)
      (q.le M.map.le₁ M.map.le₀) hθ' (t := y) (by simpa using ty)
      (dom₀.symm.saturated.escape rz).wf_right
    refine q.expand e₂.saturated e₀.saturated (by simpa [-Tm.act] using bw)
      (ih (θ' := θ'.extend z') (E₀.cons hC vC dom₀ rz) (E₁.cons hC vC dom₁ rz)
        (E₂.cons hC vC dom₂ rz)
        (by simp [hθ])
        (by simp [hθ']) e₀ e₁ e₂ ?_ (e₁.reduce_right (by simpa [-Tm.act] using hy) (hw.2 z z' rz)))
    rw [F.congr rz, H.congr rz]
    exact r.2 z' z' (PER.refl_right _ rz)
  | @sigma _ _ _ q _ hC vC hB ih =>
    obtain ⟨ty, tw, tz⟩ := M.typed (.sigma hC hB.positive) E₀ hθ hθ' d₀ d₁ d₂ r hw
      (Tm.act_sigma_intro _ _)
    simp at d₀ d₁ d₂ tw ty
    obtain ⟨_, F, dom₀, cod₀, rfl⟩ := d₀.sigma_inv
    obtain ⟨_, G, dom₁, cod₁, rfl⟩ := d₁.sigma_inv
    obtain ⟨_, H, dom₂, cod₂, rfl⟩ := d₂.sigma_inv
    obtain rfl := E₀.leaf_eq E₁ vC dom₀ dom₁
    obtain rfl := E₀.leaf_eq E₂ vC dom₀ dom₂
    simp [-Tm.act] at r tz ⊢
    have bw := Positive.act_sigma hC hB.positive (M.comap_env E₀ q) (q.le M.map.le₁ M.map.le₀)
      (q.le M.map.le₀ M.map.le₁) hθ (t := w) (by simpa using tw)
    have hy := Positive.act_sigma hC hB.positive (M.map_env E₀.symm q) (q.le M.map.le₀ M.map.le₁)
      (q.le M.map.le₁ M.map.le₀) hθ' (t := y) (by simpa using ty)
    have r₁ := dom₀.reduce_right hy.1 hw.2.1
    have h := dom₀.saturated.expand bw.1 (PER.refl_left _ r₁)
    have e₀ := cod₀ _ _ r₁
    have e₁ := cod₁ _ _ r₁
    have e₂ := cod₂ _ _ r₁
    simp at e₀ e₁ e₂
    refine ⟨tz, dom₀.saturated.expand bw.1 r₁, ?_⟩
    rw [F.congr h, H.congr h]
    refine q.expand e₂.saturated e₀.saturated (by simpa [-Tm.act] using bw.2)
      (ih (θ' := θ'.extend (pr₁ y)) (E₀.cons hC vC dom₀ r₁) (E₁.cons hC vC dom₁ r₁)
        (E₂.cons hC vC dom₂ r₁)
        (by simp [hθ])
        (by simp [hθ']) e₀ e₁ e₂ ?_ (e₁.reduce_right (by simpa [-Tm.act] using hy.2) hw.2.2))
    rw [F.congr r₁, H.congr r₁]
    exact r.2.2
  | @arr _ B₁ _ q B₂ hB₁ hB₂ ih₁ ih₂ =>
    obtain ⟨ty, tw, tz⟩ := M.typed (.arr hB₁.positive hB₂.positive) E₀ hθ hθ' d₀ d₁ d₂ r hw
      (Tm.act_pi_intro _ _)
    simp at d₀ d₁ d₂ tw ty
    obtain ⟨_, F, dom₀, cod₀, rfl⟩ := d₀.pi_inv
    obtain ⟨_, G, dom₁, cod₁, rfl⟩ := d₁.pi_inv
    obtain ⟨_, H, dom₂, cod₂, rfl⟩ := d₂.pi_inv
    simp [-Tm.act] at r tz ⊢
    refine ⟨tz, fun z z' rz => ?_⟩
    have ru := hB₁.act_map E₀ E₁ E₂ M hθ hθ' dom₀ dom₁ dom₂ (by simpa using rz)
    have rv := hB₁.act_comap E₀ E₁ E₂ M hθ hθ' dom₀ dom₁ dom₂ ru
    have rc := ih₁ E₀ E₁ E₂ hθ hθ' dom₀ dom₁ dom₂ (y := z') (by simpa using PER.refl_right _ rz) ru
    have rv := PER.trans _ (PER.symm _ rv) rc
    simp [-Tm.act] at ru rv
    have ry := r.2 _ _ rv
    have e₀ := cod₀ _ _ (q.rel_src rv rz)
    have e₁ := cod₁ _ _ ru
    have e₂ := cod₂ _ _ (q.rel_src rz rv)
    simp [-Tm.act] at e₀ e₁ e₂
    have m := fun {a b} hab => hB₂.act_map (x := a) (y := b) E₀ E₁ E₂ M hθ hθ' e₀ e₁ e₂
      (by simpa [-Tm.act] using hab)
    have bw := Positive.act_arr hB₁.positive hB₂.positive (M.comap_env E₀ q)
      (q.le M.map.le₁ M.map.le₀) (q.le M.map.le₀ M.map.le₁) hθ (t := w)
      (by simpa using tw) (by simpa using (q.typed dom₂ dom₀ rz).wf_left)
    have hy := Positive.act_arr hB₁.positive hB₂.positive (M.map_env E₀.symm q)
      (q.le M.map.le₀ M.map.le₁) (q.le M.map.le₁ M.map.le₀) hθ' (t := y) (by simpa using ty)
      (by simpa using (dom₁.symm.saturated.escape ru).wf_right)
    simp [-Tm.act] at bw hy
    have h := ih₂ E₀ E₁ E₂ hθ hθ' e₀ e₁ e₂
      (by simpa [-Tm.act] using PER.refl_right _ ry) (PER.trans _ (e₁.reduce_right hy (hw.2 _ _ ru))
        (PER.trans _ (PER.symm _ (m (PER.refl_left _ ry))) (m ry)))
    simpa [-Tm.act] using q.expand e₂.saturated e₀.saturated bw h
  | @prod _ _ q _ _ hB₁ hB₂ ih₁ ih₂ =>
    obtain ⟨ty, tw, tz⟩ := M.typed (.prod hB₁.positive hB₂.positive) E₀ hθ hθ' d₀ d₁ d₂ r hw
      (Tm.act_sigma_intro _ _)
    simp at d₀ d₁ d₂ tw ty
    obtain ⟨_, F, dom₀, cod₀, rfl⟩ := d₀.sigma_inv
    obtain ⟨_, G, dom₁, cod₁, rfl⟩ := d₁.sigma_inv
    obtain ⟨_, H, dom₂, cod₂, rfl⟩ := d₂.sigma_inv
    simp [-Tm.act] at r tz ⊢
    have bw := Positive.act_prod hB₁.positive hB₂.positive (M.comap_env E₀ q)
      (q.le M.map.le₁ M.map.le₀) (q.le M.map.le₀ M.map.le₁) hθ (t := w)
      (by simpa using tw)
    have hy := Positive.act_prod hB₁.positive hB₂.positive (M.map_env E₀.symm q)
      (q.le M.map.le₀ M.map.le₁) (q.le M.map.le₁ M.map.le₀) hθ' (t := y) (by simpa using ty)
    simp [-Tm.act] at bw hy
    have rw₁ := ih₁ E₀ E₁ E₂ hθ hθ' dom₀ dom₁ dom₂ r.2.1 (dom₁.reduce_right hy.1 hw.2.1)
    have h := q.expand dom₂.saturated dom₀.saturated bw.1 rw₁
    have e₀ := cod₀ _ _ (q.rel_src r.2.1 h)
    have e₁ := cod₁ _ _ hw.2.1
    have e₂ := cod₂ _ _ (q.rel_src h r.2.1)
    simp [-Tm.act] at e₀ e₁ e₂
    have h' := q.expand e₂.saturated e₀.saturated bw.2 (ih₂ E₀ E₁ E₂ hθ hθ' e₀ e₁ e₂
      (by simpa [-Tm.act] using r.2.2) (e₁.reduce_right hy.2 hw.2.2))
    exact ⟨tz, h, by simpa [-Tm.act] using h'⟩

public theorem Sig.graph_env (hΔ : ⊢ Δ) (c : Fin _)
    (hP : Δ ∣ Ψ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 q)
    (hr : Δ ∣ Ψ ⊢ r ∶ Π̶ Δ[c].indexTy (Π̶ (μ c # 0) P)) (h : Δ ∣ Ψ ⊨ ρ ≡ ρ' ∶ Γ) :
    ActEnv Δ Δ[c].index Δ[c].level (max Δ[c].level q) Γ ρ ρ' (ƛ (μ c # 0)) (Δ[c].total P) Ψ
      ⸨ # 0 , ⇡ ⇡ r # 1 # 0 ⸩ where
  toDefEqSubst := h
  index := ⟨_, Sig.indexTy_typed hΔ c _⟩
  fam₀ := Sig.mu_fam hΔ c Ψ
  fam₁ := Sig.total_fam hΔ c hP
  map hπ ha hu := by
    have hP' := DefEq.subst hP hπ.lift.lift
    have hu' := hu.conv (by simpa using Sig.mu_app c ha.wf_left)
    have hr' := hr.subst hπ
    simp at hP' hr'
    have ht := Sig.total_app c hP' ha.wf_left
    have hv := DefEq.app (DefEq.app hr' ha) (by simpa [Tm.subst1] using hu')
    simp at ht ⊢
    refine (DefEq.pair (DefEq.mu ha.wf_left)
      (by simpa using DefEq.subst hP' (Subst.WellTyped.single ha.wf_left).lift) hu' ?_).conv ht.symm
    simpa using hv

theorem Subst.id_weaken : (Subst.id : Subst n n s).weaken = Subst.ren Ren.succ := rfl

public theorem ActEnv.congr_self (hE : ActEnv Δ I L₀ L₁ Γ₀ ρ₀ ρ₀ F₀ F₁ Ψ f)
    (h₀ : ℓ ≤ L₀) (h₁ : ℓ ≤ L₁)
    (hI : ∀ {n} (Γ : Ctx _ n), ∃ q, Δ ∣ Γ ⊢ I.ofClosed ∶ 𝓤 q) : ActCongr Δ Ψ I ℓ F₀ F₁ f f :=
  fun h hB hθ hθ' hx => Positive.act_congr _ _ hB
    ⟨h, hI _, hE.fam₀, hE.fam₁, hE.map⟩ h₀ h₁ _ _ hθ hθ' hx

theorem Sig.graph_act (hΔ : ⊢ Δ) (hΨ : Δ ⊢ Ψ) (c : Fin _)
    (hP : Δ ∣ Ψ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 q)
    (hr : Δ ∣ Ψ ⊢ r₁ ≡ r₂ ∶ Π̶ Δ[c].indexTy (Π̶ (μ c # 0) P)) (h : Δ ∣ Ψ ⊨ ρ ≡ ρ' ∶ Γ)
    (hB : Δ ∣ Γ ⊢[p, Δ[c].index, Δ[c].level] B) (hθ : (Subst.ren Ren.castSucc).comp θ = ρ)
    (hx : Δ ∣ Ψ ⊢ x ∶ B.subst (ρ.inst (p.src (ƛ (μ c # 0)) (Δ[c].total P)))) :
    Δ ∣ Ψ ⊢ B.act (Fin.last _) θ ⸨ # 0 , ⇡ ⇡ r₁ # 1 # 0 ⸩ x ≡ B.act (Fin.last _) θ ⸨ # 0 , ⇡ ⇡ r₂ # 1 # 0 ⸩ x ∶ B.subst (ρ.inst (p.src (Δ[c].total P) (ƛ (μ c # 0)))) := by
  have hR := DefEq.pi (Sig.indexTy_typed hΔ c Ψ) (.pi (.family_typed Ψ c) hP)
  have hΨR : Δ ⊢ Ψ ∷ Π̶ Δ[c].indexTy (Π̶ (μ c # 0) P) := .cons hΨ hR
  have hP' := hP.subst (Subst.WellTyped.id.weaken (υ := Π̶ Δ[c].indexTy (Π̶ (μ c # 0) P))).lift.lift
  have hv := DefEq.var (Δ := Δ) (.here (Γ := Ψ) (τ := Π̶ Δ[c].indexTy (Π̶ (μ c # 0) P)))
  rw [Tm.weaken, Tm.rename_eq_subst, ← Subst.id_weaken] at hv
  simp at hP' hv
  have e : Δ[c].total (P.subst Subst.id.weaken.lift.lift) = ⇡ (Δ[c].total P) := by
    simp [← Decl.total_subst, Tm.subst_weaken, Tm.subst_id]
  have hE := Sig.graph_env hΔ c hP' hv (DefEqSubst.refl h.ctx h.left.weaken)
  rw [e, show (ƛ (μ c # 0) : Tm _ (_ + 1)) = ⇡ (ƛ (μ c # 0)) from rfl] at hE
  have hx' := hx.weaken (υ := Π̶ Δ[c].indexTy (Π̶ (μ c # 0) P))
  have ha := Positive.act_congr _ _ hB hE le_rfl (le_max_left _ _) θ.weaken θ.weaken (by simp [hθ])
    (by simp [hθ]) (t := ⇡ x) (t' := ⇡ x) (by simpa using hx')
  have hT := (ha.type_wf hΔ hΨR).choose_spec
  have hs := DefEq.subst_congr hΨR hT ha (.single hr.wf_left) (.single hr.wf_right) fun hx => ?_
  · simpa using hs
  · rcases hx.inv rfl with ⟨rfl, rfl⟩ | ⟨_, _, rfl, rfl, hy⟩
    · simpa using hr
    · simpa using DefEq.var hy

public theorem Sig.graph_congr (hΔ : ⊢ Δ) (hΨ : Δ ⊢ Ψ) (c : Fin _)
    (hP : Δ ∣ Ψ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 q)
    (hr : Δ ∣ Ψ ⊢ r₁ ≡ r₂ ∶ Π̶ Δ[c].indexTy (Π̶ (μ c # 0) P)) :
    ActCongr Δ Ψ Δ[c].index Δ[c].level (ƛ (μ c # 0)) (Δ[c].total P) ⸨ # 0 , ⇡ ⇡ r₁ # 1 # 0 ⸩
      ⸨ # 0 , ⇡ ⇡ r₂ # 1 # 0 ⸩ :=
  fun h hB hθ hθ' hx => (Sig.graph_act hΔ hΨ c hP hr h hB hθ hx.wf_left).trans
    (Positive.act_congr _ _ hB (Sig.graph_env hΔ c hP hr.wf_right h) le_rfl (le_max_left _ _) _ _ hθ
      hθ' hx)

theorem Tm.single_lift_subst1 (t : Tm s (n + 2)) (x y : Tm s n) :
    (t.subst (Subst.single x).lift) [/ y ] = t [/ x , y ] := by
  rw [Tm.subst_lift_subst1]
  rfl

@[expose]
public noncomputable def Sig.val (Δ : Sig s) (Ψ : Ctx s m) (S : Set (Fin s)) (c : Fin s)
    (i : Tm s m) :
    PER (Tm s m) :=
  ValRel Δ Ψ (μ c i) (Sig.fix Δ c (Sig.stage Δ Ψ S c) i)

public theorem Sig.Sound.mu (h : Sig.Sound Δ Ψ S c)
    (r : i ~ i' ∈ₚ Sig.index Δ Ψ S c) :
    Δ ⊨[Sig.world Δ Ψ S] μ c i ∼ μ c i' ∈[Δ[c].level] Sig.val Δ Ψ S c i :=
  Decode.mu (Sig.world_apply Δ Ψ h.mem) (h.index_typed r) r

public theorem Sig.Sound.val_ctor (h : Sig.Sound Δ Ψ S c) (k : Fin Δ[c].arity)
    (r : i ~ i' ∈ₚ Sig.index Δ Ψ S c)
    (m : u ~ v ∈ₚ Decode.per Δ (Sig.world Δ Ψ S) (Sig.bodyVal Δ c k i) (Sig.bodyVal Δ c k i')) :
    Tm.ctor c k u ~ Tm.ctor c k v ∈ₚ Sig.val Δ Ψ S c i := by
  have hi := PER.refl_left _ r
  obtain ⟨_, d⟩ := h.bodyVal_world k r
  obtain ⟨_, d'⟩ := h.bodyVal_world k hi
  obtain rfl := d.left_eq d'
  rw [d.per_eq] at m
  have e := DefEq.ctor (h.index_typed hi) (d.saturated.escape m)
  exact ⟨_, _, .rfl e.wf_left, .rfl e.wf_right, e, .inl ⟨.ctor _ _ _, .ctor _ _ _,
    h.fix_intro k hi (d'.per_eq ▸ m)⟩⟩

public theorem Sig.Sound.fix_val (h : Sig.Sound Δ Ψ S c)
    (hi : i ~ i ∈ₚ Sig.index Δ Ψ S c)
    (r : x ~ y ∈ₚ Sig.fix Δ c (Sig.stage Δ Ψ S c) i) : x ~ y ∈ₚ Sig.val Δ Ψ S c i := by
  obtain ⟨k, u, v, rfl, rfl, m⟩ := h.fix_cases r
  exact h.val_ctor k hi m

public structure Sig.MotiveData (Δ : Sig s) (Ψ : Ctx s m) (S : Set (Fin s)) (c : Fin s)
    (P : Tm s (m + 2))
    (ℓ : Nat) : Prop where
  sound : Sig.Sound Δ Ψ S c
  motive : Δ ∣ Ψ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ
  motive_rel : ∀ {i i' x y}, i ~ i' ∈ₚ Sig.index Δ Ψ S c → x ~ y ∈ₚ Sig.val Δ Ψ S c i →
    ∃ R, Δ ⊨[Sig.world Δ Ψ S] P [/ i , x ] ∼ P [/ i' , y ] ∈[ℓ] R

public structure Sig.ElimData (Δ : Sig s) (Ψ : Ctx s m) (S : Set (Fin s)) (c : Fin s)
    (P : Tm s (m + 2)) (ℓ : Nat)
    (e : Bool → Fin Δ[c].arity → Tm s (m + 2)) : Prop extends Sig.MotiveData Δ Ψ S c P ℓ where
  methods : ∀ a b k,
    Δ ∣ Ψ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ e a k ≡ e b k ∶ Δ[c].methodTy k P
  method_rel : ∀ a b k {i i' u v R}, i ~ i' ∈ₚ Sig.index Δ Ψ S c →
    (Δ ⊨[Sig.world Δ Ψ S] Δ[c].body k [/ Δ[c].total P , i ] ∼ Δ[c].body k [/ Δ[c].total P , i' ] ∈[max Δ[c].level ℓ] R) →
    u ~ v ∈ₚ R → ∃ ℓ' R',
      (Δ ⊨[Sig.world Δ Ψ S] Δ[c].methodTy k P [/ i , u ] ∼ Δ[c].methodTy k P [/ i' , v ] ∈[ℓ'] R') ∧
      e a k [/ i , u ] ~ e b k [/ i' , v ] ∈ₚ R'

theorem Sig.MotiveData.per_congr (h : Sig.MotiveData Δ Ψ S c P ℓ) (r : i ~ i' ∈ₚ Sig.index Δ Ψ S c)
    (hx : x' ~ x ∈ₚ Sig.val Δ Ψ S c i) (hy : x ~ y ∈ₚ Sig.val Δ Ψ S c i)
    (hz : y ~ y' ∈ₚ Sig.val Δ Ψ S c i) :
    Decode.per Δ (Sig.world Δ Ψ S) (P [/ i , x ]) (P [/ i' , y ]) =
      Decode.per Δ (Sig.world Δ Ψ S) (P [/ i , x' ]) (P [/ i' , y' ]) := by
  obtain ⟨_, d⟩ := h.motive_rel r hy
  obtain ⟨_, d₁⟩ := h.motive_rel r (PER.trans _ hx hy)
  obtain ⟨_, d₂⟩ := h.motive_rel r (PER.trans _ hx (PER.trans _ hy hz))
  exact d.per_eq.trans ((d.right_eq d₁).trans ((d₁.left_eq d₂).trans d₂.per_eq.symm))

theorem Sig.total_congr (hΔ : ⊢ Δ) (c : Fin _) (h : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ≡ Q ∶ 𝓤 ℓ) :
    Δ ∣ Γ ⊢ Δ[c].total P ≡ Δ[c].total Q ∶ Π̶ Δ[c].indexTy (𝓤 (max Δ[c].level ℓ)) :=
  .lam .u (Sig.indexTy_typed hΔ c Γ) (.sigma (.family_typed Γ c) h)

theorem Sig.Sound.total {Ψ : Ctx s m} (h : Sig.Sound Δ Ψ S c)
    (hP : Δ ∣ Ψ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ≡ Q ∶ 𝓤 ℓ)
    (hrel : ∀ {i i' x y}, i ~ i' ∈ₚ Sig.index Δ Ψ S c → x ~ y ∈ₚ Sig.val Δ Ψ S c i →
      ∃ R, Δ ⊨[Sig.world Δ Ψ S] P [/ i , x ] ∼ Q [/ i' , y ] ∈[ℓ] R)
    (r : i ~ i' ∈ₚ Sig.index Δ Ψ S c) :
    ∃ F : Sig.val Δ Ψ S c i →ₚ PER (Tm s m),
      (Δ ⊨[Sig.world Δ Ψ S] Δ[c].total P i ∼ Δ[c].total Q i' ∈[max Δ[c].level ℓ]
        SigmaRel Δ Ψ (Σ̶ (μ c i) (P.subst (Subst.single i).lift)) (Sig.val Δ Ψ S c i) F) ∧
      ∀ x y, x ~ y ∈ₚ Sig.val Δ Ψ S c i →
        Δ ⊨[Sig.world Δ Ψ S] P [/ i , x ] ∼ Q [/ i' , y ] ∈[max Δ[c].level ℓ] F x := by
  have hi := h.index_typed r
  have t₁ := Sig.total_app c hP.wf_left hi.wf_left
  have t₂ := Sig.total_app c hP.wf_right hi.wf_right
  have t := DefEq.app (Sig.total_congr h.wf c hP) hi
  obtain ⟨F, d, hF⟩ := Decode.sigma (υ₁ := P.subst (Subst.single i).lift)
    (υ₂ := Q.subst (Subst.single i').lift) ((h.mu r).cumul (le_max_left _ ℓ))
    (fun x y m => (hrel r m).imp fun _ d => by
      simpa [Tm.single_lift_subst1] using d.cumul (le_max_right Δ[c].level _))
    (t₁.symm.trans (t.trans t₂))
  refine ⟨F, Decode.expand₂ (.step t₁ ?_) (.step t₂ ?_) d, by
    simpa [Tm.single_lift_subst1] using hF⟩ <;> exact .appLam _ _

public theorem Sig.Sound.bodyVal_total (h : Sig.Sound Δ Ψ S c)
    (hP : Δ ∣ Ψ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ≡ Q ∶ 𝓤 ℓ)
    (hrel : ∀ {i i' x y}, i ~ i' ∈ₚ Sig.index Δ Ψ S c → x ~ y ∈ₚ Sig.val Δ Ψ S c i →
      ∃ R, Δ ⊨[Sig.world Δ Ψ S] P [/ i , x ] ∼ Q [/ i' , y ] ∈[ℓ] R)
    (k : Fin Δ[c].arity) (r : i ~ i' ∈ₚ Sig.index Δ Ψ S c) :
    ∃ R,
      Δ ⊨[Sig.world Δ Ψ S] Δ[c].body k [/ Δ[c].total P , i ] ∼ Δ[c].body k [/ Δ[c].total Q , i' ] ∈[max Δ[c].level ℓ] R := by
  obtain ⟨T, hT⟩ := Decode.fam fun i i' r => (h.total hP hrel r).elim fun F d => ⟨_, d.1⟩
  simpa [Sig.body_inst] using (h.body k).decode (h.env (Sig.above_world Δ Ψ S c) r)
    (Sig.total_congr h.wf c hP) hT (le_max_left _ _)

theorem Sig.MotiveData.fam {Ψ : Ctx s m} (h : Sig.MotiveData Δ Ψ S c P ℓ) :
    ∃ T : Sig.index Δ Ψ S c →ₚ PER (Tm s m),
      (∀ i i', i ~ i' ∈ₚ Sig.index Δ Ψ S c →
        Δ ⊨[Sig.world Δ Ψ S] Δ[c].total P i ∼ Δ[c].total P i' ∈[max Δ[c].level ℓ] T i) ∧
      ∀ i, i ~ i ∈ₚ Sig.index Δ Ψ S c → ∃ F : Sig.val Δ Ψ S c i →ₚ PER (Tm s m),
        T i = SigmaRel Δ Ψ (Σ̶ (μ c i) (P.subst (Subst.single i).lift)) (Sig.val Δ Ψ S c i) F ∧
        ∀ x y, x ~ y ∈ₚ Sig.val Δ Ψ S c i →
          Δ ⊨[Sig.world Δ Ψ S] P [/ i , x ] ∼ P [/ i , y ] ∈[max Δ[c].level ℓ] F x := by
  obtain ⟨T, hT⟩ := Decode.fam fun i i' r =>
    (h.sound.total h.motive h.motive_rel r).elim fun F d => ⟨_, d.1⟩
  refine ⟨T, hT, fun i hi => ?_⟩
  obtain ⟨F, d, hF⟩ := h.sound.total h.motive h.motive_rel hi
  exact ⟨F, (hT i i hi).left_eq d, hF⟩

theorem Sig.MotiveData.pair_rel {Ψ : Ctx s m}
    {F : Sig.val Δ Ψ S c i →ₚ PER (Tm s m)} (h : Sig.MotiveData Δ Ψ S c P ℓ)
    (r : i ~ i' ∈ₚ Sig.index Δ Ψ S c)
    (hF : ∀ x y, x ~ y ∈ₚ Sig.val Δ Ψ S c i → Δ ⊨[Sig.world Δ Ψ S] P [/ i , x ] ∼ P [/ i , y ] ∈[max Δ[c].level ℓ] F x)
    (m : x ~ y ∈ₚ Sig.val Δ Ψ S c i)
    (hp : p ~ q ∈ₚ Decode.per Δ (Sig.world Δ Ψ S) (P [/ i , x ]) (P [/ i' , y ])) :
    ⸨ x , p ⸩ ~ ⸨ y , q ⸩ ∈ₚ SigmaRel Δ Ψ (Σ̶ (μ c i) (P.subst (Subst.single i).lift)) (Sig.val Δ Ψ S c i) F := by
  obtain ⟨_, d⟩ := h.motive_rel r m
  have d' := hF x y m
  obtain rfl := d.left_eq d'
  rw [d.per_eq] at hp
  have hi := (h.sound.index_typed r).wf_left
  have dm := h.sound.mu (PER.refl_left _ r)
  have tm := dm.saturated.escape m
  have tp := d.saturated.escape hp
  have tq := tp.wf_right.conv d'.escape
  have hU := h.motive.subst (Subst.WellTyped.single hi).lift
  rw [← Tm.single_lift_subst1] at tp tq
  have bx := Reduces.step (.fstβ tm.wf_left tp.wf_left) (.fstPair x p)
  have hy := Reduces.step (.fstβ tm.wf_right tq) (.fstPair y q)
  have b₂ := Reduces.step (.sndβ tm.wf_left tp.wf_left) (.sndPair x p)
  have c₂ := Reduces.step (.sndβ tm.wf_right tq) (.sndPair y q)
  rw [Tm.single_lift_subst1] at b₂ c₂
  refine ⟨.intro (.pair dm.escape hU tm tp) (.pair _ _) (.pair _ _),
    dm.saturated.expand₂ bx hy m, ?_⟩
  rw [F.congr (dm.saturated.expand bx (PER.refl_left _ m))]
  exact d'.saturated.expand₂ b₂ (c₂.conv d'.escape.symm) hp

theorem Sig.ElimData.recursor_red (h : Sig.ElimData Δ Ψ S c P ℓ e) (a : Bool)
    (hi : Δ ∣ Ψ ⊢ i ∶ Δ[c].indexTy) (hx : Δ ∣ Ψ ⊢ x ∶ μ c i) :
    Δ ∣ Ψ ⊢ Δ[c].recursor (e a) i x ⇘ Tm.elim c Δ[c].arity (e a) i x ∶ P [/ i , x ] := by
  refine ⟨.head (.appFun (.appLam _ _)) (.single ?_), .recursor_app h.motive (h.methods a a) hi hx⟩
  exact Tm.recursor_body c (e a) i x ▸ .appLam _ _

noncomputable def Sig.ElimData.pred {Δ : Sig s} {e : Bool → Fin Δ[c].arity → Tm s (m + 2)}
    (h : Sig.ElimData Δ Ψ S c P ℓ e) : Sig.index Δ Ψ S c →ₚ PER (Tm s m) where
  toFun i :=
    { rel x y := x ~ y ∈ₚ Sig.fix Δ c (Sig.stage Δ Ψ S c) i ∧ ∀ a b i₀ i₁,
        i ~ i₀ ∈ₚ Sig.index Δ Ψ S c → i ~ i₁ ∈ₚ Sig.index Δ Ψ S c →
        Tm.elim c Δ[c].arity (e a) i₀ x ~ Tm.elim c Δ[c].arity (e b) i₁ y ∈ₚ Decode.per Δ (Sig.world Δ Ψ S) (P [/ i₀ , x ]) (P [/ i₁ , y ])
      sym := ⟨fun x y ⟨m, hm⟩ => ⟨PER.symm _ m, fun a b i₀ i₁ r₀ r₁ => by
        have hi := PER.trans _ (PER.symm _ r₁) r₀
        obtain ⟨_, d⟩ := h.motive_rel hi (h.sound.fix_val (PER.refl_left _ hi)
          (PERRespND.congr (Sig.fix Δ c _) r₁ ▸ m))
        rw [d.symm.per_eq]
        exact PER.symm _ (d.per_eq ▸ hm b a i₁ i₀ r₁ r₀)⟩⟩
      tra := ⟨fun x y z ⟨m, hm⟩ ⟨m', hm'⟩ => ⟨PER.trans _ m m', fun a b i₀ i₁ r₀ r₁ => by
        have hi := PER.trans _ (PER.symm _ r₀) r₁
        have hv := fun {x y} (m : x ~ y ∈ₚ Sig.fix Δ c (Sig.stage Δ Ψ S c) i) =>
          h.sound.fix_val (PER.refl_left _ hi) (PERRespND.congr (Sig.fix Δ c _) r₀ ▸ m)
        obtain ⟨_, d₁⟩ := h.motive_rel (PER.refl_left _ hi) (hv m)
        obtain ⟨_, d₂⟩ := h.motive_rel hi (hv m')
        obtain ⟨_, d₃⟩ := h.motive_rel hi (hv (PER.trans _ m m'))
        obtain rfl := d₁.left_eq d₃
        obtain rfl := d₁.mid_eq d₂
        rw [d₃.per_eq]
        exact PER.trans _ (d₁.per_eq ▸ hm a a i₀ i₀ r₀ r₀) (d₂.per_eq ▸ hm' a b i₀ i₁ r₀ r₁)⟩⟩ }
  respCarrier _ _ _ := rfl
  respRelation i i' r := PER.ext <| funext₂ fun x y => propext
    ⟨fun ⟨m, hm⟩ => ⟨PERRespND.congr (Sig.fix Δ c _) r ▸ m, fun a b i₀ i₁ r₀ r₁ =>
      hm a b i₀ i₁ (PER.trans _ r r₀) (PER.trans _ r r₁)⟩,
    fun ⟨m, hm⟩ => ⟨PERRespND.congr (Sig.fix Δ c _) r ▸ m, fun a b i₀ i₁ r₀ r₁ =>
      hm a b i₀ i₁ (PER.trans _ (PER.symm _ r) r₀) (PER.trans _ (PER.symm _ r) r₁)⟩⟩

theorem Sig.ElimData.pred_rel (h : Sig.ElimData Δ Ψ S c P ℓ e) (a b : Bool)
    (r : i ~ i' ∈ₚ Sig.index Δ Ψ S c) (m : x ~ y ∈ₚ ValRel Δ Ψ (μ c i) (h.pred i)) :
    x ~ y ∈ₚ Sig.val Δ Ψ S c i ∧
      Tm.elim c Δ[c].arity (e a) i x ~ Tm.elim c Δ[c].arity (e b) i' y ∈ₚ Decode.per Δ (Sig.world Δ Ψ S) (P [/ i , x ]) (P [/ i' , y ]) := by
  obtain ⟨v, w, hx, hy, te, m⟩ := m
  have hi := PER.refl_left _ r
  have dm := h.sound.mu r
  have ti := h.sound.index_typed r
  have hy' := hy.conv dm.escape
  rcases m with ⟨-, -, m, hm⟩ | ⟨nv, nw⟩
  · have mv := h.sound.fix_val hi m
    have mx := dm.saturated.expand hx (PER.refl_left _ mv)
    have my := dm.saturated.expand hy (PER.refl_right _ mv)
    have mxy := PER.trans _ mx (PER.trans _ mv (PER.symm _ my))
    obtain ⟨_, d⟩ := h.motive_rel r mxy
    have hm := hm a b i i' hi r
    rw [h.per_congr r mx mv (PER.symm _ my), d.per_eq] at hm
    rw [d.per_eq]
    exact ⟨mxy, Decode.elim_expand d (.elim h.motive (h.methods a a) ti.wf_left hx)
      (.elim h.motive (h.methods b b) ti.wf_right hy') hm⟩
  · have mxy : x ~ y ∈ₚ Sig.val Δ Ψ S c i := ⟨v, w, hx, hy, te, .inr ⟨nv, nw⟩⟩
    obtain ⟨_, d⟩ := h.motive_rel r mxy
    rw [d.per_eq]
    exact ⟨mxy, d.neutral_expand (.elim h.motive (h.methods a a) ti.wf_left hx)
      (.elim h.motive (h.methods b b) ti.wf_right hy')
      (.elim h.motive (h.methods a b) ti (dm.saturated.escape mxy)) nv.elim nw.elim⟩

structure Sig.MotiveData.Fams {Ψ : Ctx s m} (h : Sig.MotiveData Δ Ψ S c P ℓ)
    (Y Z : Sig.index Δ Ψ S c →ₚ PER (Tm s m)) : Prop where
  total : ∀ i i', i ~ i' ∈ₚ Sig.index Δ Ψ S c →
    Δ ⊨[Sig.world Δ Ψ S] Δ[c].total P i ∼ Δ[c].total P i' ∈[max Δ[c].level ℓ] Y i
  total_eq : ∀ i, i ~ i ∈ₚ Sig.index Δ Ψ S c →
    ∃ F : Sig.val Δ Ψ S c i →ₚ PER (Tm s m),
      Y i = SigmaRel Δ Ψ (Σ̶ (μ c i) (P.subst (Subst.single i).lift)) (Sig.val Δ Ψ S c i) F ∧
      ∀ x y, x ~ y ∈ₚ Sig.val Δ Ψ S c i → Δ ⊨[Sig.world Δ Ψ S] P [/ i , x ] ∼ P [/ i , y ] ∈[max Δ[c].level ℓ] F x
  fix : ∀ i i', i ~ i' ∈ₚ Sig.index Δ Ψ S c →
    Δ ⊨[Sig.world Δ Ψ S] (ƛ (μ c # 0)) i ∼ (ƛ (μ c # 0)) i' ∈[Δ[c].level] Z i
  fix_eq : ∀ i, i ~ i ∈ₚ Sig.index Δ Ψ S c → Z i = Sig.val Δ Ψ S c i

theorem Sig.MotiveData.fams (h : Sig.MotiveData Δ Ψ S c P ℓ) : ∃ Y Z, h.Fams Y Z :=
  have ⟨Y, hY, eY⟩ := h.fam
  have ⟨Z, hZ, eZ⟩ := Sig.Sound.fam (Sig.world_apply Δ Ψ h.sound.mem) fun _ _ => h.sound.index_typed
  ⟨Y, Z, hY, eY, hZ, eZ⟩

theorem Sig.MotiveData.Fams.comap {Ψ : Ctx s m} {h : Sig.MotiveData Δ Ψ S c P ℓ}
    {Y Z : Sig.index Δ Ψ S c →ₚ PER (Tm s m)}
    (T : Sig.MotiveData.Fams h Y Z)
    (hj : Δ ∣ Ψ ⊢ j ∶ Δ[c].indexTy) :
    FamMap Δ Δ[c].index (Sig.index Δ Ψ S c) Δ[c].level (Sig.world Δ Ψ S) (Sig.world Δ Ψ S)
      (max Δ[c].level ℓ) Δ[c].level (Δ[c].total P) (ƛ (μ c # 0)) Y Z (pr₁ # 0) (pr₁ # 0) := by
  have hE := ActEnv.closed (ρ := Subst.nil) (Sig.projection_env h.sound.wf c h.motive hj) .nil
    ⟨_, Sig.indexTy_typed h.sound.wf c _⟩ .nil
  refine ⟨le_max_left _ _, le_rfl, hE, hE, ActEnv.congr_self hE (le_max_left _ _) le_rfl
    fun Γ => ⟨_, Sig.indexTy_typed h.sound.wf c Γ⟩, T.total, T.fix, fun i i' x y r m => ?_⟩
  have hi := PER.refl_left _ r
  obtain ⟨F, eY, -⟩ := T.total_eq i hi
  rw [eY] at m
  simpa [T.fix_eq i hi, Tm.subst2] using m.2.1

structure Sig.ElimData.Fams {Δ : Sig s} {e : Bool → Fin Δ[c].arity → Tm s (m + 2)}
    (h : Sig.ElimData Δ Ψ S c P ℓ e) (X Y Z : Sig.index Δ Ψ S c →ₚ PER (Tm s m)) :
    Prop extends h.toMotiveData.Fams Y Z where
  pred : ∀ i i', i ~ i' ∈ₚ Sig.index Δ Ψ S c →
    Δ ⊨[(Sig.stage Δ Ψ S c).set c _ h.pred] (ƛ (μ c # 0)) i ∼ (ƛ (μ c # 0)) i' ∈[Δ[c].level] X i
  pred_eq : ∀ i, i ~ i ∈ₚ Sig.index Δ Ψ S c → X i = ValRel Δ Ψ (μ c i) (h.pred i)

theorem Sig.ElimData.fams (h : Sig.ElimData Δ Ψ S c P ℓ e) : ∃ X Y Z, h.Fams X Y Z :=
  have ⟨X, hX, eX⟩ := Sig.Sound.fam (World.set_self (Sig.stage Δ Ψ S c) c _ h.pred)
    fun _ _ => h.sound.index_typed
  have ⟨Y, Z, T⟩ := h.toMotiveData.fams
  ⟨X, Y, Z, T, hX, eX⟩

theorem Sig.ElimData.Fams.map {Δ : Sig s} {e : Bool → Fin Δ[c].arity → Tm s (m + 2)}
    {h : Sig.ElimData Δ Ψ S c P ℓ e}
    {X Y Z : Sig.index Δ Ψ S c →ₚ PER (Tm s m)}
    (T : Sig.ElimData.Fams h X Y Z) (a b : Bool) :
    FamMap Δ Δ[c].index (Sig.index Δ Ψ S c) Δ[c].level
      ((Sig.stage Δ Ψ S c).set c _ h.pred) (Sig.world Δ Ψ S) Δ[c].level (max Δ[c].level ℓ)
      (ƛ (μ c # 0)) (Δ[c].total P) X Y ⸨ # 0 , ⇡ ⇡ (Δ[c].recursor (e a)) # 1 # 0 ⸩
      ⸨ # 0 , ⇡ ⇡ (Δ[c].recursor (e b)) # 1 # 0 ⸩ where
  le₀ := le_rfl
  le₁ := le_max_left _ _
  left := Sig.graph_env h.sound.wf c h.motive (.recursor_typed (Sig.indexTy_typed h.sound.wf c _)
    h.motive (h.methods a a)) (.refl .nil .nil)
  right := Sig.graph_env h.sound.wf c h.motive (.recursor_typed (Sig.indexTy_typed h.sound.wf c _)
    h.motive (h.methods b b)) (.refl .nil .nil)
  congr := Sig.graph_congr h.sound.wf h.sound.ctx c h.motive
    (.recursor_typed (Sig.indexTy_typed h.sound.wf c _) h.motive (h.methods a b))
  dom := T.pred
  cod := T.total
  rel i i' x y r m := by
    have hi := PER.refl_left _ r
    obtain ⟨F, eY, hF⟩ := T.total_eq i hi
    obtain ⟨m, hm⟩ := h.pred_rel a b r (T.pred_eq i hi ▸ m)
    obtain ⟨_, d⟩ := h.motive_rel r m
    have ti := h.sound.index_typed r
    have tm := (h.sound.mu r).saturated.escape m
    rw [eY]
    have hp := Decode.elim_expand d (h.recursor_red a ti.wf_left tm.wf_left)
      (h.recursor_red b ti.wf_right (tm.wf_right.conv (h.sound.mu r).escape)) (d.per_eq ▸ hm)
    simpa [Tm.subst2] using h.pair_rel r hF m (d.per_eq.symm ▸ hp)

theorem Sig.ElimData.Fams.retract {Δ : Sig s} {e : Bool → Fin Δ[c].arity → Tm s (m + 2)}
    {h : Sig.ElimData Δ Ψ S c P ℓ e}
    {X Y Z : Sig.index Δ Ψ S c →ₚ PER (Tm s m)}
    (T : Sig.ElimData.Fams h X Y Z) (a : Bool) (hj : Δ ∣ Ψ ⊢ j ∶ Δ[c].indexTy) :
    FamRetract Δ Δ[c].index (Sig.index Δ Ψ S c) Δ[c].level
      ((Sig.stage Δ Ψ S c).set c _ h.pred) (Sig.world Δ Ψ S) (Sig.world Δ Ψ S) Δ[c].level
      (max Δ[c].level ℓ) (ƛ (μ c # 0)) (Δ[c].total P) X Y Z
      ⸨ # 0 , ⇡ ⇡ (Δ[c].recursor (e a)) # 1 # 0 ⸩ (pr₁ # 0) := by
  refine ⟨T.map a a, T.comap hj,
    Sig.section_retract h.sound.wf c (e a) h.motive (h.methods a a), fun i i' w y r m hw => ?_⟩
  have hi := PER.refl_left _ r
  obtain ⟨F, eY, -⟩ := T.total_eq i hi
  have ti := (h.sound.index_typed r).wf_right
  have ty := ((h.sound.mu r).saturated.escape
    (h.pred_rel a a r (T.pred_eq i hi ▸ m)).1).wf_left.conv (h.sound.mu r).escape
  rw [eY] at hw
  replace hw := hw.2.1
  simp [Tm.subst2] at hw
  simpa [T.fix_eq i hi, Tm.subst2] using (h.sound.mu r).reduce_right
    (.step (.fst_pair ty (h.recursor_red a ti ty).2.wf_left) (.fstPair _ _)) hw

theorem Sig.pair_castSucc (F i : Tm s n) :
    (Subst.ren Ren.castSucc).comp (Subst.pair F i) = Subst.nil.extend i :=
  funext fun x => by cases x using Fin.cases with
    | zero => rfl
    | succ x => exact x.elim0

theorem Sig.ElimData.bodyVal_pred (h : Sig.ElimData Δ Ψ S c P ℓ e) (k : Fin Δ[c].arity)
    (r : i ~ i' ∈ₚ Sig.index Δ Ψ S c) :
    ∃ R, Δ ⊨[(Sig.stage Δ Ψ S c).set c _ h.pred] Sig.bodyVal Δ c k i ∼ Sig.bodyVal Δ c k i' ∈[Δ[c].level] R :=
  h.sound.bodyVal (Sig.above_set Δ Ψ S c _ h.pred) (World.set_self _ _ _ _) k r

theorem Sig.ElimData.map_rel (h : Sig.ElimData Δ Ψ S c P ℓ e) (a b : Bool) (k : Fin Δ[c].arity)
    (r : i ~ i' ∈ₚ Sig.index Δ Ψ S c)
    (d₀ : Δ ⊨[(Sig.stage Δ Ψ S c).set c _ h.pred] Sig.bodyVal Δ c k i ∼ Sig.bodyVal Δ c k i' ∈[k₀] R₀)
    (d₁ : Δ ⊨[Sig.world Δ Ψ S] Δ[c].body k [/ Δ[c].total P , i ] ∼ Δ[c].body k [/ Δ[c].total P , i' ] ∈[k₁] R₁)
    (m : u ~ v ∈ₚ R₀) : Δ[c].map k (e a) i u ~ Δ[c].map k (e b) i' v ∈ₚ R₁ := by
  obtain ⟨_, _, _, T⟩ := h.fams
  simp [Sig.bodyVal, Sig.body_inst] at d₀ d₁
  exact ((h.sound.body k).act (h.sound.env (Sig.above_set Δ Ψ S c _ h.pred) r)
    (h.sound.env (Sig.above_world Δ Ψ S c) r) (T.map a b) (Sig.pair_castSucc (ƛ (μ c # 0)) i)
    (Sig.pair_castSucc (ƛ (μ c # 0)) i') d₀ d₁ m :)

theorem Sig.ElimData.comap_rel (h : Sig.ElimData Δ Ψ S c P ℓ e) (a : Bool) (k : Fin Δ[c].arity)
    (r : i ~ i ∈ₚ Sig.index Δ Ψ S c)
    (m : u ~ u ∈ₚ Decode.per Δ ((Sig.stage Δ Ψ S c).set c _ h.pred) (Sig.bodyVal Δ c k i) (Sig.bodyVal Δ c k i)) :
    Δ[c].comap k i (Δ[c].map k (e a) i u) ~ u ∈ₚ Decode.per Δ (Sig.world Δ Ψ S) (Sig.bodyVal Δ c k i) (Sig.bodyVal Δ c k i) := by
  obtain ⟨_, d₀⟩ := h.bodyVal_pred k r
  obtain ⟨_, d₂⟩ := h.sound.bodyVal_world k r
  rw [d₀.per_eq] at m
  rw [d₂.per_eq]
  obtain ⟨_, _, _, T⟩ := h.fams
  obtain ⟨_, d₁⟩ := h.sound.bodyVal_total h.motive h.motive_rel k r
  have hm := h.map_rel a a k r d₀ d₁ m
  simp [Sig.bodyVal, Sig.body_inst] at d₀ d₁ d₂
  exact ((h.sound.body k).cancel (h.sound.env (Sig.above_set Δ Ψ S c _ h.pred) r)
    (h.sound.env (Sig.above_world Δ Ψ S c) r) (h.sound.env (Sig.above_world Δ Ψ S c) r)
    (T.retract a (h.sound.index_typed r)) (Sig.pair_castSucc (ƛ (μ c # 0)) i)
    (Sig.pair_castSucc (ƛ (μ c # 0)) i)
    d₀ d₁ d₂ m hm :)

theorem Sig.methodTy_subst2 (Δ : Sig s) (c : Fin s) (k : Fin Δ[c].arity) (P : Tm s (n + 2))
    (i w : Tm s n) : Δ[c].methodTy k P [/ i , w ] = P [/ i , Tm.ctor c k (Δ[c].comap k i w) ] := by
  simp [Decl.methodTy, Tm.subst2]

public theorem Sig.elimArg_eq (Δ : Sig s) (c : Fin s) (k : Fin Δ[c].arity)
    (e : Fin Δ[c].arity → Tm s (n + 2)) (i u : Tm s n) :
    Δ.elimArg c Δ[c].arity k e i u = Δ[c].map k e i u := by
  simp [Sig.elimArg]

theorem Decode.per_shift (d₁ : ∃ R, Δ ⊨[W] T₁ ∼ T₁ ∈[ℓ] R) (d₂ : ∃ R, Δ ⊨[W] T₁ ∼ T₂ ∈[ℓ] R) :
    Decode.per Δ W T₁ T₁ = Decode.per Δ W T₂ T₂ := by
  obtain ⟨_, d₁⟩ := d₁
  obtain ⟨_, d₂⟩ := d₂
  exact d₁.per_eq.trans ((d₁.left_eq d₂).trans (d₂.symm.trans d₂).per_eq.symm)

theorem Decode.per_shift₂ (d₁ : ∃ R, Δ ⊨[W] T₁ ∼ T₁ ∈[ℓ] R) (d₂ : ∃ R, Δ ⊨[W] T₁ ∼ T₂ ∈[ℓ] R)
    (d₃ : ∃ R, Δ ⊨[W] T₂ ∼ T₃ ∈[ℓ] R) : Decode.per Δ W T₁ T₁ = Decode.per Δ W T₂ T₃ := by
  obtain ⟨_, d₁⟩ := d₁
  obtain ⟨_, d₂⟩ := d₂
  obtain ⟨_, d₃⟩ := d₃
  exact d₁.per_eq.trans ((d₁.left_eq d₂).trans ((d₂.mid_eq d₃).trans d₃.per_eq.symm))

theorem Sig.ElimData.closed (h : Sig.ElimData Δ Ψ S c P ℓ e) :
    Sig.Closed Δ c (Sig.stage Δ Ψ S c) h.pred := by
  intro i k u v hi m
  have mw := h.sound.body_mono (X := h.pred) (fun _ _ _ g => g.1) k hi m
  rw [h.sound.per_fix k hi] at mw
  refine ⟨h.sound.fix_intro k hi mw, fun a b i₀ i₁ r₀ r₁ => ?_⟩
  have r := PER.trans _ (PER.symm _ r₀) r₁
  have ti := h.sound.index_typed r
  obtain ⟨_, d⟩ := h.bodyVal_pred k r
  obtain ⟨_, D⟩ := h.sound.bodyVal_total h.motive h.motive_rel k r
  have hu := Decode.per_shift (h.bodyVal_pred k hi) (h.bodyVal_pred k r₀) ▸ m
  have hv := Decode.per_shift (h.bodyVal_pred k hi) (h.bodyVal_pred k r₁) ▸ m
  have mr := Decode.per_shift₂ (h.bodyVal_pred k hi) (h.bodyVal_pred k r₀) ⟨_, d⟩ ▸ m
  have wr := Decode.per_shift₂ (h.sound.bodyVal_world k hi) (h.sound.bodyVal_world k r₀)
    (h.sound.bodyVal_world k r) ▸ mw
  obtain ⟨_, _, dM, hM⟩ := h.method_rel a b k r D (h.map_rel a b k r d D (d.per_eq ▸ mr))
  rw [Sig.methodTy_subst2, Sig.methodTy_subst2] at dM
  have zu := h.sound.val_ctor k (PER.refl_left _ r)
    (h.comap_rel a k (PER.refl_left _ r) (PER.refl_left _ hu))
  have zv := h.sound.val_ctor k (PER.refl_right _ r)
    (h.comap_rel b k (PER.refl_right _ r) (PER.refl_right _ hv))
  rw [← (h.sound.mu r).mid_eq (h.sound.mu (PER.refl_right _ r))] at zv
  have z := h.sound.val_ctor k r wr
  obtain ⟨_, dP⟩ := h.motive_rel r z
  simp [← dM.per_eq, ← h.per_congr r zu z (PER.symm _ zv), dP.per_eq] at hM
  rw [dP.per_eq]
  obtain ⟨_, dA⟩ := h.sound.bodyVal_world k r
  have tw := dA.per_eq ▸ wr
  refine Decode.elim_expand dP
    (.step (.ctorβ h.motive (h.methods a a) ti.wf_left (dA.saturated.escape tw).wf_left) ?_)
    (.step (.ctorβ h.motive (h.methods b b) ti.wf_right
      (dA.symm.saturated.escape (PER.symm _ tw)).wf_left) ?_) hM
  · exact Sig.elimArg_eq Δ c k (e a) i₀ u ▸ .elimCtor k (e a) i₀ u
  · exact Sig.elimArg_eq Δ c k (e b) i₁ v ▸ .elimCtor k (e b) i₁ v

public theorem Sig.ElimData.induction (h : Sig.ElimData Δ Ψ S c P ℓ e) (a b : Bool)
    (r : i ~ i' ∈ₚ Sig.index Δ Ψ S c) (m : x ~ y ∈ₚ Sig.val Δ Ψ S c i) :
    Tm.elim c Δ[c].arity (e a) i x ~ Tm.elim c Δ[c].arity (e b) i' y ∈ₚ Decode.per Δ (Sig.world Δ Ψ S) (P [/ i , x ]) (P [/ i' , y ]) :=
  (h.pred_rel a b r (ValRel.mono (Sig.fix_le h.closed i) m)).2

theorem Sig.MotiveData.comap_rel (h : Sig.MotiveData Δ Ψ S c P ℓ) (k : Fin Δ[c].arity)
    (r : i ~ i' ∈ₚ Sig.index Δ Ψ S c)
    (d : Δ ⊨[Sig.world Δ Ψ S] Δ[c].body k [/ Δ[c].total P , i ] ∼ Δ[c].body k [/ Δ[c].total P , i' ] ∈[ℓ'] R)
    (m : u ~ v ∈ₚ R) :
    Δ[c].comap k i u ~ Δ[c].comap k i' v ∈ₚ Decode.per Δ (Sig.world Δ Ψ S) (Sig.bodyVal Δ c k i) (Sig.bodyVal Δ c k i') := by
  obtain ⟨_, _, T⟩ := h.fams
  obtain ⟨_, d'⟩ := h.sound.bodyVal_world k r
  rw [d'.per_eq]
  simp [Sig.bodyVal, Sig.body_inst] at d d'
  have hV := h.sound.env (Sig.above_world Δ Ψ S c) r
  exact ((h.sound.body k).act hV hV (T.comap (h.sound.index_typed r).wf_left)
    (Sig.pair_castSucc (ƛ (μ c # 0)) i) (Sig.pair_castSucc (ƛ (μ c # 0)) i') d d' m :)

theorem Sig.Sound.eta (h : Sig.Sound Δ Ψ S c) :
    Sig.ElimData Δ Ψ S c (μ c # 1) Δ[c].level fun _ => Δ[c].etaMethods := by
  have hP : Δ ∣ Ψ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ μ c # 1 ∶ 𝓤 Δ[c].level :=
    .mu (by simpa using DefEq.var (.there (.here (τ := Δ[c].indexTy))))
  have M : Sig.MotiveData Δ Ψ S c (μ c # 1) Δ[c].level :=
    ⟨h, hP, fun r _ => ⟨_, by simpa [Tm.subst2] using h.mu r⟩⟩
  refine ⟨M, fun _ _ k => Sig.method_ctor_typed h.wf c k hP, fun _ _ k i i' u v R r d m =>
    ⟨_, _, by
      rw [Sig.methodTy_subst2, Sig.methodTy_subst2]
      simpa [Tm.subst2] using h.mu r, ?_⟩⟩
  simpa [Decl.etaMethods, Tm.subst2] using h.val_ctor k r (M.comap_rel k r d m)

public theorem Sig.Sound.eta_rel (h : Sig.Sound Δ Ψ S c)
    (r : i ~ i' ∈ₚ Sig.index Δ Ψ S c) (m : x ~ y ∈ₚ Sig.val Δ Ψ S c i) :
    Tm.elim c Δ[c].arity Δ[c].etaMethods i x ~ y ∈ₚ Sig.val Δ Ψ S c i := by
  have D := h.eta
  have hi := PER.refl_left _ r
  have ti := (h.index_typed r).wf_left
  have dm := (h.mu r).saturated
  obtain ⟨v, w, hx, hy, te, hf⟩ := m
  have b₁ := Reduces.elim D.motive (D.methods true true) ti hx
  rcases hf with ⟨-, -, hf⟩ | ⟨nv, nw⟩
  · obtain ⟨k, u, u', rfl, rfl, m⟩ := h.fix_cases hf
    obtain ⟨_, d⟩ := h.bodyVal_world k hi
    have tu := (d.saturated.escape (d.per_eq ▸ m)).wf_left
    have mu := h.body_mono (Sig.fix_le D.closed) k hi (h.per_fix k hi ▸ PER.refl_left _ m)
    have mc := h.val_ctor k hi (PER.trans _ (D.comap_rel true k hi mu) m)
    have b₂ := Reduces.step (.ctorβ D.motive (D.methods true true) ti tu)
      (Sig.elimArg_eq Δ c k _ i u ▸ .elimCtor k _ i u)
    simp [Tm.subst2, Decl.etaMethods] at b₁ b₂
    exact dm.expand₂ (b₁.trans b₂) hy mc
  · simp [Tm.subst2] at b₁
    exact dm.expand₂ b₁ hy (dm.neutral ((DefEq.elimη te.wf_left).trans te) nv.elim nw)

end WeakHeadNormalization
