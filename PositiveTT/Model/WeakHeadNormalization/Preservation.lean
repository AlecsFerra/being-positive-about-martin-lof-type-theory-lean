module

public import PositiveTT.OperationalSemantics.Reduction
public import PositiveTT.Typing.Typing
import PositiveTT.Model.Normalization.Normalization
import PositiveTT.Model.WeakHeadNormalization.WeakHeadNormalization
import PositiveTT.OperationalSemantics.ReductionProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.Generation
import PositiveTT.Typing.TypingProperties

theorem Cumul.type_eq (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ τ ≼ υ) (hτ : Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓ)
    (i : τ.IsIntro) (hn : ∀ ℓ, τ ≠ 𝓤 ℓ) : ∃ ℓ, Δ ∣ Γ ⊢ τ ≡ υ ∶ 𝓤 ℓ := by
  rcases h.cases with rfl | h | ⟨_, _, h⟩
  · exact ⟨_, hτ⟩
  · exact h
  · exact absurd (h.eq_univ hΔ hΓ i) (hn _)

theorem DefEq.lam_inv (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ ƛ t ∶ Π̶ τ υ) : Δ ∣ Γ ∷ τ ⊢ t ∶ υ := by
  obtain ⟨_, r, hT⟩ := (h.generated hΔ hΓ).1
  cases r with
  | lam hυ hτ ht =>
    have ⟨_, hT⟩ := hT.type_eq hΔ hΓ (.pi hτ hυ) (.pi _ _) nofun
    have ⟨hτ, hυ⟩ := hT.pi_injective hΔ hΓ
    exact (ht.conv hυ).conv_ctx hτ

theorem DefEq.pair_inv (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ ⸨ a , b ⸩ ∶ Σ̶ τ υ) :
    (Δ ∣ Γ ⊢ a ∶ τ) ∧ Δ ∣ Γ ⊢ b ∶ υ [/ a ] := by
  obtain ⟨_, r, hT⟩ := (h.generated hΔ hΓ).1
  cases r with
  | pair hτ hυ ha hb =>
    have ⟨_, hT⟩ := hT.type_eq hΔ hΓ (.sigma hτ hυ) (.sigma _ _) nofun
    have ⟨hτ, hυ⟩ := hT.sigma_injective hΔ hΓ
    exact ⟨ha.conv hτ, hb.conv (hυ.subst1 ha)⟩

theorem DefEq.refl_inv (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ refl ∶ Id τ a b) :
    Δ ∣ Γ ⊢ a ≡ b ∶ τ := by
  obtain ⟨_, r, hT⟩ := (h.generated hΔ hΓ).1
  cases r with
  | «refl» hτ ha =>
    have ⟨_, hT⟩ := hT.type_eq hΔ hΓ (.id hτ ha ha) (.id _ _ _) nofun
    have ⟨hτ, ha, hb⟩ := hT.id_injective hΔ hΓ
    exact (ha.symm.trans hb).conv hτ

theorem DefEq.ctor_inv (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ Tm.ctor c' k t ∶ μ c i) :
    c' = c ∧ ∃ κ : Fin Δ[c].arity, k = κ ∧ Δ ∣ Γ ⊢ t ∶ Δ[c].body κ [/ ƛ (μ c # 0) , i ] := by
  obtain ⟨_, r, hT⟩ := (h.generated hΔ hΓ).1
  cases r with
  | @ctor _ _ _ k hi ht =>
    have ⟨_, hT⟩ := hT.type_eq hΔ hΓ (.mu hi) (.mu _ _) nofun
    obtain rfl := hT.mu_code_injective hΔ hΓ
    exact ⟨rfl, k, rfl, ht.conv (Sig.argTy_congr hΔ _ k hΓ (hT.mu_injective hΔ hΓ))⟩

public theorem DefEq.step (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ t ∶ τ) (hs : Δ ⊢ t ⟶ t') :
    Δ ∣ Γ ⊢ t ≡ t' ∶ τ := by
  induction hs <;> obtain ⟨_, r, hT⟩ := (h.generated hΔ hΓ).1 <;>
    refine .of_cumul ?_ hT <;> cases r
  case appLam ht hm => exact .lamβ (ht.lam_inv hΔ hΓ) hm
  case fstPair hp =>
    have ⟨ha, hb⟩ := hp.pair_inv hΔ hΓ
    exact .fstβ ha hb
  case sndPair hp =>
    have ⟨⟨_, hτ⟩, _, hυ⟩ := hp.type_inversion hΔ hΓ
    have ⟨ha, hb⟩ := hp.pair_inv hΔ hΓ
    exact (DefEq.sndβ ha hb).conv (hυ.subst1_congr hΓ hτ (.symm (.fstβ ha hb)))
  case jRefl hC hd hp =>
    have ⟨⟨_, hτ⟩, ha, _⟩ := hp.type_inversion hΔ hΓ
    exact (DefEq.jβ hτ ha hC hd).conv (hC.subst2_congr hΓ hτ (.id hτ.weaken ha.weaken (.var .here))
      (hp.refl_inv hΔ hΓ) (by simpa [Tm.subst1] using DefEq.refl hτ ha))
  case topElimStar hC hd _ => exact .topβ hC hd
  case elimCtor hP he _ hi ht =>
    obtain ⟨rfl, k, hk, hu⟩ := ht.ctor_inv hΔ hΓ
    cases Fin.ext hk
    simpa [Sig.elimArg] using DefEq.ctorβ hP he hi hu
  case piDom ih _ _ hτ hυ => exact .pi (ih hΓ hτ) hυ
  case piCod ih _ _ hτ hυ => exact .pi hτ (ih (.cons hΓ hτ) hυ)
  case lamBody ih _ _ _ _ hυ hτ ht => exact .lam hυ hτ (ih (.cons hΓ hτ) ht)
  case appFun ih _ _ ht hm => exact .app (ih hΓ ht) hm
  case appArg ih _ _ ht hm => exact .app ht (ih hΓ hm)
  case sigmaDom ih _ _ hτ hυ => exact .sigma (ih hΓ hτ) hυ
  case sigmaCod ih _ _ hτ hυ => exact .sigma hτ (ih (.cons hΓ hτ) hυ)
  case pairFst ih _ _ _ _ hτ hυ ha hb => exact .pair hτ hυ (ih hΓ ha) hb
  case pairSnd ih _ _ _ _ hτ hυ ha hb => exact .pair hτ hυ ha (ih hΓ hb)
  case fst ih _ _ hp => exact .fst (ih hΓ hp)
  case snd ih _ _ hp => exact .snd (ih hΓ hp)
  case idType ih _ hτ ha hb => exact .id (ih hΓ hτ) ha hb
  case idLeft ih _ hτ ha hb => exact .id hτ (ih hΓ ha) hb
  case idRight ih _ hτ ha hb => exact .id hτ ha (ih hΓ hb)
  case jBase ih _ _ _ _ _ hC hd hp => exact .j hC (ih hΓ hd) hp
  case jPath ih _ _ _ _ _ hC hd hp => exact .j hC hd (ih hΓ hp)
  case topElimBase ih _ _ hC hd ht => exact .topElim hC (ih hΓ hd) ht
  case topElimTarget ih _ _ hC hd ht => exact .topElim hC hd (ih hΓ ht)
  case mu ih hi => exact .mu (ih hΓ hi)
  case ctor ih _ _ hi ht => exact .ctor hi (ih hΓ ht)
  case elimMethod hP he κ _ ih hi ht =>
    refine .elim hP (fun k => ?_) hi ht
    by_cases hk : k = κ
    · subst hk
      simpa using ih (.cons (.cons hΓ (Sig.indexTy_typed hΔ _ _)) (Sig.method_arg_typed hΔ _ k hP))
        (he k)
    · simpa [hk] using he k
  case elimIndex ih _ _ _ hP he hi ht => exact .elim hP he (ih hΓ hi) ht
  case elimTarget ih _ _ _ hP he hi ht => exact .elim hP he hi (ih hΓ ht)

public theorem DefEq.steps (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ t ∶ τ) (hs : Δ ⊢ t ⟶* t') :
    Δ ∣ Γ ⊢ t ≡ t' ∶ τ := by
  induction hs with
  | «refl» => exact h
  | tail _ hs ih => exact ih.trans (ih.wf_right.step hΔ hΓ hs)

public theorem DefEq.preservation (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ t ∶ τ) (hs : Δ ⊢ t ⟶* t') :
    Δ ∣ Γ ⊢ t' ∶ τ :=
  (h.steps hΔ hΓ hs).wf_right

public theorem DefEq.normal_form (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ) (h : Δ ∣ Γ ⊢ t ∶ τ) :
    ∃ n, (Δ ⊢ t ⟶* n) ∧ (Δ ⊢ n ↛) ∧ Δ ∣ Γ ⊢ t ≡ n ∶ τ :=
  have ⟨n, hs, hn⟩ := (Normalization.DefEq.sn hΔ hΓ h).weak_norm
  ⟨n, hs, hn, h.steps hΔ hΓ hs⟩
