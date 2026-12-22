module

public import PositiveTT.Typing.Action
public import PositiveTT.Typing.Recursor
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

@[local simp]
public theorem Subst.pair_eq_inst (X j : Tm s n) : Subst.pair X j = (Subst.nil.extend j).inst X :=
  Subst.ext_two _ _ rfl rfl

public theorem Sig.decl_positive (hΔ : ⊢ Δ) (c : Fin _) (k : Fin Δ[c].arity) :
    Δ ∣ ∅ ∷ Δ[c].index ⊢⁺[Δ[c].index, Δ[c].level] (Δ[c].body k : Tm _ (0 + 1 + 1)) := by
  have h := Positive.embedSig (Nat.le_of_lt c.isLt) (Sig.body_positive hΔ c k)
  simp [Ctx.embed_cons, Ctx.embed_nil] at h
  exact Sig.decl_body_zero Δ c k ▸ h

public theorem Sig.index_typed (hΔ : ⊢ Δ) (c : Fin _) : Δ ∣ ∅ ⊢ Δ[c].index ∶ 𝓤 Δ[c].level := by
  simpa [Sig.decl, Ctx.embed_nil] using DefEq.embed (Nat.le_of_lt c.isLt)
    (WfSig.entry_wf hΔ c).index

public theorem Sig.indexTy_typed (hΔ : ⊢ Δ) (c : Fin _) (Ψ : Ctx _ m) :
    Δ ∣ Ψ ⊢ Δ[c].indexTy ∶ 𝓤 Δ[c].level := by
  simpa [Decl.indexTy, Tm.rename_eq_subst, Subst.eq_nil] using
    DefEq.subst (Sig.index_typed hΔ c) (Subst.WellTyped.nil (σ := Subst.nil) (Γ := Ψ))

theorem DefEq.fam_beta (hT : Δ ∣ Φ ∷ A ⊢ T ∶ 𝓤 l) (ha : Δ ∣ Φ ⊢ a ∶ A) :
    Δ ∣ Φ ⊢ (ƛ T) a ≡ T [/ a ] ∶ 𝓤 l := by
  simpa [Tm.subst1] using DefEq.lamβ hT ha

public theorem Sig.mu_fam (hΔ : ⊢ Δ) (c : Fin _) (Ψ : Ctx _ m) :
    Δ ∣ Ψ ⊢ ƛ (μ c # 0) ∶ Π̶ Δ[c].indexTy (𝓤 Δ[c].level) :=
  DefEq.lam DefEq.u (Sig.indexTy_typed hΔ c Ψ) (DefEq.family_typed Ψ c)

public theorem Sig.total_fam (hΔ : ⊢ Δ) (c : Fin _)
    (hP : Δ ∣ Ψ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 q) :
    Δ ∣ Ψ ⊢ Δ[c].total P ∶ Π̶ Δ[c].indexTy (𝓤 (max Δ[c].level q)) :=
  DefEq.lam DefEq.u (Sig.indexTy_typed hΔ c Ψ) (DefEq.sigma (DefEq.family_typed Ψ c) hP)

public theorem Sig.mu_app (c : Fin _) (ha : Δ ∣ Φ ⊢ a ∶ Δ[c].indexTy) :
    Δ ∣ Φ ⊢ (ƛ (μ c # 0)) a ≡ μ c a ∶ 𝓤 Δ[c].level := by
  simpa [Tm.subst1] using DefEq.fam_beta (DefEq.family_typed Φ c) ha

public theorem Sig.total_app (c : Fin _) (hP : Δ ∣ Φ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 q)
    (ha : Δ ∣ Φ ⊢ a ∶ Δ[c].indexTy) :
    Δ ∣ Φ ⊢ Δ[c].total P a ≡ Σ̶ (μ c a) (P.subst (Subst.single a).lift) ∶ 𝓤 (max Δ[c].level q) := by
  simpa [Tm.subst1, Decl.total] using DefEq.fam_beta (DefEq.sigma (DefEq.family_typed Φ c) hP) ha

theorem Sig.mu_index_env (hj : Δ ∣ Ψ ⊢ j ∶ Δ[c].indexTy) :
    Subst.WellTyped Δ (Subst.nil.extend j) (∅ ∷ Δ[c].index) Ψ :=
  Subst.WellTyped.nil.extend (by simpa [Decl.indexTy, Tm.rename_eq_subst, Subst.eq_nil] using hj)

theorem Sig.mu_index_conv (hj : Δ ∣ Ψ ⊢ j ∶ Δ[c].indexTy) (hx : ∅ ∷ Δ[c].index ∋ x ∶ K) :
    Δ ∣ Ψ ⊢ Subst.nil.extend j x ≡ Subst.nil.extend j x ∶ K.subst (Subst.nil.extend j) := by
  rcases hx.inv rfl with ⟨rfl, rfl⟩ | ⟨_, _, _, _, hy⟩
  · simpa [Decl.indexTy, Tm.rename_eq_subst, Subst.eq_nil, Tm.weaken_subst_extend] using hj
  · exact nomatch hy

theorem Sig.motive_subst (hP : Δ ∣ Ψ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 q)
    (hπ : Subst.WellTyped Δ π Ψ Φ) :
    Δ ∣ Φ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P.subst π.lift.lift ∶ 𝓤 q := by
  simpa using DefEq.subst hP hπ.lift.lift

theorem Sig.methods_subst (Δ : Sig s) (c : Fin s) (e : Fin Δ[c].arity → Tm s (n + 2))
    (he : ∀ k, Δ ∣ Ψ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ e k ∶ Δ[c].methodTy k P)
    (hπ : Subst.WellTyped Δ π Ψ Φ) (k : Fin Δ[c].arity) :
    Δ ∣ Φ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total (P.subst π.lift.lift)) , # 0 ]) ⊢ (e k).subst π.lift.lift ∶ Δ[c].methodTy k (P.subst π.lift.lift) := by
  simpa [Tm.subst2_subst] using DefEq.subst (he k) hπ.lift.lift

public theorem Sig.section_env (hΔ : ⊢ Δ) (c : Fin _) (e : Fin Δ[c].arity → Tm _ (n + 2))
    (hP : Δ ∣ Ψ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 q)
    (he : ∀ k, Δ ∣ Ψ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ e k ∶ Δ[c].methodTy k P)
    (hj : Δ ∣ Ψ ⊢ j ∶ Δ[c].indexTy) :
    ActEnv Δ Δ[c].index Δ[c].level (max Δ[c].level q) (∅ ∷ Δ[c].index) (Subst.nil.extend j)
      (Subst.nil.extend j) (ƛ (μ c # 0)) (Δ[c].total P) Ψ ⸨ # 0 , ⇡ ⇡ (Δ[c].recursor e)
        # 1 # 0 ⸩ where
  ctx := WfCtx.cons WfCtx.nil (Sig.index_typed hΔ c)
  index := ⟨_, Sig.indexTy_typed hΔ c _⟩
  left := Sig.mu_index_env hj
  right := Sig.mu_index_env hj
  conv := Sig.mu_index_conv hj
  fam₀ := Sig.mu_fam hΔ c Ψ
  fam₁ := Sig.total_fam hΔ c hP
  map hπ ha hu := by
    have hP' := Sig.motive_subst hP hπ
    have hu' := hu.conv (by simpa using Sig.mu_app c ha.wf_left)
    have ht := Sig.total_app c hP' ha.wf_left
    simp at ht ⊢
    refine (DefEq.pair (DefEq.mu ha.wf_left)
      (by simpa using DefEq.subst hP' (Subst.WellTyped.single ha.wf_left).lift) hu' ?_).conv ht.symm
    simpa using DefEq.app (DefEq.app (DefEq.recursor_typed (Sig.indexTy_typed hΔ c _) hP'
      (Sig.methods_subst Δ c e he hπ)) ha) hu'

public theorem Sig.projection_env (hΔ : ⊢ Δ) (c : Fin _)
    (hP : Δ ∣ Ψ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 q)
    (hj : Δ ∣ Ψ ⊢ j ∶ Δ[c].indexTy) :
    ActEnv Δ Δ[c].index (max Δ[c].level q) Δ[c].level (∅ ∷ Δ[c].index) (Subst.nil.extend j)
      (Subst.nil.extend j) (Δ[c].total P) (ƛ (μ c # 0)) Ψ (pr₁ # 0) where
  ctx := WfCtx.cons WfCtx.nil (Sig.index_typed hΔ c)
  index := ⟨_, Sig.indexTy_typed hΔ c _⟩
  left := Sig.mu_index_env hj
  right := Sig.mu_index_env hj
  conv := Sig.mu_index_conv hj
  fam₀ := Sig.total_fam hΔ c hP
  fam₁ := Sig.mu_fam hΔ c Ψ
  map hπ ha hu := by
    have ht := Sig.total_app c (Sig.motive_subst hP hπ) ha.wf_left
    simp at hu ht ⊢
    exact (DefEq.fst (hu.conv ht)).conv (Sig.mu_app c ha.wf_left).symm

public theorem Sig.section_retract (hΔ : ⊢ Δ) (c : Fin _) (e : Fin Δ[c].arity → Tm _ (n + 2))
    (hP : Δ ∣ Ψ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 q)
    (he : ∀ k, Δ ∣ Ψ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ e k ∶ Δ[c].methodTy k P) :
    Retract Δ Δ[c].index Ψ (ƛ (μ c # 0)) ⸨ # 0 , ⇡ ⇡ (Δ[c].recursor e) # 1 # 0 ⸩ (pr₁ # 0) :=
  fun hπ ha hu => by
    have hu' := hu.conv (by simpa using Sig.mu_app c ha)
    simp
    exact (DefEq.fst_pair hu' (DefEq.app (DefEq.app (DefEq.recursor_typed (Sig.indexTy_typed hΔ c _)
      (Sig.motive_subst hP hπ) (Sig.methods_subst Δ c e he hπ)) ha) hu')).conv
        (Sig.mu_app c ha).symm

public theorem Sig.map_typed (hΔ : ⊢ Δ) (c : Fin _) (k : Fin Δ[c].arity) (e : Fin Δ[c].arity → Tm _
    (n + 2))
    (hP : Δ ∣ Ψ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 q)
    (he : ∀ k, Δ ∣ Ψ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ e k ∶ Δ[c].methodTy k P)
    (hj : Δ ∣ Ψ ⊢ j ∶ Δ[c].indexTy) (hu : Δ ∣ Ψ ⊢ u ∶ Δ[c].body k [/ ƛ (μ c # 0) , j ]) :
    Δ ∣ Ψ ⊢ Δ[c].map k e j u ∶ Δ[c].body k [/ Δ[c].total P , j ] := by
  simpa [Decl.map, Polarity.src, Sig.decl_body_subst2] using
    Positive.act_congr _ _ (Sig.decl_positive hΔ c k) (Sig.section_env hΔ c e hP he hj) le_rfl
      (le_max_left _ _) _ _ (by simp) (by simp)
        (by simpa [Polarity.src, Sig.decl_body_subst2] using hu)

public theorem Sig.comap_typed (hΔ : ⊢ Δ) (c : Fin _) (k : Fin Δ[c].arity)
    (hP : Δ ∣ Ψ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 q) (hj : Δ ∣ Ψ ⊢ j ∶ Δ[c].indexTy)
    (hy : Δ ∣ Ψ ⊢ y ∶ Δ[c].body k [/ Δ[c].total P , j ]) :
    Δ ∣ Ψ ⊢ Δ[c].comap k j y ∶ Δ[c].body k [/ ƛ (μ c # 0) , j ] := by
  simpa [Decl.comap, Polarity.src, Sig.decl_body_subst2] using
    Positive.act_congr _ _ (Sig.decl_positive hΔ c k) (Sig.projection_env hΔ c hP hj)
      (le_max_left _ _)
      le_rfl _ _ (by simp) (by simp) (by simpa [Polarity.src, Sig.decl_body_subst2] using hy)

public theorem Sig.comap_map (hΔ : ⊢ Δ) (c : Fin _) (k : Fin Δ[c].arity) (e : Fin Δ[c].arity → Tm _
    (n + 2))
    (hP : Δ ∣ Ψ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 q)
    (he : ∀ k, Δ ∣ Ψ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ e k ∶ Δ[c].methodTy k P)
    (hj : Δ ∣ Ψ ⊢ j ∶ Δ[c].indexTy) (hu : Δ ∣ Ψ ⊢ u ∶ Δ[c].body k [/ ƛ (μ c # 0) , j ]) :
    Δ ∣ Ψ ⊢ Δ[c].comap k j (Δ[c].map k e j u) ≡ u ∶ Δ[c].body k [/ ƛ (μ c # 0) , j ] := by
  simpa [Decl.map, Decl.comap, Polarity.src, Sig.decl_body_subst2] using
    Positive.act_cancel _ (Sig.decl_positive hΔ c k) (Sig.section_env hΔ c e hP he hj)
      (Sig.projection_env hΔ c hP hj) le_rfl (le_max_left _ _) (Sig.section_retract hΔ c e hP he) _
      (by simp) (by simpa [Sig.decl_body_subst2] using hu)

public theorem Sig.motive_congr (hΔ : ⊢ Δ) (c : Fin _) (hΨ : Δ ⊢ Ψ)
    (hP : Δ ∣ Ψ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 q)
    (hj : Δ ∣ Ψ ⊢ j ≡ j' ∶ Δ[c].indexTy) (ht : Δ ∣ Ψ ⊢ t ≡ t' ∶ μ c j) :
    Δ ∣ Ψ ⊢ P [/ j , t ] ≡ P [/ j' , t' ] ∶ 𝓤 q :=
  hP.subst2_congr hΨ (Sig.indexTy_typed hΔ c Ψ) (.family_typed Ψ c) hj
    (by simpa [Tm.subst1] using ht)

public theorem Sig.ctorβ_typed (hΔ : ⊢ Δ) (c : Fin _) (k : Fin Δ[c].arity)
    (e : Fin Δ[c].arity → Tm _ (n + 2)) (hP : Δ ∣ Ψ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 q)
    (he : ∀ k, Δ ∣ Ψ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ e k ∶ Δ[c].methodTy k P)
    (hΨ : Δ ⊢ Ψ) (hj : Δ ∣ Ψ ⊢ j ∶ Δ[c].indexTy) (hu : Δ ∣ Ψ ⊢ u ∶ Δ[c].body k [/ ƛ (μ c # 0) , j ])
    :
    Δ ∣ Ψ ⊢ e k [/ j , Δ[c].map k e j u ] ∶ P [/ j , Tm.ctor c k u ] := by
  have hm := DefEq.subst2 (he k) hj (by simpa [Tm.subst1] using Sig.map_typed hΔ c k e hP he hj hu)
  have hc := Sig.motive_congr hΔ c hΨ hP hj (DefEq.ctor hj (Sig.comap_map hΔ c k e hP he hj hu))
  refine DefEq.conv ?_ hc
  simpa [Decl.methodTy, Tm.subst2] using hm

public theorem Sig.body_inst_typed (hΔ : ⊢ Δ) (c : Fin _) (k : Fin Δ[c].arity)
    (hF : Δ ∣ Γ ⊢ F ∶ Π̶ Δ[c].indexTy (𝓤 L)) (hL : Δ[c].level ≤ L)
    (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy) : Δ ∣ Γ ⊢ Δ[c].body k [/ F , j ] ∶ 𝓤 L := by
  simpa [Sig.decl_body_subst2] using Positive.typed (θ := Subst.pair F j) hL
    ⟨hF, by simpa using Sig.mu_index_env hj⟩ (Sig.decl_positive hΔ c k)

public theorem Sig.method_arg_typed (hΔ : ⊢ Δ) (c : Fin _) (k : Fin Δ[c].arity)
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ) :
    Δ ∣ Γ ∷ Δ[c].indexTy ⊢ Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ] ∶ 𝓤 (max Δ[c].level ℓ) :=
  Sig.body_inst_typed hΔ c k
    (by simpa [Tm.weaken, Tm.rename_eq_subst] using
      (Sig.total_fam hΔ c hP).weaken (υ := Δ[c].indexTy))
    (le_max_left _ _) (by simpa using DefEq.var (.here (Γ := Γ) (τ := Δ[c].indexTy)))

theorem Sig.motive_weaken (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 q) :
    Δ ∣ Γ ∷ Δ[c].indexTy ∷ C ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P.weakenUnder2 ∶ 𝓤 q := by
  have hr : Ren.WellTyped (Ren.succ.comp Ren.succ).lift.lift (Γ ∷ Δ[c].indexTy ∷ μ c # 0)
      (Γ ∷ Δ[c].indexTy ∷ C ∷ Δ[c].indexTy ∷ μ c # 0) :=
    Ren.WellTyped.lift_eq (Ren.WellTyped.lift_eq (Ren.WellTyped.succ_succ _ _)
      (by simp [Tm.rename_eq_subst])) rfl
  simpa [Tm.weakenUnder2] using hP.rename hr

public theorem Sig.method_ctor_typed (hΔ : ⊢ Δ) (c : Fin _) (k : Fin Δ[c].arity)
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 q) :
    Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ Tm.ctor c k (Δ[c].comap k # 1 # 0) ∶ μ c # 1 := by
  have hj : Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ # 1 ∶ Δ[c].indexTy :=
    by simpa using DefEq.var (.there (.here (τ := Δ[c].indexTy)))
  refine DefEq.ctor hj (Sig.comap_typed hΔ c k (Sig.motive_weaken hP) hj ?_)
  simpa [Sig.decl_body_subst2, Tm.weakenUnder2, Tm.weaken, Decl.total, Ren.lift_comp,
    -Subst.pair_eq_inst] using
    DefEq.var (.here (Γ := Γ ∷ Δ[c].indexTy) (τ := Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]))

public theorem Sig.argTy_typed (hΔ : ⊢ Δ) (c : Fin _) (k : Fin Δ[c].arity)
    (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy) : Δ ∣ Γ ⊢ Δ[c].body k [/ ƛ (μ c # 0) , j ] ∶ 𝓤 Δ[c].level :=
  Sig.body_inst_typed hΔ c k (Sig.mu_fam hΔ c Γ) le_rfl hj

public theorem Sig.argTy_congr (hΔ : ⊢ Δ) (c : Fin _) (k : Fin Δ[c].arity) (hΓ : Δ ⊢ Γ)
    (hj : Δ ∣ Γ ⊢ j ≡ j' ∶ Δ[c].indexTy) :
    Δ ∣ Γ ⊢ Δ[c].body k [/ ƛ (μ c # 0) , j ] ≡ Δ[c].body k [/ ƛ (μ c # 0) , j' ] ∶ 𝓤 Δ[c].level := by
  simpa [Tm.subst1, Tm.subst2_subst] using (Sig.argTy_typed (j := # 0) hΔ c k (by
    simpa using DefEq.var (.here (Γ := Γ) (τ := Δ[c].indexTy)))).subst1_congr hΓ
      (Sig.indexTy_typed hΔ c Γ) hj

public theorem Sig.totalBody_typed (hΔ : ⊢ Δ) (c : Fin _) (k : Fin Δ[c].arity)
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 q) (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy) :
    Δ ∣ Γ ⊢ Δ[c].body k [/ Δ[c].total P , j ] ∶ 𝓤 (max Δ[c].level q) :=
  Sig.body_inst_typed hΔ c k (Sig.total_fam hΔ c hP) (le_max_left _ _) hj

public theorem Sig.methodTy_typed (hΔ : ⊢ Δ) (c : Fin _) (k : Fin Δ[c].arity)
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 q) :
    Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ Δ[c].methodTy k P ∶ 𝓤 q := by
  have hj : Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ # 1 ∶ Δ[c].indexTy :=
    by simpa using DefEq.var (.there (.here (τ := Δ[c].indexTy)))
  simpa [Decl.methodTy, Tm.subst2] using DefEq.subst2 (Sig.motive_weaken hP) hj
    (by simpa [Tm.subst1] using Sig.method_ctor_typed hΔ c k hP)

public theorem Sig.mu_motive_typed (c : Fin _) :
    Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ μ c # 1 ∶ 𝓤 Δ[c].level :=
  .mu (by simpa using DefEq.var (.there (.here (τ := Δ[c].indexTy))))

public theorem Sig.elimη_lhs_typed (hΔ : ⊢ Δ) (c : Fin _) (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy)
    (ht : Δ ∣ Γ ⊢ t ∶ μ c j) : Δ ∣ Γ ⊢ Tm.elim c Δ[c].arity Δ[c].etaMethods j t ∶ μ c j :=
  .elim (Sig.mu_motive_typed c) (fun k => Sig.method_ctor_typed hΔ c k (Sig.mu_motive_typed c)) hj
    ht
