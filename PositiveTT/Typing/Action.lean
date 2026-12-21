module

public import PositiveTT.Typing.Positivity
public import PositiveTT.Typing.Congruence
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

@[simp]
public theorem Polarity.src_weakenMap (p : Polarity) (a b : Tm s (n + 2)) :
    p.src a.weakenMap b.weakenMap = (p.src a b).weakenMap := by
  cases p <;> rfl

@[simp]
theorem Subst.ren_succ_comp (π : Subst (m + 1) k s) : (Subst.ren Ren.succ).comp π = π.tail :=
  rfl

public structure ActEnv (Δ : Sig s) (I : Tm s 0) (L₀ L₁ : Nat) (Γ : Ctx s n)
    (ρ ρ' : Subst n m s) (F₀ F₁ : Tm s m) (Ψ : Ctx s m) (f : Tm s (m + 2)) : Prop where
  ctx : Δ ⊢ Γ
  index : ∃ q, Δ ∣ Γ ⊢ I.ofClosed ∶ 𝓤 q
  sub : Subst.WellTyped Δ ρ Γ Ψ
  sub' : Subst.WellTyped Δ ρ' Γ Ψ
  conv : ∀ {x K}, Γ ∋ x ∶ K → Δ ∣ Ψ ⊢ ρ x ≡ ρ' x ∶ K.subst ρ
  fam₀ : Δ ∣ Ψ ⊢ F₀ ∶ Π̶ I.ofClosed (𝓤 L₀)
  fam₁ : Δ ∣ Ψ ⊢ F₁ ∶ Π̶ I.ofClosed (𝓤 L₁)
  map : ∀ {k} {π : Subst m k s} {Φ a a' u u'}, Subst.WellTyped Δ π Ψ Φ →
    Δ ∣ Φ ⊢ a ≡ a' ∶ I.ofClosed → Δ ∣ Φ ⊢ u ≡ u' ∶ (F₀.subst π) a →
    Δ ∣ Φ ⊢ f.subst ((π.extend a).extend u) ≡ f.subst ((π.extend a').extend u')
      ∶ (F₁.subst π) a

theorem ActEnv.congr (hE : ActEnv Δ I L₀ L₁ Γ ρ ρ' F₀ F₁ Ψ f) (hT : Δ ∣ Γ ⊢ T ∶ 𝓤 q)
    (ht : Δ ∣ Γ ⊢ t ∶ T) : Δ ∣ Ψ ⊢ t.subst ρ ≡ t.subst ρ' ∶ T.subst ρ :=
  DefEq.subst_congr hE.ctx hT ht hE.sub hE.sub' hE.conv

theorem ActEnv.inst (hE : ActEnv Δ I L₀ L₁ Γ ρ ρ' F₀ F₁ Ψ f) (p : Polarity) :
    Instantiation Δ I (p.src L₁ L₀) Γ (ρ.inst (p.src F₁ F₀)) Ψ := by
  cases p
  · exact ⟨by simpa [Polarity.src] using hE.fam₁, by simpa using hE.sub⟩
  · exact ⟨by simpa [Polarity.src] using hE.fam₀, by simpa using hE.sub⟩

theorem ActEnv.inst₀ (hE : ActEnv Δ I L₀ L₁ Γ ρ ρ' F₀ F₁ Ψ f) :
    Instantiation Δ I L₀ Γ (ρ.inst F₀) Ψ :=
  ⟨by simpa using hE.fam₀, by simpa using hE.sub⟩

theorem ActEnv.pick (hf : ActEnv Δ I L₀ L₁ Γ ρ ρ' F₀ F₁ Ψ f)
    (hg : ActEnv Δ I L₁ L₀ Γ ρ ρ' F₁ F₀ Ψ g) (p : Polarity) :
    ActEnv Δ I (p.src L₀ L₁) (p.src L₁ L₀) Γ ρ ρ' (p.src F₀ F₁) (p.src F₁ F₀) Ψ (p.src f g) := by
  cases p
  · exact hf
  · exact hg

theorem ActEnv.map_weaken (hE : ActEnv Δ I L₀ L₁ Γ ρ ρ' F₀ F₁ Ψ f) :
    ∀ {k} {π : Subst _ k _} {Φ a a' u u'}, Subst.WellTyped Δ π (Ψ ∷ C) Φ →
    Δ ∣ Φ ⊢ a ≡ a' ∶ I.ofClosed → Δ ∣ Φ ⊢ u ≡ u' ∶ ((⇡ F₀).subst π) a →
    Δ ∣ Φ ⊢ f.weakenMap.subst ((π.extend a).extend u) ≡ f.weakenMap.subst ((π.extend a').extend u')
      ∶ ((⇡ F₁).subst π) a := fun hπ ha hu => by
  simpa [Tm.weakenMap_subst_extend, Tm.weaken_subst_tail] using
    hE.map hπ.tail ha (by simpa [Tm.weaken_subst_tail] using hu)

theorem ActEnv.lift (hE : ActEnv Δ I L₀ L₁ Γ ρ ρ' F₀ F₁ Ψ f) (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 q) :
    ActEnv Δ I L₀ L₁ (Γ ∷ A) ρ.lift ρ'.lift (⇡ F₀) (⇡ F₁) (Ψ ∷ A.subst ρ) f.weakenMap where
  ctx := WfCtx.cons hE.ctx hA
  index := have ⟨q, h⟩ := hE.index; ⟨q, Tm.weaken_ofClosed I ▸ DefEq.weaken (υ := A) h⟩
  sub := hE.sub.lift
  sub' := hE.sub'.lift_conv
    (DefEq.conv (DefEq.var LookupCtx.here) (DefEq.weaken (hE.congr DefEq.u hA)))
  conv hx := by
    rcases hx.inv rfl with ⟨rfl, rfl⟩ | ⟨y, K, rfl, rfl, hy⟩
    · simpa using DefEq.var (Δ := Δ) (LookupCtx.here (Γ := Ψ) (τ := A.subst ρ))
    · simpa using DefEq.weaken (υ := A.subst ρ) (hE.conv hy)
  fam₀ := Tm.weaken_family I L₀ ▸ DefEq.weaken hE.fam₀
  fam₁ := Tm.weaken_family I L₁ ▸ DefEq.weaken hE.fam₁
  map := hE.map_weaken

theorem ActEnv.weaken (hE : ActEnv Δ I L₀ L₁ Γ ρ ρ' F₀ F₁ Ψ f) :
    ActEnv Δ I L₀ L₁ Γ ρ.weaken ρ'.weaken (⇡ F₀) (⇡ F₁) (Ψ ∷ C) f.weakenMap where
  ctx := hE.ctx
  index := hE.index
  sub := hE.sub.weaken
  sub' := hE.sub'.weaken
  conv hx := by simpa [Tm.subst_weaken] using DefEq.weaken (υ := C) (hE.conv hx)
  fam₀ := Tm.weaken_family I L₀ ▸ DefEq.weaken hE.fam₀
  fam₁ := Tm.weaken_family I L₁ ▸ DefEq.weaken hE.fam₁
  map := hE.map_weaken

theorem ActEnv.extend (hE : ActEnv Δ I L₀ L₁ Γ ρ ρ' F₀ F₁ Ψ f) (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 q)
    (hu : Δ ∣ Ψ ⊢ u ≡ u' ∶ A.subst ρ) :
    ActEnv Δ I L₀ L₁ (Γ ∷ A) (ρ.extend u) (ρ'.extend u') F₀ F₁ Ψ f where
  ctx := WfCtx.cons hE.ctx hA
  index := have ⟨q, h⟩ := hE.index; ⟨q, Tm.weaken_ofClosed I ▸ DefEq.weaken (υ := A) h⟩
  sub := hE.sub.extend hu.wf_left
  sub' := hE.sub'.extend (hu.wf_right.conv (hE.congr DefEq.u hA))
  conv hx := by
    rcases hx.inv rfl with ⟨rfl, rfl⟩ | ⟨y, K, rfl, rfl, hy⟩
    · simpa [Tm.weaken_subst_extend] using hu
    · simpa [Tm.weaken_subst_extend] using hE.conv hy
  fam₀ := hE.fam₀
  fam₁ := hE.fam₁
  map := hE.map

theorem Positive.act_trivial (B : Tm s (n + 1)) (ρ : Subst n m s)
    (hocc : B.occurs (Fin.last n) = false) (ht : Δ ∣ Ψ ⊢ t ≡ t' ∶ B.subst (ρ.inst F)) :
    Δ ∣ Ψ ⊢ B.act (Fin.last n) θ f t ≡ B.act (Fin.last n) θ' f t' ∶ B.subst (ρ.inst F') := by
  simpa [Tm.act_of_not_occurs _ hocc, B.subst_inst_agree hocc ρ F' F] using ht

theorem Positive.act_or (B : Tm s (n + 1)) (ρ : Subst n m s)
    (hmain : B.occurs (Fin.last n) = true →
      Δ ∣ Ψ ⊢ B.act (Fin.last n) θ f t ≡ B.act (Fin.last n) θ' f t' ∶ B.subst (ρ.inst F'))
    (ht : Δ ∣ Ψ ⊢ t ≡ t' ∶ B.subst (ρ.inst F)) :
    Δ ∣ Ψ ⊢ B.act (Fin.last n) θ f t ≡ B.act (Fin.last n) θ' f t' ∶ B.subst (ρ.inst F') := by
  cases h : B.occurs (Fin.last n)
  · exact Positive.act_trivial B ρ h ht
  · exact hmain h

theorem DefEq.app_zero (h : Δ ∣ Γ ⊢ t ≡ t' ∶ Π̶ τ υ) : Δ ∣ Γ ∷ τ ⊢ ⇡ t # 0 ≡ ⇡ t' # 0 ∶ υ := by
  simpa [Tm.weaken, Tm.rename_succ_lift_subst1] using
    DefEq.app (DefEq.weaken (υ := τ) h) (DefEq.var LookupCtx.here)

theorem DefEq.app_weaken (h : Δ ∣ Γ ⊢ t ≡ t' ∶ Π̶ X ⇡ Y) (ha : Δ ∣ Γ ∷ C ⊢ a ≡ a' ∶ ⇡ X) :
    Δ ∣ Γ ∷ C ⊢ ⇡ t a ≡ ⇡ t' a' ∶ ⇡ Y := by
  have h' := DefEq.app (DefEq.weaken (υ := C) h) ha
  rwa [Tm.weaken_rename, Tm.weaken_subst1] at h'

public theorem Positive.act_congr (ρ ρ' : Subst n m s) (hB : Δ ∣ Γ ⊢[p, I, ℓ] B)
    (hE : ActEnv Δ I L₀ L₁ Γ ρ ρ' F₀ F₁ Ψ f) (h₀ : ℓ ≤ L₀) (h₁ : ℓ ≤ L₁) (θ θ' : Subst (n + 1) m s)
    (hθ : (Subst.ren Ren.castSucc).comp θ = ρ) (hθ' : (Subst.ren Ren.castSucc).comp θ' = ρ')
    (ht : Δ ∣ Ψ ⊢ t ≡ t' ∶ B.subst (Subst.inst ρ (p.src F₀ F₁))) :
    Δ ∣ Ψ ⊢ B.act (Fin.last n) θ f t ≡ B.act (Fin.last n) θ' f t'
      ∶ B.subst (Subst.inst ρ (p.src F₁ F₀)) := by
  have hℓ : ∀ p : Polarity, ℓ ≤ p.src L₁ L₀ := fun p => by cases p <;> assumption
  induction hB generalizing m Ψ F₀ F₁ f t t' with
  | leaf hA => exact Positive.act_trivial _ _ (Tm.occurs_castSucc _) ht
  | family ha =>
    have ⟨_, hI⟩ := hE.index
    simp [Polarity.src, hθ, hθ'] at ht ⊢
    simpa [Tm.subst2] using hE.map Subst.WellTyped.id
      (by simpa [-Tm.ofClosed, Tm.ofClosed_subst] using hE.congr hI ha) (by simpa using ht)
  | pi hA hB ih =>
    refine Positive.act_or _ ρ (fun hocc => ?_) ht
    simp at hocc ht
    simp [hocc]
    refine DefEq.lam (by simpa using Positive.typed (hℓ _) ((hE.lift hA).inst _) hB)
      (DefEq.subst hA hE.sub) ?_
    simpa using ih _ _ (hE.lift hA) θ.lift θ'.lift (by simp [hθ]) (by simp [hθ'])
      (by simpa using DefEq.app_zero ht)
  | sigma hA hB ih =>
    refine Positive.act_or _ ρ (fun hocc => ?_) ht
    simp at hocc ht
    simp [hocc]
    refine DefEq.pair (DefEq.subst hA hE.sub)
      (by simpa using Positive.typed (hℓ _) ((hE.lift hA).inst _) hB) (DefEq.fst ht) ?_
    simpa using ih _ _ (hE.extend hA (DefEq.fst ht)) (θ.extend (pr₁ t)) (θ'.extend (pr₁ t'))
      (by simp [hθ]) (by simp [hθ']) (by simpa using DefEq.snd ht)
  | @arr _ _ B₁ q B₂ h₁ h₂ ih₁ ih₂ =>
    refine Positive.act_or _ ρ (fun hocc => ?_) ht
    simp at hocc ht
    simp [hocc]
    refine DefEq.lam (DefEq.weaken (Positive.typed (hℓ q) (hE.inst q) h₂))
      (Positive.typed (hℓ q) (hE.inst q) h₁) ?_
    have hE' := hE.weaken (C := B₁.subst (ρ.inst (q.src F₁ F₀)))
    simpa using ih₂ _ _ hE' θ.weaken θ'.weaken (by simp [hθ]) (by simp [hθ'])
      (by simpa using DefEq.app_weaken ht
            (by simpa using ih₁ _ _ hE' θ.weaken θ'.weaken (by simp [hθ]) (by simp [hθ'])
                  (by simpa using DefEq.var LookupCtx.here)))
  | prod h₁ h₂ ih₁ ih₂ =>
    refine Positive.act_or _ ρ (fun hocc => ?_) ht
    simp at hocc ht
    simp [hocc]
    refine DefEq.pair (Positive.typed (hℓ _) (hE.inst _) h₁)
      (DefEq.weaken (Positive.typed (hℓ _) (hE.inst _) h₂)) (ih₁ _ _ hE θ θ' hθ hθ' (DefEq.fst ht))
        ?_
    simpa using ih₂ _ _ hE θ θ' hθ hθ' (by simpa using DefEq.snd ht)

@[expose]
public def Retract (Δ : Sig s) (I : Tm s 0) (Ψ : Ctx s m) (F : Tm s m) (f g : Tm s (m + 2)) :
    Prop :=
  ∀ {k} {π : Subst m k s} {Φ a u}, Subst.WellTyped Δ π Ψ Φ → Δ ∣ Φ ⊢ a ∶ I.ofClosed →
    Δ ∣ Φ ⊢ u ∶ (F.subst π) a →
    Δ ∣ Φ ⊢ g.subst ((π.extend a).extend (f.subst ((π.extend a).extend u))) ≡ u ∶ (F.subst π) a

theorem Retract.weaken (h : Retract Δ I Ψ F f g) :
    Retract Δ I (Ψ ∷ C) (⇡ F) f.weakenMap g.weakenMap :=
  fun hπ ha hu => by
    simpa [Tm.weakenMap_subst_extend, Tm.weaken_subst_tail] using
      h hπ.tail ha (by simpa [Tm.weaken_subst_tail] using hu)

theorem DefEq.lam_app_weaken (hN : Δ ∣ Γ ∷ τ ⊢ N ∶ υ) (hX : Δ ∣ Γ ∷ C ⊢ X ∶ ⇡ τ) :
    Δ ∣ Γ ∷ C ⊢ ⇡ (ƛ N) X ≡ N.subst (Subst.head X) ∶ υ.subst (Subst.head X) := by
  have hr : Ren.WellTyped Ren.succ Γ (Γ ∷ C) := fun hx => LookupCtx.there hx
  have h := DefEq.lamβ (DefEq.rename hN hr.lift) hX
  rwa [Tm.rename_succ_lift_subst1, Tm.rename_succ_lift_subst1] at h

theorem Positive.cancel_or (B : Tm s (n + 1))
    (hmain : B.occurs (Fin.last n) = true →
      Δ ∣ Ψ ⊢ B.act (Fin.last n) θ g (B.act (Fin.last n) θ f u) ≡ u ∶ T)
    (hu : Δ ∣ Ψ ⊢ u ∶ T) :
    Δ ∣ Ψ ⊢ B.act (Fin.last n) θ g (B.act (Fin.last n) θ f u) ≡ u ∶ T := by
  cases h : B.occurs (Fin.last n)
  · simpa [Tm.act_of_not_occurs _ h] using hu
  · exact hmain h

public theorem Positive.act_cancel (ρ : Subst n m s) (hB : Δ ∣ Γ ⊢[p, I, ℓ] B)
    (hf : ActEnv Δ I L₀ L₁ Γ ρ ρ F₀ F₁ Ψ f) (hg : ActEnv Δ I L₁ L₀ Γ ρ ρ F₁ F₀ Ψ g)
    (h₀ : ℓ ≤ L₀) (h₁ : ℓ ≤ L₁) (hr : Retract Δ I Ψ F₀ f g) (θ : Subst (n + 1) m s)
    (hθ : (Subst.ren Ren.castSucc).comp θ = ρ) (hu : Δ ∣ Ψ ⊢ u ∶ B.subst (ρ.inst F₀)) :
    Δ ∣ Ψ ⊢ B.act (Fin.last n) θ (p.src g f) (B.act (Fin.last n) θ (p.src f g) u) ≡ u
      ∶ B.subst (ρ.inst F₀) := by
  have hl : ∀ q : Polarity, ℓ ≤ q.src L₀ L₁ := fun q => by cases q <;> assumption
  have hl' : ∀ q : Polarity, ℓ ≤ q.src L₁ L₀ := fun q => by cases q <;> assumption
  induction hB generalizing m Ψ F₀ F₁ f g u with
  | leaf hA => simpa using hu
  | family ha =>
    simp [Polarity.src, hθ] at hu ⊢
    simpa [Tm.subst2] using hr Subst.WellTyped.id
      (by simpa [-Tm.ofClosed, Tm.ofClosed_subst] using DefEq.subst ha hf.sub) (by simpa using hu)
  | @pi _ _ A q B hA hB ih =>
    refine Positive.cancel_or _ (fun hocc => ?_) hu
    simp at hocc hu
    simp [hocc]
    have hM := Positive.act_congr _ _ hB ((hf.pick hg q).lift hA) (hl q) (hl' q) θ.lift θ.lift
      (by simp [hθ]) (by simp [hθ]) (by simpa using DefEq.app_zero hu)
    refine (DefEq.lam (Positive.typed h₀ (hf.lift hA).inst₀ hB) (DefEq.subst hA hf.sub)
      (DefEq.trans (t₂ := B.act (Fin.last _) θ.lift (q.src g f).weakenMap
        (B.act (Fin.last _) θ.lift (q.src f g).weakenMap (⇡ u # 0))) ?_ ?_)).trans
          (DefEq.lamη hu).symm
    · simpa using Positive.act_congr _ _ hB ((hg.pick hf q).lift hA) (hl' q) (hl q) θ.lift θ.lift
        (by simp [hθ]) (by simp [hθ])
        (by simpa using DefEq.lam_app_weaken hM.wf_left (DefEq.var LookupCtx.here))
    · simpa using ih _ (hf.lift hA) (hg.lift hA) hr.weaken θ.lift (by simp [hθ]) (DefEq.app_zero hu)
  | @sigma _ _ A q B hA hB ih =>
    have hθe : ∀ a, (Subst.ren Ren.castSucc).comp (θ.extend a) = ρ.extend a := fun a => by simp [hθ]
    refine Positive.cancel_or _ (fun hocc => ?_) hu
    simp at hocc hu
    simp [hocc]
    have hM := Positive.act_congr _ _ hB ((hf.pick hg q).extend hA (DefEq.fst hu)) (hl q) (hl' q)
      _ _ (hθe _) (hθe _) (by simpa using DefEq.snd hu)
    have hM' : Δ ∣ Ψ ⊢ B.act (Fin.last _) (θ.extend (pr₁ u)) (q.src f g) (pr₂ u)
        ∶ (B.subst (ρ.lift.inst ⇡ F₁)) [/ pr₁ u ] := by simpa using hM.wf_left
    have hfst := DefEq.fstβ (DefEq.fst hu) hM'
    have hc := Positive.act_congr _ _ hB ((hg.pick hf q).extend hA hfst.symm) (hl' q) (hl q) _ _
      (hθe _) (hθe _) (by simpa using (DefEq.sndβ (DefEq.fst hu) hM').symm)
    simp at hc
    refine (DefEq.trans (DefEq.pairη hu) (DefEq.pair (DefEq.subst hA hf.sub)
      (Positive.typed h₀ (hf.lift hA).inst₀ hB) hfst.symm ?_)).symm
    simpa using (ih _ (hf.extend hA (DefEq.fst hu)) (hg.extend hA (DefEq.fst hu)) hr _ (hθe _)
      (by simpa using DefEq.snd hu)).symm.trans hc
  | @arr _ _ B₁ q B₂ h₁ h₂ ih₁ ih₂ =>
    refine Positive.cancel_or _ (fun hocc => ?_) hu
    simp at hocc hu
    simp [hocc]
    have hf₀ := hf.weaken (C := B₁.subst (ρ.inst F₀))
    have hg₀ := hg.weaken (C := B₁.subst (ρ.inst F₀))
    have hY := Positive.act_congr _ _ h₁ ((hf.pick hg q).weaken (C := B₁.subst (ρ.inst F₁)))
      (hl q) (hl' q) θ.weaken θ.weaken (by simp [hθ]) (by simp [hθ])
      (by simpa using DefEq.var LookupCtx.here)
    have hN := Positive.act_congr _ _ h₂ ((hf.pick hg q).weaken (C := B₁.subst (ρ.inst F₁)))
      (hl q) (hl' q) θ.weaken θ.weaken (by simp [hθ]) (by simp [hθ])
      (by simpa using DefEq.app_weaken hu (by simpa using hY))
    have hX := Positive.act_congr _ _ h₁ ((hg.pick hf q).weaken (C := B₁.subst (ρ.inst F₀)))
      (hl' q) (hl q) θ.weaken θ.weaken (by simp [hθ]) (by simp [hθ])
      (by simpa using DefEq.var LookupCtx.here)
    have hF := Positive.act_congr _ _ h₂ ((hf.pick hg q).weaken (C := B₁.subst (ρ.inst F₀)))
      (hl q) (hl' q) θ.weaken θ.weaken (by simp [hθ]) (by simp [hθ])
      (by simpa using DefEq.app_weaken hu
            (by simpa using ih₁ _ hf₀ hg₀ hr.weaken θ.weaken (by simp [hθ])
                  (by simpa using DefEq.var LookupCtx.here)))
    have hG := Positive.act_congr _ _ h₂ ((hg.pick hf q).weaken (C := B₁.subst (ρ.inst F₀)))
      (hl' q) (hl q) θ.weaken θ.weaken (by simp [hθ]) (by simp [hθ])
      (by simpa using (DefEq.lam_app_weaken hN.wf_left (by simpa using hX.wf_left)).trans
            (by simpa using hF))
    simp at hG
    refine (DefEq.lam (DefEq.weaken (Positive.typed h₀ hf.inst₀ h₂)) (Positive.typed h₀ hf.inst₀ h₁)
      (hG.trans ?_)).trans (DefEq.lamη hu).symm
    simpa using ih₂ _ hf₀ hg₀ hr.weaken θ.weaken (by simp [hθ])
      (by simpa using DefEq.app_weaken hu (DefEq.var LookupCtx.here))
  | @prod _ _ q B₁ B₂ h₁ h₂ ih₁ ih₂ =>
    refine Positive.cancel_or _ (fun hocc => ?_) hu
    simp at hocc hu
    simp [hocc]
    have hx := (Positive.act_congr _ _ h₁ (hf.pick hg q) (hl q) (hl' q) θ θ hθ hθ
      (by simpa using DefEq.fst hu)).wf_left
    have hy : Δ ∣ Ψ ⊢ B₂.act (Fin.last _) θ (q.src f g) (pr₂ u)
        ∶ (⇡ (B₂.subst (ρ.inst F₁))) [/ B₁.act (Fin.last _) θ (q.src f g) (pr₁ u) ] := by
      simpa using (Positive.act_congr _ _ h₂ (hf.pick hg q) (hl q) (hl' q) θ θ hθ hθ
        (by simpa using DefEq.snd hu)).wf_left
    have e₁ := Positive.act_congr _ _ h₁ (hg.pick hf q) (hl' q) (hl q) θ θ hθ hθ
      (by simpa using DefEq.fstβ (by simpa using hx) hy)
    have e₂ := Positive.act_congr _ _ h₂ (hg.pick hf q) (hl' q) (hl q) θ θ hθ hθ
      (by simpa using DefEq.sndβ (by simpa using hx) hy)
    simp at e₁ e₂
    refine (DefEq.pair (Positive.typed h₀ hf.inst₀ h₁) (DefEq.weaken
      (Positive.typed h₀ hf.inst₀ h₂))
      (e₁.trans (by simpa using ih₁ _ hf hg hr θ hθ (by simpa using DefEq.fst hu))) ?_).trans
      (DefEq.pairη hu).symm
    simpa using e₂.trans (by simpa using ih₂ _ hf hg hr θ hθ (by simpa using DefEq.snd hu))
