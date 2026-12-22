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
    Δ ∣ Φ ⊢ f.subst ((π.extend a).extend u) ≡ f.subst ((π.extend a').extend u') ∶ (F₁.subst π) a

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
    (hg : ActEnv Δ I L₂ L₃ Γ ρ ρ' F₂ F₃ Ψ g) (p : Polarity) :
    ActEnv Δ I (p.src L₀ L₂) (p.src L₁ L₃) Γ ρ ρ' (p.src F₀ F₂) (p.src F₁ F₃) Ψ (p.src f g) := by
  cases p
  · exact hf
  · exact hg

theorem ActEnv.map_weaken (hE : ActEnv Δ I L₀ L₁ Γ ρ ρ' F₀ F₁ Ψ f) :
    ∀ {k} {π : Subst _ k _} {Φ a a' u u'}, Subst.WellTyped Δ π (Ψ ∷ C) Φ →
    Δ ∣ Φ ⊢ a ≡ a' ∶ I.ofClosed → Δ ∣ Φ ⊢ u ≡ u' ∶ ((⇡ F₀).subst π) a →
    Δ ∣ Φ ⊢ f.weakenMap.subst ((π.extend a).extend u) ≡ f.weakenMap.subst ((π.extend a').extend u') ∶ ((⇡ F₁).subst π) a := fun hπ ha hu => by
  simpa [Tm.weakenMap_subst_extend, Subst.ren_succ_comp, Tm.weaken_subst_tail] using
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
  show Δ ∣ Γ ∷ C ⊢ ⇡ t a ≡ ⇡ t' a' ∶ Y.rename Ren.succ
  simpa using DefEq.app (DefEq.weaken (υ := C) h) ha

public theorem Positive.act_congr (ρ ρ' : Subst n m s) (hB : Δ ∣ Γ ⊢[p, I, ℓ] B)
    (hE : ActEnv Δ I L₀ L₁ Γ ρ ρ' F₀ F₁ Ψ f) (h₀ : ℓ ≤ L₀) (h₁ : ℓ ≤ L₁) (θ θ' : Subst (n + 1) m s)
    (hθ : (Subst.ren Ren.castSucc).comp θ = ρ) (hθ' : (Subst.ren Ren.castSucc).comp θ' = ρ')
    (ht : Δ ∣ Ψ ⊢ t ≡ t' ∶ B.subst (Subst.inst ρ (p.src F₀ F₁))) :
    Δ ∣ Ψ ⊢ B.act (Fin.last n) θ f t ≡ B.act (Fin.last n) θ' f t' ∶ B.subst (Subst.inst ρ (p.src F₁ F₀)) := by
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
    simpa [Tm.weakenMap_subst_extend, Subst.ren_succ_comp, Tm.weaken_subst_tail] using
      h hπ.tail ha (by simpa [Tm.weaken_subst_tail] using hu)

theorem DefEq.lam_app_weaken (hN : Δ ∣ Γ ∷ τ ⊢ N ∶ υ) (hX : Δ ∣ Γ ∷ C ⊢ X ∶ ⇡ τ) :
    Δ ∣ Γ ∷ C ⊢ ⇡ (ƛ N) X ≡ N.subst (Subst.head X) ∶ υ.subst (Subst.head X) := by
  have hr : Ren.WellTyped Ren.succ Γ (Γ ∷ C) := fun hx => LookupCtx.there hx
  simpa [Tm.weaken, Tm.rename_succ_lift_subst1] using DefEq.lamβ (DefEq.rename hN hr.lift) hX

@[expose]
public def Identity (Δ : Sig s) (I : Tm s 0) (Ψ : Ctx s m) (F : Tm s m) (h : Tm s (m + 2)) : Prop :=
  ∀ {k} {π : Subst m k s} {Φ a u}, Subst.WellTyped Δ π Ψ Φ → Δ ∣ Φ ⊢ a ∶ I.ofClosed →
    Δ ∣ Φ ⊢ u ∶ (F.subst π) a → Δ ∣ Φ ⊢ h.subst ((π.extend a).extend u) ≡ u ∶ (F.subst π) a

theorem Identity.weaken (hi : Identity Δ I Ψ F h) : Identity Δ I (Ψ ∷ C) (⇡ F) h.weakenMap :=
  fun hπ ha hu => by
    simpa [Tm.weakenMap_subst_extend, Subst.ren_succ_comp, Tm.weaken_subst_tail] using
      hi hπ.tail ha (by simpa [Tm.weaken_subst_tail] using hu)

theorem Positive.id_or (B : Tm s (n + 1))
    (hmain : B.occurs (Fin.last n) = true → Δ ∣ Ψ ⊢ B.act (Fin.last n) θ h u ≡ u ∶ T)
    (hu : Δ ∣ Ψ ⊢ u ∶ T) : Δ ∣ Ψ ⊢ B.act (Fin.last n) θ h u ≡ u ∶ T := by
  cases hocc : B.occurs (Fin.last n)
  · simpa [Tm.act_of_not_occurs _ hocc] using hu
  · exact hmain hocc

public theorem Positive.act_id (ρ : Subst n m s) (hB : Δ ∣ Γ ⊢[p, I, ℓ] B)
    (hh : ActEnv Δ I L L Γ ρ ρ F F Ψ h) (hL : ℓ ≤ L) (hi : Identity Δ I Ψ F h)
    (θ : Subst (n + 1) m s) (hθ : (Subst.ren Ren.castSucc).comp θ = ρ)
    (hu : Δ ∣ Ψ ⊢ u ∶ B.subst (ρ.inst F)) :
    Δ ∣ Ψ ⊢ B.act (Fin.last n) θ h u ≡ u ∶ B.subst (ρ.inst F) := by
  induction hB generalizing m Ψ F h u with
  | leaf hA => simpa using hu
  | family ha =>
    simp [hθ] at hu ⊢
    simpa [Tm.subst2] using hi Subst.WellTyped.id
      (by simpa [-Tm.ofClosed, Tm.ofClosed_subst] using DefEq.subst ha hh.sub) (by simpa using hu)
  | pi hA hB ih =>
    refine Positive.id_or _ (fun hocc => ?_) hu
    simp at hocc hu
    simp [hocc]
    refine (DefEq.lam (Positive.typed hL (hh.lift hA).inst₀ hB) (DefEq.subst hA hh.sub)
      ?_).trans (DefEq.lamη hu).symm
    simpa using ih _ (hh.lift hA) hi.weaken θ.lift (by simp [hθ]) (DefEq.app_zero hu)
  | sigma hA hB ih =>
    refine Positive.id_or _ (fun hocc => ?_) hu
    simp at hocc hu
    simp [hocc]
    refine (DefEq.pair (DefEq.subst hA hh.sub) (Positive.typed hL (hh.lift hA).inst₀ hB)
      (DefEq.fst hu) ?_).trans (DefEq.pairη hu).symm
    simpa using ih _ (hh.extend hA (DefEq.fst hu)) hi _ (by simp [hθ])
      (by simpa using DefEq.snd hu)
  | @arr _ _ B₁ q B₂ h₁ h₂ ih₁ ih₂ =>
    refine Positive.id_or _ (fun hocc => ?_) hu
    simp at hocc hu
    simp [hocc]
    have hx := DefEq.app_weaken hu
      (by simpa using ih₁ _ hh.weaken hi.weaken θ.weaken (by simp [hθ])
            (by simpa using DefEq.var (LookupCtx.here (τ := B₁.subst (ρ.inst F)))))
    refine (DefEq.lam (DefEq.weaken (Positive.typed hL hh.inst₀ h₂))
      (Positive.typed hL hh.inst₀ h₁) ?_).trans (DefEq.lamη hu).symm
    simpa using (ih₂ _ hh.weaken hi.weaken θ.weaken (by simp [hθ])
      (by simpa using hx.wf_left)).trans (by simpa using hx)
  | prod h₁ h₂ ih₁ ih₂ =>
    refine Positive.id_or _ (fun hocc => ?_) hu
    simp at hocc hu
    simp [hocc]
    refine (DefEq.pair (Positive.typed hL hh.inst₀ h₁)
      (DefEq.weaken (Positive.typed hL hh.inst₀ h₂)) (ih₁ _ hh hi θ hθ (DefEq.fst hu)) ?_).trans
        (DefEq.pairη hu).symm
    simpa using ih₂ _ hh hi θ hθ (by simpa using DefEq.snd hu)

@[expose]
public def Composite (Δ : Sig s) (I : Tm s 0) (Ψ : Ctx s m) (F₀ F₂ : Tm s m)
    (f g h : Tm s (m + 2)) : Prop :=
  ∀ {k} {π : Subst m k s} {Φ a u}, Subst.WellTyped Δ π Ψ Φ → Δ ∣ Φ ⊢ a ∶ I.ofClosed →
    Δ ∣ Φ ⊢ u ∶ (F₀.subst π) a →
    Δ ∣ Φ ⊢ g.subst ((π.extend a).extend (f.subst ((π.extend a).extend u))) ≡ h.subst ((π.extend a).extend u) ∶ (F₂.subst π) a

theorem Composite.weaken (hc : Composite Δ I Ψ F₀ F₂ f g h) :
    Composite Δ I (Ψ ∷ C) (⇡ F₀) (⇡ F₂) f.weakenMap g.weakenMap h.weakenMap :=
  fun hπ ha hu => by
    simpa [Tm.weakenMap_subst_extend, Subst.ren_succ_comp, Tm.weaken_subst_tail] using
      hc hπ.tail ha (by simpa [Tm.weaken_subst_tail] using hu)

theorem Positive.comp_or (B : Tm s (n + 1)) (ρ : Subst n m s)
    (hmain : B.occurs (Fin.last n) = true →
      Δ ∣ Ψ ⊢ B.act (Fin.last n) θ g (B.act (Fin.last n) θ f u) ≡ B.act (Fin.last n) θ h u ∶ B.subst (ρ.inst F'))
    (hu : Δ ∣ Ψ ⊢ u ∶ B.subst (ρ.inst F)) :
    Δ ∣ Ψ ⊢ B.act (Fin.last n) θ g (B.act (Fin.last n) θ f u) ≡ B.act (Fin.last n) θ h u ∶ B.subst (ρ.inst F') := by
  cases hocc : B.occurs (Fin.last n)
  · simpa [Tm.act_of_not_occurs _ hocc, B.subst_inst_agree hocc ρ F' F] using hu
  · exact hmain hocc

theorem ActEnv.typed (hE : ActEnv Δ I L₀ L₁ Γ ρ ρ' F₀ F₁ Ψ f) (hB : Δ ∣ Γ ⊢[q, I, ℓ] B)
    (h₀ : ℓ ≤ L₀) (h₁ : ℓ ≤ L₁) (p : Polarity) :
    Δ ∣ Ψ ⊢ B.subst (ρ.inst (p.src F₁ F₀)) ∶ 𝓤 (p.src L₁ L₀) :=
  Positive.typed (by cases p <;> assumption) (hE.inst p) hB

theorem Positive.act_inner {ρ : Subst n m s} (hB : Δ ∣ Γ ⊢[p, I, ℓ] B)
    (hf : ActEnv Δ I L₀ L₁ Γ ρ ρ F₀ F₁ Ψ f) (hg : ActEnv Δ I L₁ L₂ Γ ρ ρ F₁ F₂ Ψ g)
    (h₀ : ℓ ≤ L₀) (h₁ : ℓ ≤ L₁) (h₂ : ℓ ≤ L₂) (θ : Subst (n + 1) m s)
    (hθ : (Subst.ren Ren.castSucc).comp θ = ρ) (hu : Δ ∣ Ψ ⊢ u ≡ u' ∶ B.subst (ρ.inst (p.src F₀ F₂))) :
    Δ ∣ Ψ ⊢ B.act (Fin.last n) θ (p.src f g) u ≡ B.act (Fin.last n) θ (p.src f g) u' ∶ B.subst (ρ.inst F₁) := by
  simpa using Positive.act_congr ρ ρ hB (hf.pick hg p) (by cases p <;> assumption)
    (by cases p <;> assumption) θ θ hθ hθ (by simpa using hu)

theorem Positive.act_outer {ρ : Subst n m s} (hB : Δ ∣ Γ ⊢[p, I, ℓ] B)
    (hf : ActEnv Δ I L₀ L₁ Γ ρ ρ F₀ F₁ Ψ f) (hg : ActEnv Δ I L₁ L₂ Γ ρ ρ F₁ F₂ Ψ g)
    (h₀ : ℓ ≤ L₀) (h₁ : ℓ ≤ L₁) (h₂ : ℓ ≤ L₂) (θ : Subst (n + 1) m s)
    (hθ : (Subst.ren Ren.castSucc).comp θ = ρ) (hu : Δ ∣ Ψ ⊢ u ≡ u' ∶ B.subst (ρ.inst F₁)) :
    Δ ∣ Ψ ⊢ B.act (Fin.last n) θ (p.src g f) u ≡ B.act (Fin.last n) θ (p.src g f) u' ∶ B.subst (ρ.inst (p.src F₂ F₀)) := by
  simpa using Positive.act_congr ρ ρ hB (hg.pick hf p) (by cases p <;> assumption)
    (by cases p <;> assumption) θ θ hθ hθ (by simpa using hu)

public theorem Positive.act_comp (ρ : Subst n m s) (hB : Δ ∣ Γ ⊢[p, I, ℓ] B)
    (hf : ActEnv Δ I L₀ L₁ Γ ρ ρ F₀ F₁ Ψ f) (hg : ActEnv Δ I L₁ L₂ Γ ρ ρ F₁ F₂ Ψ g)
    (hh : ActEnv Δ I L₀ L₂ Γ ρ ρ F₀ F₂ Ψ h) (h₀ : ℓ ≤ L₀) (h₁ : ℓ ≤ L₁) (h₂ : ℓ ≤ L₂)
    (hc : Composite Δ I Ψ F₀ F₂ f g h) (θ : Subst (n + 1) m s)
    (hθ : (Subst.ren Ren.castSucc).comp θ = ρ) (hu : Δ ∣ Ψ ⊢ u ∶ B.subst (ρ.inst (p.src F₀ F₂))) :
    Δ ∣ Ψ ⊢ B.act (Fin.last n) θ (p.src g f) (B.act (Fin.last n) θ (p.src f g) u) ≡ B.act (Fin.last n) θ h u ∶ B.subst (ρ.inst (p.src F₂ F₀)) := by
  induction hB generalizing m Ψ F₀ F₁ F₂ f g h u with
  | leaf hA => simpa using hu
  | family ha =>
    simp [Polarity.src, hθ] at hu ⊢
    simpa [Tm.subst2] using hc Subst.WellTyped.id
      (by simpa [-Tm.ofClosed, Tm.ofClosed_subst] using DefEq.subst ha hf.sub) (by simpa using hu)
  | @pi _ _ A q B hA hB ih =>
    refine Positive.comp_or _ ρ (fun hocc => ?_) hu
    simp at hocc hu
    simp [hocc]
    have hM := Positive.act_inner hB (hf.lift hA) (hg.lift hA) h₀ h₁ h₂ θ.lift (by simp [hθ])
      (by simpa using DefEq.app_zero hu)
    refine DefEq.lam (by simpa using (hh.lift hA).typed hB h₀ h₂ q) (DefEq.subst hA hf.sub)
      (DefEq.trans (t₂ := B.act (Fin.last _) θ.lift (q.src g f).weakenMap
        (B.act (Fin.last _) θ.lift (q.src f g).weakenMap (⇡ u # 0))) ?_ ?_)
    · simpa using Positive.act_outer hB (hf.lift hA) (hg.lift hA) h₀ h₁ h₂ θ.lift (by simp [hθ])
        (by simpa using DefEq.lam_app_weaken hM (DefEq.var LookupCtx.here))
    · simpa using ih _ (hf.lift hA) (hg.lift hA) (hh.lift hA) hc.weaken θ.lift (by simp [hθ])
        (by simpa using DefEq.app_zero hu)
  | @sigma _ _ A q B hA hB ih =>
    refine Positive.comp_or _ ρ (fun hocc => ?_) hu
    simp at hocc hu
    simp [hocc]
    have hx := DefEq.fst hu
    have hM : Δ ∣ Ψ ⊢ B.act (Fin.last _) (θ.extend (pr₁ u)) (q.src f g) (pr₂ u) ∶ (B.subst (ρ.lift.inst ⇡ F₁)) [/ pr₁ u ] := by
      simpa using Positive.act_inner hB (hf.extend hA hx) (hg.extend hA hx) h₀ h₁ h₂ _
        (by simp [hθ]) (by simpa using DefEq.snd hu)
    have he := (DefEq.fstβ hx hM).symm
    refine (DefEq.pair (DefEq.subst hA hf.sub) (by simpa using (hh.lift hA).typed hB h₀ h₂ q) he
      (DefEq.trans (t₂ := B.act (Fin.last _) (θ.extend (pr₁ u)) (q.src g f)
        (B.act (Fin.last _) (θ.extend (pr₁ u)) (q.src f g) (pr₂ u))) ?_ ?_)).symm
    · simpa using (ih _ (hf.extend hA hx) (hg.extend hA hx) (hh.extend hA hx) hc
        (θ.extend (pr₁ u)) (by simp [hθ]) (by simpa using DefEq.snd hu)).symm
    · simpa using Positive.act_congr _ _ hB ((hg.pick hf q).extend hA he)
        (by cases q <;> assumption) (by cases q <;> assumption) (θ.extend (pr₁ u)) (θ.extend _)
        (by simp [hθ]) (by simp [hθ]) (by simpa using (DefEq.sndβ hx hM).symm)
  | @arr _ _ B₁ q B₂ hB₁ hB₂ ih₁ ih₂ =>
    refine Positive.comp_or _ ρ (fun hocc => ?_) hu
    simp at hocc hu
    simp [hocc]
    have hN := Positive.act_inner hB₂ hf.weaken hg.weaken h₀ h₁ h₂ θ.weaken (by simp [hθ])
      (by simpa using DefEq.app_weaken hu (by
        simpa using Positive.act_outer hB₁ hf.weaken hg.weaken h₀ h₁ h₂ θ.weaken (by simp [hθ])
          (by simpa using DefEq.var (LookupCtx.here (τ := B₁.subst (ρ.inst F₁))))))
    have hX := Positive.act_inner hB₁ hf.weaken hg.weaken h₀ h₁ h₂ θ.weaken (by simp [hθ])
      (by simpa using DefEq.var (LookupCtx.here (τ := B₁.subst (ρ.inst (q.src F₂ F₀)))))
    have hx := DefEq.app_weaken hu
      (by simpa using ih₁ _ hf.weaken hg.weaken hh.weaken hc.weaken θ.weaken (by simp [hθ])
            (by simpa using DefEq.var (LookupCtx.here (τ := B₁.subst (ρ.inst (q.src F₂ F₀))))))
    have hF := Positive.act_inner hB₂ hf.weaken hg.weaken h₀ h₁ h₂ θ.weaken (by simp [hθ])
      (by simpa using hx)
    refine DefEq.lam (DefEq.weaken (hh.typed hB₂ h₀ h₂ q)) (hh.typed hB₁ h₀ h₂ q)
      (DefEq.trans (t₂ := B₂.act (Fin.last _) θ.weaken (q.src g f).weakenMap
        (B₂.act (Fin.last _) θ.weaken (q.src f g).weakenMap
          (⇡ u (B₁.act (Fin.last _) θ.weaken h.weakenMap (# 0))))) ?_ ?_)
    · simpa using Positive.act_outer hB₂ hf.weaken hg.weaken h₀ h₁ h₂ θ.weaken (by simp [hθ])
        (DefEq.trans (by simpa using DefEq.lam_app_weaken hN (by simpa using hX)) (by simpa using hF))
    · simpa using ih₂ _ hf.weaken hg.weaken hh.weaken hc.weaken θ.weaken (by simp [hθ])
        (by simpa using hx.wf_right)
  | @prod _ _ q B₁ B₂ hB₁ hB₂ ih₁ ih₂ =>
    refine Positive.comp_or _ ρ (fun hocc => ?_) hu
    simp at hocc hu
    simp [hocc]
    have hx := Positive.act_inner hB₁ hf hg h₀ h₁ h₂ θ hθ (DefEq.fst hu)
    have hy : Δ ∣ Ψ ⊢ B₂.act (Fin.last _) θ (q.src f g) (pr₂ u) ∶ (⇡ (B₂.subst (ρ.inst F₁))) [/ B₁.act (Fin.last _) θ (q.src f g) (pr₁ u) ] := by
      simpa using Positive.act_inner hB₂ hf hg h₀ h₁ h₂ θ hθ (by simpa using DefEq.snd hu)
    refine DefEq.pair (hh.typed hB₁ h₀ h₂ q) (DefEq.weaken (hh.typed hB₂ h₀ h₂ q))
      ((Positive.act_outer hB₁ hf hg h₀ h₁ h₂ θ hθ (DefEq.fstβ hx hy)).trans
        (ih₁ _ hf hg hh hc θ hθ (DefEq.fst hu))) ?_
    simpa using (Positive.act_outer hB₂ hf hg h₀ h₁ h₂ θ hθ
      (by simpa using DefEq.sndβ hx hy)).trans
        (ih₂ _ hf hg hh hc θ hθ (by simpa using DefEq.snd hu))

theorem ActEnv.idMap (hf : ActEnv Δ I L₀ L₁ Γ ρ ρ F₀ F₁ Ψ f) :
    ActEnv Δ I L₀ L₀ Γ ρ ρ F₀ F₀ Ψ (# 0) where
  ctx := hf.ctx
  index := hf.index
  sub := hf.sub
  sub' := hf.sub'
  conv := hf.conv
  fam₀ := hf.fam₀
  fam₁ := hf.fam₀
  map _ _ hu := by simpa using hu

public theorem Positive.act_cancel (ρ : Subst n m s) (hB : Δ ∣ Γ ⊢[p, I, ℓ] B)
    (hf : ActEnv Δ I L₀ L₁ Γ ρ ρ F₀ F₁ Ψ f) (hg : ActEnv Δ I L₁ L₀ Γ ρ ρ F₁ F₀ Ψ g)
    (h₀ : ℓ ≤ L₀) (h₁ : ℓ ≤ L₁) (hr : Retract Δ I Ψ F₀ f g) (θ : Subst (n + 1) m s)
    (hθ : (Subst.ren Ren.castSucc).comp θ = ρ) (hu : Δ ∣ Ψ ⊢ u ∶ B.subst (ρ.inst F₀)) :
    Δ ∣ Ψ ⊢ B.act (Fin.last n) θ (p.src g f) (B.act (Fin.last n) θ (p.src f g) u) ≡ u ∶ B.subst (ρ.inst F₀) := by
  have hc : Composite Δ I Ψ F₀ F₀ f g (# 0) := fun hπ ha hu => by simpa using hr hπ ha hu
  exact DefEq.trans
    (by simpa using Positive.act_comp ρ hB hf hg hf.idMap h₀ h₁ h₀ hc θ hθ (by simpa using hu))
    (Positive.act_id ρ hB hf.idMap h₀ (fun _ _ hu => by simpa using hu) θ hθ hu)
