module

public import PositiveTT.Typing.Substitution
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties

public structure Entry.Wf (Δ : Sig s) (E : Entry s) : Prop where
  index : Δ ∣ ∅ ⊢ E.index ∶ 𝓤 E.level
  body  : ∀ k, WfBody Δ E.index E.level ⁺ (∅ ∷ E.index) (E.body k)

public theorem WfSig.entry_wf : ∀ {s : Nat} {Δ : Sig s}, ⊢ Δ → ∀ (c : Fin s),
    (Δ c).Wf (Δ.prefix (Nat.le_of_lt c.isLt))
  | _, _, .empty, c => c.elim0
  | _, _, .decl hΔ₀ hI hB, c => by
    induction c using Fin.lastCases with
    | last =>
      rw [Env.cons_last, Sig.prefix_cons_last]
      exact ⟨hI, hB⟩
    | cast c' =>
      rw [Env.cons_castSucc, Sig.prefix_cons_castSucc]
      exact WfSig.entry_wf hΔ₀ c'

public theorem Sig.body_wf {Δ : Sig s} (hΔ : ⊢ Δ) (c : Fin s) (k : Fin (Δ c).arity) :
    WfBody (Δ.prefix (Nat.le_of_lt c.isLt)) (Δ c).index (Δ c).level ⁺
      (∅ ∷ (Δ c).index) ((Δ c).body k) :=
  (WfSig.entry_wf hΔ c).body k

@[expose]
public def Ctx.embed (h : s ≤ s') (Γ : Ctx s n) : Ctx s' n :=
  fun i => (Γ i).embed h

@[simp]
public theorem Ctx.embed_nil (h : s ≤ s') : Ctx.embed h (∅ : Ctx s 0) = (∅ : Ctx s' 0) :=
  funext fun i => i.elim0

@[simp]
public theorem Ctx.embed_cons (h : s ≤ s') (Γ : Ctx s n) (τ : Tm s n) :
    Ctx.embed h (Γ ∷ τ) = Ctx.embed h Γ ∷ τ.embed h := by
  unfold Ctx.embed
  funext i
  induction i using Fin.lastCases <;> simp

public theorem LookupCtx.embed (h : s ≤ s') (hlook : Γ ∋ x ∶ τ) :
    Ctx.embed h Γ ∋ x ∶ τ.embed h := by
  induction hlook with
  | here =>
    rw [Ctx.embed_cons, Tm.embed_weaken]
    exact LookupCtx.here
  | there _ ih =>
    rw [Ctx.embed_cons, Tm.embed_weaken]
    exact LookupCtx.there ih

public theorem DefEq.embed {Δ : Sig s'} (h : s ≤ s')
    (heq : Δ.prefix h ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ) :
    Δ ∣ Ctx.embed h Γ ⊢ t₁.embed h ≡ t₂.embed h ∶ τ.embed h := by
  generalize hΔ₀ : Δ.prefix h = Δ₀ at heq
  induction heq with
  | symm _ ih => exact DefEq.symm (ih hΔ₀)
  | trans _ _ ih₁ ih₂ => exact DefEq.trans (ih₁ hΔ₀) (ih₂ hΔ₀)
  | conv _ _ ih₁ ih₂ => exact DefEq.conv (ih₁ hΔ₀) (ih₂ hΔ₀)
  | cumul _ hle ih => exact DefEq.cumul (ih hΔ₀) hle
  | var hlook => exact DefEq.var (hlook.embed h)
  | u => exact DefEq.u
  | top => exact DefEq.top
  | star => exact DefEq.star
  | topElim _ _ _ ihC ihd iht =>
    have ihC := ihC hΔ₀; have ihd := ihd hΔ₀; have iht := iht hΔ₀
    simp only [Ctx.embed_cons, Tm.embed, Tm.embed_subst1] at ihC ihd iht ⊢
    exact DefEq.topElim ihC ihd iht
  | topβ _ _ ihC ihd =>
    have ihC := ihC hΔ₀; have ihd := ihd hΔ₀
    simp only [Ctx.embed_cons, Tm.embed, Tm.embed_subst1] at ihC ihd ⊢
    exact DefEq.topβ ihC ihd
  | topη _ iht => exact DefEq.topη (iht hΔ₀)
  | pi _ _ ihτ ihυ =>
    have ihυ := ihυ hΔ₀
    rw [Ctx.embed_cons] at ihυ
    exact DefEq.pi (ihτ hΔ₀) ihυ
  | lam _ _ _ ihυ ihτ iht =>
    have ihυ := ihυ hΔ₀; have iht := iht hΔ₀
    rw [Ctx.embed_cons] at ihυ iht
    exact DefEq.lam ihυ (ihτ hΔ₀) iht
  | app _ _ iht ihm =>
    simpa [Tm.embed_subst1] using DefEq.app (iht hΔ₀) (ihm hΔ₀)
  | lamβ _ _ iht ihm =>
    have iht := iht hΔ₀
    rw [Ctx.embed_cons] at iht
    simpa [Tm.embed_subst1] using DefEq.lamβ iht (ihm hΔ₀)
  | lamη _ iht =>
    simpa [Tm.embed_weaken] using DefEq.lamη (iht hΔ₀)
  | sigma _ _ ihτ ihυ =>
    have ihυ := ihυ hΔ₀
    rw [Ctx.embed_cons] at ihυ
    exact DefEq.sigma (ihτ hΔ₀) ihυ
  | pair _ _ _ _ ihτ ihυ iha ihb =>
    have ihυ := ihυ hΔ₀; have ihb := ihb hΔ₀
    rw [Ctx.embed_cons] at ihυ
    rw [Tm.embed_subst1] at ihb
    exact DefEq.pair (ihτ hΔ₀) ihυ (iha hΔ₀) ihb
  | fst _ ihp => exact DefEq.fst (ihp hΔ₀)
  | snd _ ihp =>
    simpa [Tm.embed_subst1] using DefEq.snd (ihp hΔ₀)
  | fstβ _ _ iha ihb =>
    have ihb := ihb hΔ₀
    rw [Tm.embed_subst1] at ihb
    exact DefEq.fstβ (iha hΔ₀) ihb
  | sndβ _ _ iha ihb =>
    have ihb := ihb hΔ₀
    rw [Tm.embed_subst1] at ihb ⊢
    exact DefEq.sndβ (iha hΔ₀) ihb
  | pairη _ ihp => exact DefEq.pairη (ihp hΔ₀)
  | id _ _ _ ihτ iha ihb => exact DefEq.id (ihτ hΔ₀) (iha hΔ₀) (ihb hΔ₀)
  | «refl» _ _ ihτ iha => exact DefEq.refl (ihτ hΔ₀) (iha hΔ₀)
  | j _ _ _ ihC ihd ihp =>
    have ihC := ihC hΔ₀; have ihd := ihd hΔ₀; have ihp := ihp hΔ₀
    simp only [Ctx.embed_cons, Tm.embed, Tm.embed_weaken, Tm.embed_subst2] at ihC ihd ihp ⊢
    exact DefEq.j ihC ihd ihp
  | jβ _ _ _ _ ihτ iha ihC ihd =>
    have ihC := ihC hΔ₀; have ihd := ihd hΔ₀
    simp only [Ctx.embed_cons, Tm.embed, Tm.embed_weaken, Tm.embed_subst2] at ihC ihd ⊢
    exact DefEq.jβ (ihτ hΔ₀) (iha hΔ₀) ihC ihd
  | mu _ iha =>
    subst hΔ₀
    have iha := iha rfl
    rw [Sig.prefix_decl_indexTy] at iha
    exact DefEq.mu iha
  | ctor _ _ ihj iht =>
    subst hΔ₀
    have ihj := ihj rfl; have iht := iht rfl
    rw [Sig.prefix_decl_indexTy] at ihj
    rw [Tm.embed_subst2, Sig.prefix_decl_body] at iht
    exact DefEq.ctor ihj iht
  | elim _ _ _ _ ihP ihe ihj iht =>
    subst hΔ₀
    have ihP := ihP rfl; have ihe := fun k => ihe k rfl; have ihj := ihj rfl; have iht := iht rfl
    simp only [Ctx.embed_cons, Tm.embed, Sig.prefix_decl_indexTy, Tm.embed_subst2,
      Sig.prefix_decl_body, Tm.embed_weaken, Sig.prefix_decl_total,
      Sig.prefix_decl_methodTy] at ihP ihe ihj iht ⊢
    exact DefEq.elim ihP ihe ihj iht
  | ctorβ _ _ _ _ ihP ihe ihj ihu =>
    subst hΔ₀
    have ihP := ihP rfl; have ihe := fun k => ihe k rfl; have ihj := ihj rfl; have ihu := ihu rfl
    simp only [Ctx.embed_cons, Tm.embed, Sig.prefix_decl_indexTy, Tm.embed_subst2,
      Sig.prefix_decl_body, Tm.embed_weaken, Sig.prefix_decl_total, Sig.prefix_decl_methodTy,
      Sig.prefix_decl_up] at ihP ihe ihj ihu ⊢
    exact DefEq.ctorβ ihP ihe ihj ihu
  | elimη _ iht =>
    subst hΔ₀
    have iht := iht rfl
    have hη := DefEq.elimη iht
    simp only [Tm.embed, Sig.prefix_decl_down] at hη ⊢
    exact hη

public theorem WfBody.embed {Δ : Sig s'} (h : s ≤ s')
    (hB : WfBody (Δ.prefix h) I ℓ p Γ B) :
    WfBody Δ (I.embed h) ℓ p (Ctx.embed h Γ) (B.embed h) := by
  induction hB with
  | const hA =>
    rw [Tm.embed_rename]
    exact WfBody.const (hA.embed h)
  | recur ha =>
    simp only [Tm.embed, Tm.embed_rename]
    have ha' := ha.embed h
    rw [Tm.embed_ofClosed] at ha'
    exact WfBody.recur ha'
  | piDep hA _ ih =>
    simp only [Tm.embed, Tm.embed_rename]
    rw [Ctx.embed_cons] at ih
    exact WfBody.piDep (hA.embed h) ih
  | sigmaDep hA _ ih =>
    simp only [Tm.embed, Tm.embed_rename]
    rw [Ctx.embed_cons] at ih
    exact WfBody.sigmaDep (hA.embed h) ih
  | piArr _ _ ih₁ ih₂ =>
    simp only [Tm.embed, Tm.embed_weaken]
    exact WfBody.piArr ih₁ ih₂
  | sigmaProd _ _ ih₁ ih₂ =>
    simp only [Tm.embed, Tm.embed_weaken]
    exact WfBody.sigmaProd ih₁ ih₂

public theorem Sig.index_typed {Δ : Sig s} (hΔ : ⊢ Δ) (c : Fin s) :
    Δ ∣ ∅ ⊢ Δ[c].index ∶ 𝓤 Δ[c].level := by
  have h := (WfSig.entry_wf hΔ c).index.embed (Nat.le_of_lt c.isLt)
  rw [Ctx.embed_nil] at h
  exact h

public theorem Sig.indexTy_typed {Δ : Sig s} (hΔ : ⊢ Δ) (c : Fin s) {Γ : Ctx s n} :
    Δ ∣ Γ ⊢ Δ[c].indexTy ∶ 𝓤 Δ[c].level := by
  simpa [Decl.indexTy, Tm.ofClosed] using
    (Sig.index_typed hΔ c).rename (Ren.WellTyped.elim0 (Γ := Γ))

public theorem Sig.decl_body_wf {Δ : Sig s} (hΔ : ⊢ Δ) (c : Fin s) (k : Fin Δ[c].arity) :
    WfBody Δ Δ[c].index Δ[c].level ⁺ (∅ ∷ Δ[c].index) (Δ[c].body k) := by
  have h := ((WfSig.entry_wf hΔ c).body k).embed (Nat.le_of_lt c.isLt)
  rw [Ctx.embed_cons, Ctx.embed_nil, ← Sig.decl_body_zero] at h
  exact h

public theorem Sig.mu_var_typed (Δ : Sig s) (Γ : Ctx s n) (c : Fin s) :
    Δ ∣ Γ ∷ Δ[c].indexTy ⊢ μ c # 0 ∶ 𝓤 Δ[c].level :=
  DefEq.mu (by simpa using DefEq.var (LookupCtx.here (Γ := Γ) (τ := Δ[c].indexTy)))

public theorem DefEq.recursor_body_typed {Δ : Sig s} {Γ : Ctx s n} {c : Fin s}
    {P : Tm s (n + 2)} {e : Fin Δ[c].arity → Tm s (n + 2)} {ℓ : Nat}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ])
      ⊢ e k ∶ Δ[c].methodTy k P) :
    Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0
      ⊢ Tm.elim c Δ[c].arity (fun k => (e k).weakenUnder2) # 1 # 0 ∶ P := by
  have hr₁ : Ren.WellTyped (Ren.succ.comp Ren.succ).lift (Γ ∷ Δ[c].indexTy)
      (Γ ∷ Δ[c].indexTy ∷ μ c # 0 ∷ Δ[c].indexTy) :=
    Ren.WellTyped.lift_eq (Ren.WellTyped.succ_succ _ _) (Decl.indexTy_rename _ _)
  have hr₂ : Ren.WellTyped (Ren.succ.comp Ren.succ).lift.lift (Γ ∷ Δ[c].indexTy ∷ μ c # 0)
      (Γ ∷ Δ[c].indexTy ∷ μ c # 0 ∷ Δ[c].indexTy ∷ μ c # 0) :=
    hr₁.lift_eq rfl
  have hP' : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ∷ Δ[c].indexTy ∷ μ c # 0
      ⊢ P.weakenUnder2 ∶ 𝓤 ℓ := by
    simpa [Tm.weakenUnder2] using hP.rename hr₂
  have hA : ∀ k, (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]).rename (Ren.succ.comp Ren.succ).lift
      = Δ[c].body k [/ ⇡ (Δ[c].total P.weakenUnder2) , # 0 ] := by
    intro k
    simp [Tm.rename_eq_subst, Subst.ren_lift, Tm.weakenUnder2]
  have he' : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ∷ Δ[c].indexTy
      ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P.weakenUnder2) , # 0 ])
      ⊢ (e k).weakenUnder2 ∶ Δ[c].methodTy k P.weakenUnder2 := by
    intro k
    simpa [Tm.weakenUnder2, Tm.rename_eq_subst, Subst.ren_lift] using
      (he k).rename (hr₁.lift_eq (hA k))
  have hj : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ # 1 ∶ Δ[c].indexTy := by
    simpa using DefEq.var (.there (.here (Γ := Γ) (τ := Δ[c].indexTy)))
  have h := DefEq.elim hP' he' hj (DefEq.var .here)
  rwa [Tm.weakenUnder2_vars] at h

public theorem DefEq.recursor_typed {Δ : Sig s} {Γ : Ctx s n} {c : Fin s}
    {P : Tm s (n + 2)} {e : Fin Δ[c].arity → Tm s (n + 2)} {ℓI ℓ : Nat}
    (hI : Δ ∣ Γ ⊢ Δ[c].indexTy ∶ 𝓤 ℓI)
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ])
      ⊢ e k ∶ Δ[c].methodTy k P) :
    Δ ∣ Γ ⊢ Δ[c].recursor e ∶ Π̶ Δ[c].indexTy (Π̶ (μ c # 0) P) := by
  have hμ := Sig.mu_var_typed Δ Γ c
  exact DefEq.lam (.pi hμ hP) hI (DefEq.lam hP hμ (DefEq.recursor_body_typed hP he))

public theorem DefEq.recursor_app {Δ : Sig s} {Γ : Ctx s n} {c : Fin s}
    {P : Tm s (n + 2)} {e : Fin Δ[c].arity → Tm s (n + 2)} {i t : Tm s n} {ℓ : Nat}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ])
      ⊢ e k ∶ Δ[c].methodTy k P)
    (hi : Δ ∣ Γ ⊢ i ∶ Δ[c].indexTy) (ht : Δ ∣ Γ ⊢ t ∶ μ c i) :
    Δ ∣ Γ ⊢ Δ[c].recursor e i t ≡ Tm.elim c Δ[c].arity e i t ∶ P [/ i , t ] := by
  have hbody := DefEq.recursor_body_typed hP he
  have hβi := DefEq.lamβ (DefEq.lam hP (Sig.mu_var_typed Δ Γ c) hbody) hi
  have hθ : Subst.WellTyped Δ (Subst.single i).lift (Γ ∷ Δ[c].indexTy ∷ μ c # 0)
      (Γ ∷ μ c i) :=
    Subst.WellTyped.lift_eq (Subst.WellTyped.single hi) rfl
  have hβt := DefEq.lamβ (hbody.subst hθ) ht
  have happ := DefEq.app hβi ht
  rw [Tm.recursor_body, Tm.subst_lift_subst1] at hβt
  rw [Tm.subst_lift_subst1] at happ
  exact happ.trans hβt

public theorem DefEq.recursor_ctor {Δ : Sig s} {Γ : Ctx s n} {c : Fin s} {k : Fin Δ[c].arity}
    {P : Tm s (n + 2)} {e : Fin Δ[c].arity → Tm s (n + 2)} {i a : Tm s n} {ℓ : Nat}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ])
      ⊢ e k ∶ Δ[c].methodTy k P)
    (hi : Δ ∣ Γ ⊢ i ∶ Δ[c].indexTy)
    (ha : Δ ∣ Γ ⊢ a ∶ Δ[c].body k [/ ƛ (μ c # 0) , i ]) :
    Δ ∣ Γ ⊢ Δ[c].recursor e i (Tm.ctor c k a)
      ≡ e k [/ i , Δ[c].up k e i a ] ∶ P [/ i , Tm.ctor c k a ] :=
  (DefEq.recursor_app hP he hi (DefEq.ctor hi ha)).trans (DefEq.ctorβ hP he hi ha)

public theorem WfBody.strengthenLast_typed {Δ : Sig s} {I : Tm s 0} {ℓ : Nat} {p : Polarity}
    {Γ : Ctx s m} {B : Tm s (m + 1)} {A : Tm s m}
    (hB : WfBody Δ I ℓ p Γ B) (h : B.strengthenLast? = some A) :
    Δ ∣ Γ ⊢ A ∶ 𝓤 ℓ := by
  induction hB with
  | const hA =>
    rw [Tm.strengthenLast?_rename_castSucc, Option.some.injEq] at h
    exact h ▸ hA
  | recur _ =>
    simp [Tm.strengthenLast?] at h
  | piDep hA _ ih =>
    simp only [Tm.strengthenLast?_pi, Tm.strengthenLast?_rename_castSucc, Option.bind_some,
      Option.map_eq_some_iff] at h
    obtain ⟨B₀, hB₀, rfl⟩ := h
    simpa [Nat.max_self] using DefEq.pi hA (ih hB₀)
  | sigmaDep hA _ ih =>
    simp only [Tm.strengthenLast?_sigma, Tm.strengthenLast?_rename_castSucc, Option.bind_some,
      Option.map_eq_some_iff] at h
    obtain ⟨B₀, hB₀, rfl⟩ := h
    simpa [Nat.max_self] using DefEq.sigma hA (ih hB₀)
  | piArr _ _ ih₁ ih₂ =>
    simp only [Tm.strengthenLast?_pi, Tm.strengthenLast?_weaken, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at h
    obtain ⟨A₁, h₁, _, ⟨A₂, h₂, rfl⟩, rfl⟩ := h
    simpa [Nat.max_self] using DefEq.pi (ih₁ h₁) ((ih₂ h₂).weaken (υ := A₁))
  | sigmaProd _ _ ih₁ ih₂ =>
    simp only [Tm.strengthenLast?_sigma, Tm.strengthenLast?_weaken, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at h
    obtain ⟨A₁, h₁, _, ⟨A₂, h₂, rfl⟩, rfl⟩ := h
    simpa [Nat.max_self] using DefEq.sigma (ih₁ h₁) ((ih₂ h₂).weaken (υ := A₁))
