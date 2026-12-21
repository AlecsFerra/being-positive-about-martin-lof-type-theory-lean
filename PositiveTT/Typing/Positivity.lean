module

public import PositiveTT.Typing.Typing
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties
public import PositiveTT.Typing.Substitution
public import PositiveTT.Typing.Embed

public theorem Ren.eq_elim0 (r : Ren 0 m) : r = Ren.elim0 := funext fun i => i.elim0

theorem Tm.rename_closed (t : Tm s 0) (r : Ren 0 m) : t.rename r = t.ofClosed := by
  rw [Tm.ofClosed]
  congr
  funext i
  exact i.elim0

@[expose]
public def Subst.dropLast : Subst (n + 1) n s := Fin.lastCases ⊤̶ Tm.var

public theorem Positive.leaf_of (hA : Δ ∣ Γ ⊢ A' ∶ 𝓤 ℓ) (he : A'.rename Ren.castSucc = A) :
    Δ ∣ Γ ⊢[p, I, ℓ] A :=
  he ▸ Positive.leaf hA

public theorem Positive.family_of (ha : Δ ∣ Γ ⊢ a' ∶ I.ofClosed) (he : a'.rename Ren.castSucc = a) :
    Δ ∣ Γ ⊢⁺[I, ℓ] # (Fin.last _) a :=
  he ▸ Positive.family ha

public theorem Positive.pi_of (hA : Δ ∣ Γ ⊢ A' ∶ 𝓤 ℓ) (hB : Δ ∣ Γ ∷ A' ⊢[p, I, ℓ] B)
    (he : A'.rename Ren.castSucc = A) : Δ ∣ Γ ⊢[p, I, ℓ] Π̶ A B :=
  he ▸ Positive.pi hA hB

public theorem Positive.sigma_of (hA : Δ ∣ Γ ⊢ A' ∶ 𝓤 ℓ) (hB : Δ ∣ Γ ∷ A' ⊢[p, I, ℓ] B)
    (he : A'.rename Ren.castSucc = A) : Δ ∣ Γ ⊢[p, I, ℓ] Σ̶ A B :=
  he ▸ Positive.sigma hA hB

public theorem Positive.arr_of (h₁ : Δ ∣ Γ ⊢[p.flip, I, ℓ] B₁) (h₂ : Δ ∣ Γ ⊢[p, I, ℓ] B₂)
    (he : ⇡ B₂ = B) : Δ ∣ Γ ⊢[p, I, ℓ] Π̶ B₁ B :=
  he ▸ Positive.arr h₁ h₂

public theorem Positive.prod_of (h₁ : Δ ∣ Γ ⊢[p, I, ℓ] B₁) (h₂ : Δ ∣ Γ ⊢[p, I, ℓ] B₂)
    (he : ⇡ B₂ = B) : Δ ∣ Γ ⊢[p, I, ℓ] Σ̶ B₁ B :=
  he ▸ Positive.prod h₁ h₂

public theorem Tm.weaken_family (I : Tm s 0) (L : Nat) :
    (⇡ (Π̶ (Tm.ofClosed I) (𝓤 L)) : Tm s (n + 1)) = Π̶ (Tm.ofClosed I) (𝓤 L) := by
  simp [Tm.weaken, Tm.ofClosed, Tm.rename_rename, Ren.eq_elim0 (Ren.elim0.comp Ren.succ)]

@[simp]
public theorem Subst.single_comp (u : Tm s n) (θ : Subst n m s) :
    (Subst.single u).comp θ = θ.extend (u.subst θ) := by
  funext w
  induction w using Fin.cases <;> rfl

public structure Instantiation (Δ : Sig s) (I : Tm s 0) (L : Nat) (Γ : Ctx s n)
    (θ : Subst (n + 1) m s) (Ψ : Ctx s m) : Prop where
  family : Δ ∣ Ψ ⊢ θ (Fin.last n) ∶ Π̶ (Tm.ofClosed I) (𝓤 L)
  sub : Subst.WellTyped Δ ((Subst.ren Ren.castSucc).comp θ) Γ Ψ

public theorem Instantiation.lift (h : Instantiation Δ I L Γ θ Ψ) :
    Instantiation Δ I L (Γ ∷ A) θ.lift (Ψ ∷ A.subst ((Subst.ren Ren.castSucc).comp θ)) where
  family := by
    rw [← Fin.succ_last, Subst.lift_succ]
    have h' := DefEq.weaken (υ := A.subst ((Subst.ren Ren.castSucc).comp θ)) h.family
    rwa [Tm.weaken_family] at h'
  sub := by
    rw [← Ren.lift_castSucc, Subst.ren_comp_lift]
    exact h.sub.lift

public theorem Positive.typed (hL : ℓ ≤ L) (hθ : Instantiation Δ I L Γ θ Ψ) :
    Δ ∣ Γ ⊢[p, I, ℓ] B → Δ ∣ Ψ ⊢ B.subst θ ∶ 𝓤 L
  | .leaf hA => by simpa using (DefEq.subst hA hθ.sub).cumul hL
  | .family ha => by
    have ha := DefEq.subst ha hθ.sub
    rw [Tm.ofClosed_subst] at ha
    simpa [Tm.subst1] using DefEq.app hθ.family ha
  | .pi hA hB => by
    simpa using DefEq.pi ((DefEq.subst hA hθ.sub).cumul hL) (Positive.typed hL hθ.lift hB)
  | .sigma hA hB => by
    simpa using DefEq.sigma ((DefEq.subst hA hθ.sub).cumul hL) (Positive.typed hL hθ.lift hB)
  | .arr h₁ h₂ => by
    simpa using DefEq.pi (Positive.typed hL hθ h₁) (DefEq.weaken (Positive.typed hL hθ h₂))
  | .prod h₁ h₂ => by
    simpa using DefEq.sigma (Positive.typed hL hθ h₁) (DefEq.weaken (Positive.typed hL hθ h₂))

theorem Subst.WellTyped.castSucc_top (I X : Tm s 0) :
    Subst.WellTyped Δ ((Subst.ren Ren.castSucc).comp Subst.id) (∅ ∷ I) (∅ ∷ X ∷ ⇡ I) := by
  have e : (Subst.ren Ren.castSucc).comp Subst.id = (Subst.nil.extend (# 0) : Subst 1 2 s) := by
    funext w
    induction w using Fin.cases with
    | zero => rfl
    | succ w => exact w.elim0
  have hv := DefEq.var (Δ := Δ) (LookupCtx.here (Γ := ∅ ∷ X) (τ := ⇡ I))
  rw [e]
  exact Subst.WellTyped.nil.extend
    (by simpa [Tm.weaken, Tm.rename_rename, Ren.eq_elim0 (Ren.succ.comp Ren.succ : Ren 0 2),
      Tm.rename_eq_subst, Subst.eq_nil] using hv)

theorem Positive.wf_top (h : Δ ∣ ∅ ∷ I ⊢⁺[I, ℓ] B) : Δ ∣ ∅ ∷ Π̶ I (𝓤 ℓ) ∷ ⇡ I ⊢ B ∶ 𝓤 ℓ := by
  have e : (⇡ ⇡ (Π̶ I (𝓤 ℓ)) : Tm _ 2) = Π̶ (Tm.ofClosed I) (𝓤 ℓ) := by
    simp [Tm.weaken, Tm.ofClosed, Tm.rename_rename, Ren.eq_elim0 (Ren.succ.comp Ren.succ)]
  have hX : ∅ ∷ Π̶ I (𝓤 ℓ) ∷ ⇡ I ∋ Fin.last 1 ∶ Π̶ (Tm.ofClosed I) (𝓤 ℓ) :=
    e ▸ LookupCtx.there LookupCtx.here
  have hθ : Instantiation Δ I ℓ (∅ ∷ I) Subst.id (∅ ∷ Π̶ I (𝓤 ℓ) ∷ ⇡ I) := by
    exact ⟨DefEq.var hX, Subst.WellTyped.castSucc_top I _⟩
  simpa [Tm.subst_id] using Positive.typed le_rfl hθ h

theorem Tm.rename_castSucc_subst_inst (A : Tm s n) (σ : Subst n m s) :
    (A.rename Ren.castSucc).subst ((σ.comp (Subst.ren Ren.castSucc)).inst (# (Fin.last m)))
      = (A.subst σ).rename Ren.castSucc := by
  simp [Tm.rename_eq_subst]

@[simp]
theorem Subst.comp_castSucc_lift (σ : Subst n m s) :
    (σ.comp (Subst.ren Ren.castSucc)).lift = σ.lift.comp (Subst.ren Ren.castSucc) := by
  rw [← Subst.lift_comp_ren, Ren.lift_castSucc]

@[simp]
theorem Tm.weaken_subst_inst_last (B : Tm s (n + 1)) (σ : Subst n m s) :
    (⇡ B).subst ((σ.lift.comp (Subst.ren Ren.castSucc)).inst (# (Fin.last (m + 1))))
      = ⇡ (B.subst ((σ.comp (Subst.ren Ren.castSucc)).inst (# (Fin.last m)))) := by
  rw [← Subst.comp_castSucc_lift]
  exact Tm.weaken_subst_inst_lift B _ (# (Fin.last m))

public theorem Positive.subst (hσ : Subst.WellTyped Δ σ Γ Ψ) :
    Δ ∣ Γ ⊢[p, I, ℓ] B → Δ ∣ Ψ ⊢[p, I, ℓ] B.subst ((σ.comp (Subst.ren Ren.castSucc)).inst (# (Fin.last _)))
  | .leaf hA => by simpa [Tm.rename_castSucc_subst_inst] using Positive.leaf (DefEq.subst hA hσ)
  | .family ha => by
    simp
    exact Positive.family_of (by simpa [-Tm.ofClosed, Tm.ofClosed_subst] using DefEq.subst ha hσ)
      (by simp [Tm.rename_eq_subst])
  | .pi hA hB => by
    simpa [Tm.rename_castSucc_subst_inst] using
      Positive.pi (DefEq.subst hA hσ) (Positive.subst hσ.lift hB)
  | .sigma hA hB => by
    simpa [Tm.rename_castSucc_subst_inst] using
      Positive.sigma (DefEq.subst hA hσ) (Positive.subst hσ.lift hB)
  | .arr h₁ h₂ => by
    simpa using Positive.arr (Positive.subst hσ h₁) (Positive.subst hσ h₂)
  | .prod h₁ h₂ => by
    simpa using Positive.prod (Positive.subst hσ h₁) (Positive.subst hσ h₂)

public theorem Positive.embedSig (h : k ≤ s) :
    Δ.prefix h ∣ Γ ⊢[p, I, ℓ] B → Δ ∣ Ctx.embed h Γ ⊢[p, I.embed h, ℓ] B.embed h
  | .leaf hA => by simpa using Positive.leaf (DefEq.embed h hA)
  | .family ha => by simpa using Positive.family (by simpa using DefEq.embed h ha)
  | .pi hA hB => by
    simpa using Positive.pi (DefEq.embed h hA) (by simpa using Positive.embedSig h hB)
  | .sigma hA hB => by
    simpa using Positive.sigma (DefEq.embed h hA) (by simpa using Positive.embedSig h hB)
  | .arr h₁ h₂ => by simpa using Positive.arr (Positive.embedSig h h₁) (Positive.embedSig h h₂)
  | .prod h₁ h₂ => by simpa using Positive.prod (Positive.embedSig h h₁) (Positive.embedSig h h₂)

public structure Entry.Wf (Δ : Sig s) (E : Entry s) : Prop where
  index    : Δ ∣ ∅ ⊢ E.index ∶ 𝓤 E.level
  body     : ∀ k, Δ ∣ ∅ ∷ Π̶ E.index (𝓤 E.level) ∷ ⇡ E.index ⊢ E.body k ∶ 𝓤 E.level
  positive : ∀ k, Δ ∣ ∅ ∷ E.index ⊢⁺[E.index, E.level] E.body k

public theorem WfSig.entry_wf : ∀ {s : Nat} {Δ : Sig s}, ⊢ Δ → ∀ (c : Fin s),
    (Δ c).Wf (Δ.prefix (Nat.le_of_lt c.isLt))
  | _, _, .empty, c => c.elim0
  | _, _, .decl hΔ₀ hI hB, c => by
    induction c using Fin.lastCases with
    | last =>
      rw [Env.cons_last, Sig.prefix_cons_last]
      exact ⟨hI, fun k => Positive.wf_top (hB k), hB⟩
    | cast c' =>
      rw [Env.cons_castSucc, Sig.prefix_cons_castSucc]
      exact WfSig.entry_wf hΔ₀ c'

public theorem Sig.body_positive {Δ : Sig s} (hΔ : ⊢ Δ) (c : Fin s) (k : Fin (Δ c).arity) :
    Δ.prefix (Nat.le_of_lt c.isLt) ∣ ∅ ∷ (Δ c).index ⊢⁺[(Δ c).index, (Δ c).level] (Δ c).body k :=
  (WfSig.entry_wf hΔ c).positive k

public theorem Sig.body_typed {Δ : Sig s} (hΔ : ⊢ Δ) (c : Fin s) (k : Fin (Δ c).arity) :
    Δ.prefix (Nat.le_of_lt c.isLt) ∣ ∅ ∷ Π̶ (Δ c).index (𝓤 (Δ c).level) ∷
      ⇡ (Δ c).index ⊢ (Δ c).body k ∶ 𝓤 (Δ c).level :=
  (WfSig.entry_wf hΔ c).body k
