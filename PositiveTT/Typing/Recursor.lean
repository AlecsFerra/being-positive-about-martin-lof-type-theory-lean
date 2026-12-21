module

public import PositiveTT.Typing.Substitution
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties
import Mathlib.Tactic.Conv

public theorem DefEq.family_typed (Γ : Ctx s n) (c : Fin s) :
    Δ ∣ Γ ∷ Δ[c].indexTy ⊢ μ c # 0 ∶ 𝓤 Δ[c].level :=
  DefEq.mu (by simpa using DefEq.var (.here (τ := Δ[c].indexTy)))

public theorem DefEq.fst_pair (ha : Δ ∣ Γ ⊢ a ∶ A) (hb : Δ ∣ Γ ⊢ b ∶ B) :
    Δ ∣ Γ ⊢ pr₁ ⸨ a , b ⸩ ≡ a ∶ A := by
  simpa using DefEq.fstβ (υ := ⇡ B) ha (by simpa using hb)

public theorem DefEq.snd_pair (ha : Δ ∣ Γ ⊢ a ∶ A) (hb : Δ ∣ Γ ⊢ b ∶ B) :
    Δ ∣ Γ ⊢ pr₂ ⸨ a , b ⸩ ≡ b ∶ B := by
  simpa using DefEq.sndβ (υ := ⇡ B) ha (by simpa using hb)

public theorem Tm.weakenUnder2_vars (P : Tm s (n + 2)) : P.weakenUnder2 [/ # 1 , # 0 ] = P := by
  rw [Tm.subst2, Tm.weakenUnder2, Tm.rename_subst]
  conv_rhs => rw [← Tm.subst_id P]
  refine congrArg (fun σ => P.subst σ) (funext fun i => ?_)
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl

public theorem Ren.WellTyped.succ_succ (τ : Tm s n) (υ : Tm s (n + 1)) :
    Ren.WellTyped (Ren.succ.comp Ren.succ) Γ (Γ ∷ τ ∷ υ) := by
  intro x A hl
  simpa [Tm.weaken] using LookupCtx.there (LookupCtx.there hl)

public theorem DefEq.recursor_body_typed {Γ : Ctx s n} {e : Fin Δ[c].arity → Tm s (n + 2)}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ])
      ⊢ e k ∶ Δ[c].methodTy k P) :
    Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0
      ⊢ Tm.elim c Δ[c].arity (fun k => (e k).weakenUnder2) # 1 # 0 ∶ P := by
  have hr₁ : Ren.WellTyped (Ren.succ.comp Ren.succ).lift (Γ ∷ Δ[c].indexTy)
      (Γ ∷ Δ[c].indexTy ∷ μ c # 0 ∷ Δ[c].indexTy) :=
    Ren.WellTyped.lift_eq (Ren.WellTyped.succ_succ _ _) (by simp [Tm.rename_eq_subst])
  have hr₂ : Ren.WellTyped (Ren.succ.comp Ren.succ).lift.lift (Γ ∷ Δ[c].indexTy ∷ μ c # 0)
      (Γ ∷ Δ[c].indexTy ∷ μ c # 0 ∷ Δ[c].indexTy ∷ μ c # 0) :=
    Ren.WellTyped.lift_eq hr₁ rfl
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
      (he k).rename (Ren.WellTyped.lift_eq hr₁ (hA k))
  have hj : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ # 1 ∶ Δ[c].indexTy := by
    simpa using DefEq.var (.there (.here (τ := Δ[c].indexTy)))
  have h := DefEq.elim hP' he' hj (DefEq.var .here)
  rwa [Tm.weakenUnder2_vars] at h

public theorem DefEq.recursor_typed {Γ : Ctx s n} {e : Fin Δ[c].arity → Tm s (n + 2)}
    (hI : Δ ∣ Γ ⊢ Δ[c].indexTy ∶ 𝓤 ℓI)
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ])
      ⊢ e k ∶ Δ[c].methodTy k P) :
    Δ ∣ Γ ⊢ Δ[c].recursor e ∶ Π̶ Δ[c].indexTy (Π̶ (μ c # 0) P) := by
  have hμ := DefEq.family_typed (Δ := Δ) Γ c
  exact DefEq.lam (.pi hμ hP) hI (DefEq.lam hP hμ (DefEq.recursor_body_typed hP he))

public theorem DefEq.recursor_app {Γ : Ctx s n} {e : Fin Δ[c].arity → Tm s (n + 2)}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ])
      ⊢ e k ∶ Δ[c].methodTy k P)
    (hi : Δ ∣ Γ ⊢ i ∶ Δ[c].indexTy) (ht : Δ ∣ Γ ⊢ t ∶ μ c i) :
    Δ ∣ Γ ⊢ Δ[c].recursor e i t ≡ Tm.elim c Δ[c].arity e i t
      ∶ P [/ i , t ] := by
  have hbody := DefEq.recursor_body_typed hP he
  have hβi := DefEq.lamβ (DefEq.lam hP (DefEq.family_typed Γ c) hbody) hi
  have hθ : Subst.WellTyped Δ (Subst.single i).lift (Γ ∷ Δ[c].indexTy ∷ μ c # 0)
      (Γ ∷ μ c i) :=
    Subst.WellTyped.lift_eq (Subst.WellTyped.single hi) rfl
  have hβt := DefEq.lamβ (hbody.subst hθ) ht
  have happ := DefEq.app hβi ht
  rw [Tm.recursor_body, Tm.subst_lift_subst1] at hβt
  rw [Tm.subst_lift_subst1] at happ
  exact happ.trans hβt

public theorem DefEq.recursor_ctor {Γ : Ctx s n} {e : Fin Δ[c].arity → Tm s (n + 2)}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ])
      ⊢ e k ∶ Δ[c].methodTy k P)
    (hi : Δ ∣ Γ ⊢ i ∶ Δ[c].indexTy)
    (ha : Δ ∣ Γ ⊢ a ∶ Δ[c].body k [/ ƛ (μ c # 0) , i ]) :
    Δ ∣ Γ ⊢ Δ[c].recursor e i (Tm.ctor c k a)
      ≡ e k [/ i , Δ[c].map k e i a ] ∶ P [/ i , Tm.ctor c k a ] :=
  (DefEq.recursor_app hP he hi (DefEq.ctor hi ha)).trans (DefEq.ctorβ hP he hi ha)
