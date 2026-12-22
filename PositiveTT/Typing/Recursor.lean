module

public import PositiveTT.Typing.Substitution
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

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
  refine (Tm.rename_subst P _ _).trans
    ((congrArg (P.subst ·) (funext fun i => ?_)).trans P.subst_id)
  exact Fin.cases rfl (Fin.cases rfl fun _ => rfl) i

public theorem Ren.WellTyped.succ_succ (τ : Tm s n) (υ : Tm s (n + 1)) :
    Ren.WellTyped (Ren.succ.comp Ren.succ) Γ (Γ ∷ τ ∷ υ) := by
  intro x A hl
  simpa [Tm.weaken] using LookupCtx.there (LookupCtx.there hl)

public theorem DefEq.recursor_body_typed {Γ : Ctx s n} {e₁ e₂ : Fin Δ[c].arity → Tm s (n + 2)}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k,
      Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ e₁ k ≡ e₂ k ∶ Δ[c].methodTy k P) :
    Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ Tm.elim c Δ[c].arity (fun k => (e₁ k).weakenUnder2) # 1 # 0 ≡ Tm.elim c Δ[c].arity (fun k => (e₂ k).weakenUnder2) # 1 # 0 ∶ P := by
  have hr₁ : Ren.WellTyped (Ren.succ.comp Ren.succ).lift (Γ ∷ Δ[c].indexTy)
      (Γ ∷ Δ[c].indexTy ∷ μ c # 0 ∷ Δ[c].indexTy) :=
    Ren.WellTyped.lift_eq (Ren.WellTyped.succ_succ _ _) (by simp [Tm.rename_eq_subst])
  have hr₂ : Ren.WellTyped (Ren.succ.comp Ren.succ).lift.lift (Γ ∷ Δ[c].indexTy ∷ μ c # 0)
      (Γ ∷ Δ[c].indexTy ∷ μ c # 0 ∷ Δ[c].indexTy ∷ μ c # 0) :=
    Ren.WellTyped.lift_eq hr₁ rfl
  have hP' : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P.weakenUnder2 ∶ 𝓤 ℓ := by
    simpa [Tm.weakenUnder2] using hP.rename hr₂
  have hA : ∀ k, (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]).rename (Ren.succ.comp Ren.succ).lift
      = Δ[c].body k [/ ⇡ (Δ[c].total P.weakenUnder2) , # 0 ] := by
    intro k
    simp [Tm.rename_eq_subst, Subst.ren_lift, Tm.weakenUnder2]
  have he' : ∀ k,
      Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P.weakenUnder2) , # 0 ]) ⊢ (e₁ k).weakenUnder2 ≡ (e₂ k).weakenUnder2 ∶ Δ[c].methodTy k P.weakenUnder2 := by
    intro k
    simpa [Tm.weakenUnder2, Tm.rename_eq_subst, Subst.ren_lift] using
      (he k).rename (Ren.WellTyped.lift_eq hr₁ (hA k))
  simpa [Tm.weakenUnder2_vars] using
    DefEq.elim hP' he' (by simpa using DefEq.var (.there (.here (τ := Δ[c].indexTy)))) (.var .here)

public theorem DefEq.recursor_typed (hI : Δ ∣ Γ ⊢ Δ[c].indexTy ∶ 𝓤 ℓI)
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k,
      Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ e₁ k ≡ e₂ k ∶ Δ[c].methodTy k P) :
    Δ ∣ Γ ⊢ Δ[c].recursor e₁ ≡ Δ[c].recursor e₂ ∶ Π̶ Δ[c].indexTy (Π̶ (μ c # 0) P) := by
  have hμ := DefEq.family_typed (Δ := Δ) Γ c
  exact DefEq.lam (.pi hμ hP) hI (DefEq.lam hP hμ (DefEq.recursor_body_typed hP he))

public theorem DefEq.recursor_app (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k,
      Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ e k ∶ Δ[c].methodTy k P)
    (hi : Δ ∣ Γ ⊢ i ∶ Δ[c].indexTy) (ht : Δ ∣ Γ ⊢ t ∶ μ c i) :
    Δ ∣ Γ ⊢ Δ[c].recursor e i t ≡ Tm.elim c Δ[c].arity e i t ∶ P [/ i , t ] := by
  have hb := DefEq.recursor_body_typed hP he
  have hθ : Subst.WellTyped Δ (Subst.single i).lift (Γ ∷ Δ[c].indexTy ∷ μ c # 0) (Γ ∷ μ c i) :=
    Subst.WellTyped.lift_eq (Subst.WellTyped.single hi) rfl
  have hβ := DefEq.lamβ (hb.subst hθ) ht
  have happ := DefEq.app (DefEq.lamβ (DefEq.lam hP (DefEq.family_typed Γ c) hb) hi) ht
  rw [Tm.recursor_body, Tm.subst_lift_subst1] at hβ
  rw [Tm.subst_lift_subst1] at happ
  exact happ.trans hβ

public theorem DefEq.recursor_ctor (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k,
      Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ e k ∶ Δ[c].methodTy k P)
    (hi : Δ ∣ Γ ⊢ i ∶ Δ[c].indexTy)
    (ha : Δ ∣ Γ ⊢ a ∶ Δ[c].body k [/ ƛ (μ c # 0) , i ]) :
    Δ ∣ Γ ⊢ Δ[c].recursor e i (Tm.ctor c k a) ≡ e k [/ i , Δ[c].map k e i a ] ∶ P [/ i , Tm.ctor c k a ] :=
  (DefEq.recursor_app hP he hi (DefEq.ctor hi ha)).trans (DefEq.ctorβ hP he hi ha)
