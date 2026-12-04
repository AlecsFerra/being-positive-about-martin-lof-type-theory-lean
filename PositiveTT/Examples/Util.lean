module

public import PositiveTT.Typing.Substitution
public import Mathlib.Tactic.FinCases
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

public theorem WfSig.decl_top {Δ : Sig s} (hΔ : ⊢ Δ) (ℓ : Nat)
    (ℓ₀ : Fin a → Nat) (hle : ∀ k, ℓ₀ k ≤ ℓ)
    (hB : ∀ k, Δ ∣ (∅ ∷ Π̶ ⊤̶ (𝓤 ℓ) ∷ ⊤̶ : Ctx s 2) ⊢ B k ∶ 𝓤 (ℓ₀ k))
    (hpos : ∀ k, (B k).VarPositive 1) :
    ⊢ (Δ ∷ ⟨ℓ, ⊤̶, a, B⟩) :=
  WfSig.decl hΔ (Nat.zero_le _) DefEq.top hB hle hpos

public theorem DefEq.family_app_var (hX : Γ ∋ x ∶ Π̶ I (𝓤 ℓ)) (ha : Δ ∣ Γ ⊢ a ∶ I) :
    Δ ∣ Γ ⊢ # x a ∶ 𝓤 ℓ := by
  simpa [Tm.subst1] using DefEq.app (DefEq.var hX) ha

@[simp]
public theorem Decl.indexTy_rename (D : Decl s) (r : Ren n m) :
    (D.indexTy : Tm s n).rename r = D.indexTy := by
  rw [Tm.rename_eq_subst, Decl.indexTy_subst]

@[simp]
public theorem Decl.total_rename (D : Decl s) (P : Tm s (n + 2)) (r : Ren n m) :
    (D.total P).rename r = D.total (P.rename r.lift.lift) := by
  rw [Tm.rename_eq_subst, Decl.total_subst, Tm.rename_eq_subst, Subst.ren_lift, Subst.ren_lift]

public theorem DefEq.family_typed (Γ : Ctx s n) (c : Fin s) :
    Δ ∣ Γ ∷ Δ[c].indexTy ⊢ μ c # 0 ∶ 𝓤 Δ[c].level :=
  DefEq.mu (by simpa using DefEq.var (.here (τ := Δ[c].indexTy)))

public theorem DefEq.family_app (ha : Δ ∣ Γ ⊢ a ∶ Δ[c].indexTy) :
    Δ ∣ Γ ⊢ (ƛ (μ c # 0)) a ≡ μ c a ∶ 𝓤 Δ[c].level := by
  simpa [Tm.subst1] using DefEq.lamβ (DefEq.family_typed Γ c) ha

public theorem DefEq.total_app (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (ha : Δ ∣ Γ ⊢ a ∶ Δ[c].indexTy) :
    Δ ∣ Γ ⊢ Δ[c].total P a ≡ Σ̶ (μ c a) (P.subst (Subst.single a).lift)
      ∶ 𝓤 (max Δ[c].level ℓ) := by
  simpa [Tm.subst1, Decl.total] using DefEq.lamβ (DefEq.sigma (DefEq.family_typed Γ c) hP) ha

public theorem DefEq.fst_pair (ha : Δ ∣ Γ ⊢ a ∶ A) (hb : Δ ∣ Γ ⊢ b ∶ B) :
    Δ ∣ Γ ⊢ pr₁ ⸨ a , b ⸩ ≡ a ∶ A := by
  simpa using DefEq.fstβ (υ := ⇡ B) ha (by simpa using hb)

public theorem DefEq.snd_pair (ha : Δ ∣ Γ ⊢ a ∶ A) (hb : Δ ∣ Γ ⊢ b ∶ B) :
    Δ ∣ Γ ⊢ pr₂ ⸨ a , b ⸩ ≡ b ∶ B := by
  simpa using DefEq.sndβ (υ := ⇡ B) ha (by simpa using hb)

public theorem Tm.rename_of_subst {t : Tm s n} {t' : Tm s m}
  (h : ∀ σ : Subst n m s, t.subst σ = t') (r : Ren n m) : t.rename r = t' := by
  rw [Tm.rename_eq_subst, h]

@[simp]
public theorem Tm.subst_ren_succ_succ_single (t : Tm s n) (u : Tm s (n + 1)) :
    t.subst ((Subst.ren (Ren.succ.comp Ren.succ)).comp (Subst.single u)) = t.rename Ren.succ := by
  rw [Tm.rename_eq_subst]
  exact congrArg (fun σ => t.subst σ) (funext fun i => rfl)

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
      ≡ e k [/ i , Δ[c].up k e i a ] ∶ P [/ i , Tm.ctor c k a ] :=
  (DefEq.recursor_app hP he hi (DefEq.ctor hi ha)).trans (DefEq.ctorβ hP he hi ha)

namespace TC

public theorem refl_any : Δ ∣ Γ ⊢ refl ∶ Id ⊤̶ ⋆ ⋆ := DefEq.refl DefEq.top DefEq.star

public theorem elim {Γ : Ctx s n} {e₁ e₂ : Fin Δ[c].arity → Tm s (n + 2)}
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ])
      ⊢ e₁ k ≡ e₂ k ∶ Δ[c].methodTy k P)
    (hj : Δ ∣ Γ ⊢ j₁ ≡ j₂ ∶ Δ[c].indexTy) (ht : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ μ c j₁)
    (hT : Δ ∣ Γ ⊢ P [/ j₁ , t₁ ] ≡ T ∶ 𝓤 ℓ') :
    Δ ∣ Γ ⊢ Tm.elim c Δ[c].arity e₁ j₁ t₁ ≡ Tm.elim c Δ[c].arity e₂ j₂ t₂ ∶ T :=
  (DefEq.elim hP he hj ht).conv hT

public theorem elimβ {Γ : Ctx s n} {e : Fin Δ[c].arity → Tm s (n + 2)} (hk : k < Δ[c].arity)
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ e k ∶ Δ[c].methodTy k P)
    (hj : Δ ∣ Γ ⊢ j ∶ Δ[c].indexTy) (hu : Δ ∣ Γ ⊢ u ∶ Δ[c].body ⟨k, hk⟩ [/ ƛ (μ c # 0) , j ])
    (hT : Δ ∣ Γ ⊢ P [/ j , Tm.ctor c k u ] ≡ T ∶ 𝓤 ℓ')
    (h : Δ ∣ Γ ⊢ e ⟨k, hk⟩ [/ j , Δ[c].up ⟨k, hk⟩ e j u ] ≡ t ∶ T) :
    Δ ∣ Γ ⊢ Tm.elim c Δ[c].arity e j (Tm.ctor c k u) ≡ t ∶ T :=
  ((DefEq.ctorβ (k := ⟨k, hk⟩) hP he hj hu).conv hT).trans h

public theorem recursor_fn {Γ : Ctx s n} {e : Fin Δ[c].arity → Tm s (n + 2)}
    (hI : Δ ∣ Γ ⊢ Δ[c].indexTy ∶ 𝓤 ℓI) (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ e k ∶ Δ[c].methodTy k P)
    (hT : Δ ∣ Γ ⊢ Π̶ Δ[c].indexTy (Π̶ (μ c # 0) P) ≡ T ∶ 𝓤 ℓ') :
    Δ ∣ Γ ⊢ Δ[c].recursor e ∶ T :=
  (DefEq.recursor_typed hI hP he).conv hT

public theorem recursor {Γ : Ctx s n} {e : Fin Δ[c].arity → Tm s (n + 2)}
    (hI : Δ ∣ Γ ⊢ Δ[c].indexTy ∶ 𝓤 ℓI) (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ e k ∶ Δ[c].methodTy k P)
    (hi : Δ ∣ Γ ⊢ i ∶ Δ[c].indexTy) (hT : Δ ∣ Γ ⊢ Π̶ (μ c # 0) P [/ i ] ≡ T ∶ 𝓤 ℓ') :
    Δ ∣ Γ ⊢ Δ[c].recursor e i ∶ T :=
  (DefEq.app (DefEq.recursor_typed hI hP he) hi).conv hT

public theorem iota {Γ : Ctx s n} {e : Fin Δ[c].arity → Tm s (n + 2)} (hk : k < Δ[c].arity)
    (hP : Δ ∣ Γ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Γ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ])
      ⊢ e k ∶ Δ[c].methodTy k P)
    (hi : Δ ∣ Γ ⊢ i ∶ Δ[c].indexTy) (ha : Δ ∣ Γ ⊢ a ∶ Δ[c].body ⟨k, hk⟩ [/ ƛ (μ c # 0) , i ])
    (hT : Δ ∣ Γ ⊢ P [/ i , Tm.ctor c k a ] ≡ T ∶ 𝓤 ℓ)
    (h : Δ ∣ Γ ⊢ e ⟨k, hk⟩ [/ i , Δ[c].up ⟨k, hk⟩ e i a ] ≡ t ∶ T) :
    Δ ∣ Γ ⊢ Δ[c].recursor e i (Tm.ctor c k a) ≡ t ∶ T :=
  ((DefEq.recursor_ctor (k := ⟨k, hk⟩) hP he hi ha).conv hT).trans h

end TC

@[expose]
public def Tm.transport (p : Tm s n) : Tm s n := J (ƛ # 0) p

@[simp]
public theorem Tm.transport_subst (σ : Subst n m s) (p : Tm s n) :
    (Tm.transport p).subst σ = Tm.transport (p.subst σ) := by
  simp [Tm.transport]

public theorem DefEq.transport_parts (hf : Δ ∣ Γ ⊢ f ∶ Π̶ τ (𝓤 ℓ)) (ha : Δ ∣ Γ ⊢ a ∶ τ) :
    (Δ ∣ Γ ∷ τ ∷ Id ⇡ τ ⇡ a # 0
      ⊢ Π̶ (⇡ ⇡ f # 1) (⇡ ⇡ ⇡ f ⇡ ⇡ ⇡ a) ∶ 𝓤 (max ℓ ℓ)) ∧
    (Δ ∣ Γ ⊢ ƛ # 0
      ∶ (Π̶ (⇡ ⇡ f # 1) (⇡ ⇡ ⇡ f ⇡ ⇡ ⇡ a)) [/ a , refl ]) := by
  have hf2 := (hf.weaken (υ := τ)).weaken (υ := Id ⇡ τ ⇡ a # 0)
  have hy : Δ ∣ Γ ∷ τ ∷ Id ⇡ τ ⇡ a # 0 ⊢ # 1 ∶ ⇡ ⇡ τ := DefEq.var (.there .here)
  have hdom := DefEq.app hf2 hy
  simp [Tm.subst1] at hdom
  have ha3 := ((ha.weaken (υ := τ)).weaken (υ := Id ⇡ τ ⇡ a # 0)).weaken
    (υ := ⇡ ⇡ f # 1)
  have hcod := DefEq.app hf2.weaken ha3
  simp [Tm.subst1] at hcod
  refine ⟨DefEq.pi hdom hcod, ?_⟩
  have hfa := DefEq.app hf ha
  simp [Tm.subst1] at hfa
  have hv := DefEq.var (Δ := Δ) (LookupCtx.here (Γ := Γ) (τ := f a))
  have hcod' := DefEq.app (hf.weaken (υ := f a)) (ha.weaken)
  simp [Tm.subst1] at hcod'
  simpa [Tm.subst2, Tm.weaken_subst] using DefEq.lam hcod' hfa hv

public theorem DefEq.transport_congr (hf : Δ ∣ Γ ⊢ f ∶ Π̶ τ (𝓤 ℓ)) (ha : Δ ∣ Γ ⊢ a ∶ τ)
    (hp : Δ ∣ Γ ⊢ p ≡ p' ∶ Id τ a b) :
    Δ ∣ Γ ⊢ Tm.transport p ≡ Tm.transport p' ∶ Π̶ (f b) (⇡ f ⇡ a) := by
  obtain ⟨hC, hd⟩ := DefEq.transport_parts hf ha
  simpa [Tm.transport, Tm.subst2, Tm.weaken_subst] using DefEq.j hC hd hp

public theorem DefEq.transport_typed (hf : Δ ∣ Γ ⊢ f ∶ Π̶ τ (𝓤 ℓ)) (ha : Δ ∣ Γ ⊢ a ∶ τ)
    (hp : Δ ∣ Γ ⊢ p ∶ Id τ a b) :
    Δ ∣ Γ ⊢ Tm.transport p ∶ Π̶ (f b) (⇡ f ⇡ a) :=
  DefEq.transport_congr hf ha hp

public theorem DefEq.transport_refl (hτ : Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓτ) (hf : Δ ∣ Γ ⊢ f ∶ Π̶ τ (𝓤 ℓ))
    (ha : Δ ∣ Γ ⊢ a ∶ τ) :
    Δ ∣ Γ ⊢ Tm.transport refl ≡ ƛ # 0 ∶ Π̶ (f a) (⇡ f ⇡ a) := by
  obtain ⟨hC, hd⟩ := DefEq.transport_parts hf ha
  simpa [Tm.transport, Tm.subst2, Tm.weaken_subst] using DefEq.jβ hτ ha hC hd

public theorem DefEq.transport_of_refl (hτ : Δ ∣ Γ ⊢ τ ∶ 𝓤 ℓτ) (hf : Δ ∣ Γ ⊢ f ∶ Π̶ τ (𝓤 ℓ))
    (ha : Δ ∣ Γ ⊢ a ∶ τ) (hp : Δ ∣ Γ ⊢ p ≡ refl ∶ Id τ a a) :
    Δ ∣ Γ ⊢ Tm.transport p ≡ ƛ # 0 ∶ Π̶ (f a) (⇡ f ⇡ a) :=
  (DefEq.transport_congr hf ha hp).trans (DefEq.transport_refl hτ hf ha)

public theorem DefEq.subst1_congr (hA : Δ ∣ Γ ⊢ A ∶ 𝓤 ℓA) (hB : Δ ∣ Γ ∷ A ⊢ B ∶ 𝓤 ℓ)
    (h : Δ ∣ Γ ⊢ a ≡ a' ∶ A) : Δ ∣ Γ ⊢ B [/ a ] ≡ B [/ a' ] ∶ 𝓤 ℓ :=
  (DefEq.lamβ hB h.wf_left).symm.trans
    ((DefEq.app (DefEq.lam DefEq.u hA hB) h).trans (DefEq.lamβ hB h.symm.wf_left))

syntax (Lean.Parser.Command.visibility)? "term_lemmas " ident " : " ident ident* " in " term : command

meta def Tm.termLemmas (pub : Bool) (p h : Lean.Ident) (xs : Array Lean.Ident) (S : Lean.Term) :
    Lean.MacroM (Lean.TSyntax `command) := do
  let fresh (x : Lean.Name) : Lean.MacroM Lean.Ident :=
    return Lean.mkIdent (← Lean.MonadQuotation.addMacroScope x)
  let n ← fresh `n
  let m ← fresh `m
  let σ ← fresh `σ
  let r ← fresh `r
  let ps := Lean.mkIdent (.mkSimple (p.getId.getString! ++ "_subst"))
  let pr := Lean.mkIdent (.mkSimple (p.getId.getString! ++ "_rename"))
  let pw := Lean.mkIdent (.mkSimple (p.getId.getString! ++ "_weaken"))
  let ws ← xs.mapM fun x => `(⇡ $x)
  let bs ← xs.mapM fun x => `(Lean.Parser.Term.bracketedBinderF| ($x : Tm $S $n))
  let subs ← xs.mapM fun x => `(($x).subst $σ)
  let rens ← xs.mapM fun x => `(($x).rename $r)
  if pub then
    `(@[simp] public theorem $ps:ident {$n $m : Nat} ($σ : Subst $n $m $S) $bs:bracketedBinder* :
          (($h $xs*) : Tm $S $n).subst $σ = $h $subs* := by
        first | rfl | (simp [$h:ident]; done) | simp [$h:ident, Tm.weaken_subst]
      @[simp] public theorem $pr:ident {$n $m : Nat} ($r : Ren $n $m) $bs:bracketedBinder* :
          (($h $xs*) : Tm $S $n).rename $r = $h $rens* := by
        simp only [Tm.rename_eq_subst, $ps:ident]
      @[simp] public theorem $pw:ident {$n : Nat} $bs:bracketedBinder* :
          ⇡ (($h $xs*) : Tm $S $n) = $h $ws* :=
        $pr Ren.succ $xs*)
  else
    `(@[simp] theorem $ps:ident {$n $m : Nat} ($σ : Subst $n $m $S) $bs:bracketedBinder* :
          (($h $xs*) : Tm $S $n).subst $σ = $h $subs* := by
        first | rfl | (simp [$h:ident]; done) | simp [$h:ident, Tm.weaken_subst]
      @[simp] theorem $pr:ident {$n $m : Nat} ($r : Ren $n $m) $bs:bracketedBinder* :
          (($h $xs*) : Tm $S $n).rename $r = $h $rens* := by
        simp only [Tm.rename_eq_subst, $ps:ident]
      @[simp] theorem $pw:ident {$n : Nat} $bs:bracketedBinder* :
          ⇡ (($h $xs*) : Tm $S $n) = $h $ws* :=
        $pr Ren.succ $xs*)

macro_rules
  | `(public term_lemmas $p:ident : $h:ident $xs:ident* in $S) => Tm.termLemmas true p h xs S
  | `(term_lemmas $p:ident : $h:ident $xs:ident* in $S) => Tm.termLemmas false p h xs S

syntax (Lean.Parser.Command.visibility)? "method_lemmas " ident " in " term : command

-- For a method family `e : Fin k → Tm S (n + 2)` with no free variables below the
-- index and argument, generates the pointwise simp lemma `e_subst` saying each method is
-- fixed by `σ.lift.lift`.
meta def Tm.methodLemmas (pub : Bool) (e : Lean.Ident) (S : Lean.Term) :
    Lean.MacroM (Lean.TSyntax `command) := do
  let fresh (x : Lean.Name) : Lean.MacroM Lean.Ident :=
    return Lean.mkIdent (← Lean.MonadQuotation.addMacroScope x)
  let n ← fresh `n
  let m ← fresh `m
  let σ ← fresh `σ
  let k ← fresh `k
  let es := Lean.mkIdent (.mkSimple (e.getId.getString! ++ "_subst"))
  if pub then
    `(@[simp] public theorem $es:ident {$n $m : Nat} ($σ : Subst $n $m $S) :
          ∀ $k, ($e $k : Tm $S ($n + 2)).subst (Subst.lift (Subst.lift $σ)) = $e $k := by
        intro $k:ident
        fin_cases $k:term <;> first | rfl | simp [$e:ident])
  else
    `(@[simp] theorem $es:ident {$n $m : Nat} ($σ : Subst $n $m $S) :
          ∀ $k, ($e $k : Tm $S ($n + 2)).subst (Subst.lift (Subst.lift $σ)) = $e $k := by
        intro $k:ident
        fin_cases $k:term <;> first | rfl | simp [$e:ident])

macro_rules
  | `(public method_lemmas $e:ident in $S) => Tm.methodLemmas true e S
  | `(method_lemmas $e:ident in $S) => Tm.methodLemmas false e S

syntax (Lean.Parser.Command.visibility)? "recursor_lemmas " ident " : " "(" term ")" ident " in " term : command

-- For a recursor `D.recursor e`, generates `e_subst` (via `method_lemmas`) together with
-- `p_rec_subst` and `p_rec_rename`.
meta def Tm.recursorLemmas (pub : Bool) (p : Lean.Ident) (D : Lean.Term) (e : Lean.Ident)
    (S : Lean.Term) : Lean.MacroM (Lean.TSyntax `command) := do
  let fresh (x : Lean.Name) : Lean.MacroM Lean.Ident :=
    return Lean.mkIdent (← Lean.MonadQuotation.addMacroScope x)
  let n ← fresh `n
  let m ← fresh `m
  let σ ← fresh `σ
  let r ← fresh `r
  let es := Lean.mkIdent (.mkSimple (e.getId.getString! ++ "_subst"))
  let ps := Lean.mkIdent (.mkSimple (p.getId.getString! ++ "_rec_subst"))
  let pr := Lean.mkIdent (.mkSimple (p.getId.getString! ++ "_rec_rename"))
  let pw := Lean.mkIdent (.mkSimple (p.getId.getString! ++ "_rec_weaken"))
  if pub then
    `(public method_lemmas $e in $S
      @[simp] public theorem $ps:ident {$n $m : Nat} ($σ : Subst $n $m $S) :
          (($D).recursor $e : Tm $S $n).subst $σ = ($D).recursor $e :=
        (Decl.recursor_subst _ _ $σ).trans (congrArg ($D).recursor (funext ($es $σ)))
      @[simp] public theorem $pr:ident {$n $m : Nat} ($r : Ren $n $m) :
          (($D).recursor $e : Tm $S $n).rename $r = ($D).recursor $e :=
        Tm.rename_of_subst $ps $r
      @[simp] public theorem $pw:ident {$n : Nat} :
          ⇡ (($D).recursor $e : Tm $S $n) = ($D).recursor $e :=
        $pr Ren.succ)
  else
    `(method_lemmas $e in $S
      @[simp] theorem $ps:ident {$n $m : Nat} ($σ : Subst $n $m $S) :
          (($D).recursor $e : Tm $S $n).subst $σ = ($D).recursor $e :=
        (Decl.recursor_subst _ _ $σ).trans (congrArg ($D).recursor (funext ($es $σ)))
      @[simp] theorem $pr:ident {$n $m : Nat} ($r : Ren $n $m) :
          (($D).recursor $e : Tm $S $n).rename $r = ($D).recursor $e :=
        Tm.rename_of_subst $ps $r
      @[simp] theorem $pw:ident {$n : Nat} :
          ⇡ (($D).recursor $e : Tm $S $n) = ($D).recursor $e :=
        $pr Ren.succ)

macro_rules
  | `(public recursor_lemmas $p:ident : ($D:term) $e:ident in $S) =>
    Tm.recursorLemmas true p D e S
  | `(recursor_lemmas $p:ident : ($D:term) $e:ident in $S) =>
    Tm.recursorLemmas false p D e S
