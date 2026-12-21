module

public import PositiveTT.Model.Normalization.Normalization
import PositiveTT.OperationalSemantics.ReductionProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Syntax.SignatureProperties

namespace Normalization

open Normalization

@[simp]
theorem Sig.eval_elimArg (Δ : Sig s) (c : Fin s) (κ : Fin a) (P : Tm s (n + 2))
    (e : Fin a → Tm s (n + 2)) (j u : Tm s n) (ρ : ValEnv n) :
    ⟦ Δ ∣ Δ.elimArg c a κ P e j u ⟧ᵈ ρ = (Δ : ActionEnv s) c a κ (⟦ Δ ∣ j ⟧ᵈ ρ)
      (Dinf.elimFun (Dinf.methodsTest a ⟦ Δ ∣ P ⟧ᵈ (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ)
        (Dinf.elimFix a ((Δ : ActionEnv s) c a) ⟦ Δ ∣ P ⟧ᵈ (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ))
        (⟦ Δ ∣ u ⟧ᵈ ρ) := by
  by_cases ha : a = (Δ c).arity
  · subst ha
    simp [Sig.elimArg, dite_eq_left (Sig.decl_arity Δ c).symm, Sig.actions, Sig.action, Sig.up_eq,
      Sig.eval_recursor, Tm.eval_embed (Nat.le_of_lt c.isLt) (fun _ => rfl)]
    rfl
  · simp [Sig.elimArg, Sig.actions, Sig.action, ha, show ¬ a = Δ[c].arity from ha]

theorem Step.eval_le (h : Δ ⊢ t₁ ⟶ t₂) (ρ : ValEnv _) : ⟦ Δ ∣ t₁ ⟧ᵈ ρ ≤ ⟦ Δ ∣ t₂ ⟧ᵈ ρ := by
  induction h with
  | appLam b a =>
    refine (Dinf.seq_le _ _).trans ((ScottContinuousF.le₂ Dinf.appNe (Dinf.seq_le _ _) le_rfl).trans ?_)
    simp
  | fstPair a b =>
    refine (ScottContinuousF.le₁ Dinf.fstNe ((Dinf.seq_le _ _).trans (Dinf.seq_le _ _))).trans ?_
    simp
  | sndPair a b =>
    refine (ScottContinuousF.le₁ Dinf.sndNe ((Dinf.seq_le _ _).trans (Dinf.seq_le _ _))).trans ?_
    simp
  | jRefl C d =>
    refine (Dinf.seq_le _ _).trans ((Dinf.seq_le _ _).trans ?_)
    simp
  | topElimStar C d =>
    refine (Dinf.seq_le _ _).trans ?_
    simp
  | elimCtor κ P e j u =>
    refine (Dinf.seq_le _ _).trans ((Dinf.seq_le _ _).trans ((ScottContinuousF.le₁ _ (Dinf.seq_le _ _)).trans ?_))
    simp [Dinf.elimFix_eq]
  | piDom _ ih =>
    exact ScottContinuousF.le₂ Dinf.seq (ih ρ)
      (ScottContinuousF.le₂ Dinf.seq le_rfl (ScottContinuousF.le₂ Dinf.pi (ih ρ) le_rfl))
  | piCod _ ih =>
    exact ScottContinuousF.le₂ Dinf.seq le_rfl (ScottContinuousF.le₂ Dinf.seq (ih _)
      (ScottContinuousF.le₂ Dinf.pi le_rfl fun d => ih (ρ ∷ d)))
  | sigmaDom _ ih =>
    exact ScottContinuousF.le₂ Dinf.seq (ih ρ)
      (ScottContinuousF.le₂ Dinf.seq le_rfl (ScottContinuousF.le₂ Dinf.sigma (ih ρ) le_rfl))
  | sigmaCod _ ih =>
    exact ScottContinuousF.le₂ Dinf.seq le_rfl (ScottContinuousF.le₂ Dinf.seq (ih _)
      (ScottContinuousF.le₂ Dinf.sigma le_rfl fun d => ih (ρ ∷ d)))
  | lamBody _ ih =>
    exact ScottContinuousF.le₂ Dinf.seq (ih _) (ScottContinuousF.le₁ Dinf.lam fun d => ih (ρ ∷ d))
  | appFun _ ih =>
    exact ScottContinuousF.le₂ Dinf.seq le_rfl (ScottContinuousF.le₂ Dinf.appNe (ih ρ) le_rfl)
  | appArg _ ih =>
    exact ScottContinuousF.le₂ Dinf.seq (ih ρ) (ScottContinuousF.le₂ Dinf.appNe le_rfl (ih ρ))
  | pairFst _ ih =>
    exact ScottContinuousF.le₂ Dinf.seq (ih ρ)
      (ScottContinuousF.le₂ Dinf.seq le_rfl (ScottContinuousF.le₂ Dinf.pair (ih ρ) le_rfl))
  | pairSnd _ ih =>
    exact ScottContinuousF.le₂ Dinf.seq le_rfl
      (ScottContinuousF.le₂ Dinf.seq (ih ρ) (ScottContinuousF.le₂ Dinf.pair le_rfl (ih ρ)))
  | fst _ ih => exact ScottContinuousF.le₁ Dinf.fstNe (ih ρ)
  | snd _ ih => exact ScottContinuousF.le₁ Dinf.sndNe (ih ρ)
  | idType _ ih =>
    exact ScottContinuousF.le₂ Dinf.seq (ih ρ) (ScottContinuousF.le₂ Dinf.seq le_rfl
      (ScottContinuousF.le₂ Dinf.seq le_rfl (ScottContinuousF.le₃ Dinf.id (ih ρ) le_rfl le_rfl)))
  | idLeft _ ih =>
    exact ScottContinuousF.le₂ Dinf.seq le_rfl (ScottContinuousF.le₂ Dinf.seq (ih ρ)
      (ScottContinuousF.le₂ Dinf.seq le_rfl (ScottContinuousF.le₃ Dinf.id le_rfl (ih ρ) le_rfl)))
  | idRight _ ih =>
    exact ScottContinuousF.le₂ Dinf.seq le_rfl (ScottContinuousF.le₂ Dinf.seq le_rfl
      (ScottContinuousF.le₂ Dinf.seq (ih ρ) (ScottContinuousF.le₃ Dinf.id le_rfl le_rfl (ih ρ))))
  | jMotive _ ih => exact ScottContinuousF.le₂ Dinf.seq (ih _) le_rfl
  | jBase _ ih =>
    exact ScottContinuousF.le₂ Dinf.seq le_rfl
      (ScottContinuousF.le₂ Dinf.seq (ih ρ) (ScottContinuousF.le₂ Dinf.whenRefl le_rfl (ih ρ)))
  | jPath _ ih =>
    exact ScottContinuousF.le₂ Dinf.seq le_rfl
      (ScottContinuousF.le₂ Dinf.seq le_rfl (ScottContinuousF.le₂ Dinf.whenRefl (ih ρ) le_rfl))
  | topElimMotive _ ih => exact ScottContinuousF.le₂ Dinf.seq (ih _) le_rfl
  | topElimBase _ ih =>
    exact ScottContinuousF.le₂ Dinf.seq le_rfl (ScottContinuousF.le₂ Dinf.whenStar le_rfl (ih ρ))
  | topElimTarget _ ih =>
    exact ScottContinuousF.le₂ Dinf.seq le_rfl (ScottContinuousF.le₂ Dinf.whenStar (ih ρ) le_rfl)
  | mu _ ih => exact ScottContinuousF.le₂ Dinf.seq (ih ρ) (ScottContinuousF.le₁ (Dinf.mu _) (ih ρ))
  | ctor _ ih => exact ScottContinuousF.le₂ Dinf.seq (ih ρ) (ScottContinuousF.le₁ (Dinf.inj _ _) (ih ρ))
  | elimMotive _ ih =>
    exact ScottContinuousF.le₂ Dinf.seq (Dinf.methodsTest_le (fun ρ => ih ρ) (fun _ _ => le_rfl) ρ)
      (ScottContinuousF.le₂ Dinf.seq le_rfl
        (Dinf.elimFix_le (fun ρ => ih ρ) (fun _ _ => le_rfl) ρ _ _))
  | @elimMethod _ _ e u _ _ _ _ κ h ih =>
    have hE : ∀ k ρ, ⟦ Δ ∣ e k ⟧ᵈ ρ ≤ ⟦ Δ ∣ Function.update e κ u k ⟧ᵈ ρ := fun k ρ => by
      by_cases hk : k = κ
      · subst hk
        simpa using ih ρ
      · simp [hk]
    exact ScottContinuousF.le₂ Dinf.seq (Dinf.methodsTest_le (fun _ => le_rfl) hE ρ)
      (ScottContinuousF.le₂ Dinf.seq le_rfl (Dinf.elimFix_le (fun _ => le_rfl) hE ρ _ _))
  | elimIndex _ ih =>
    exact ScottContinuousF.le₂ Dinf.seq le_rfl
      (ScottContinuousF.le₂ Dinf.seq (ih ρ) (ScottContinuousF.le₂ _ (ih ρ) le_rfl))
  | elimTarget _ ih =>
    exact ScottContinuousF.le₂ Dinf.seq le_rfl
      (ScottContinuousF.le₂ Dinf.seq le_rfl (ScottContinuousF.le₁ _ (ih ρ)))

theorem Steps.eval_le (h : Δ ⊢ t₁ ⟶* t₂) (ρ : ValEnv _) : ⟦ Δ ∣ t₁ ⟧ᵈ ρ ≤ ⟦ Δ ∣ t₂ ⟧ᵈ ρ := by
  induction h with
  | «refl» => exact le_rfl
  | tail _ h ih => exact ih.trans (h.eval_le ρ)

@[simp]
def Tm.introTag : Tm s n → Option Tag
  | 𝓤 ℓ => some (.univ ℓ)
  | Π̶ _ _ => some .pi
  | ƛ _ => some .lam
  | Σ̶ _ _ => some .sigma
  | ⸨ _ , _ ⸩ => some .pair
  | Id _ _ _ => some .id
  | refl => some .refl
  | ⊤̶ => some .top
  | ⋆ => some .star
  | μ c _ => some (.mu c)
  | .ctor c k _ => some (.inj c k)
  | _ => none

theorem Tm.eval_intro (h : t.IsIntro) :
    ⟦ Δ ∣ t ⟧ᵈ ρ = ⊥ ∨ (⟦ Δ ∣ t ⟧ᵈ ρ).tagOf = t.introTag := by
  by_cases hne : ⟦ Δ ∣ t ⟧ᵈ ρ = ⊥
  · exact .inl hne
  · right
    cases h <;> simp [Dinf.tagOf_seq] at hne ⊢ <;> exact hne

theorem Tm.eval_normal (Δ : Sig s) : (t : Tm s 0) → (∀ v, ¬ Δ ⊢ t ⟶ v) → (ρ : ValEnv 0) →
    ⟦ Δ ∣ t ⟧ᵈ ρ = ⊥ ∨ t.IsIntro ∧ (⟦ Δ ∣ t ⟧ᵈ ρ).tagOf = t.introTag
  | # i, _, _ => i.elim0
  | 𝓤 ℓ, _, _ => (Tm.eval_intro (.univ ℓ)).imp_right (⟨.univ ℓ, ·⟩)
  | Π̶ τ υ, _, _ => (Tm.eval_intro (.pi τ υ)).imp_right (⟨.pi τ υ, ·⟩)
  | Σ̶ τ υ, _, _ => (Tm.eval_intro (.sigma τ υ)).imp_right (⟨.sigma τ υ, ·⟩)
  | ƛ b, _, _ => (Tm.eval_intro (.lam b)).imp_right (⟨.lam b, ·⟩)
  | ⸨ a , b ⸩, _, _ => (Tm.eval_intro (.pair a b)).imp_right (⟨.pair a b, ·⟩)
  | Id τ a b, _, _ => (Tm.eval_intro (.id τ a b)).imp_right (⟨.id τ a b, ·⟩)
  | refl, _, _ => (Tm.eval_intro .refl).imp_right (⟨.refl, ·⟩)
  | ⊤̶, _, _ => (Tm.eval_intro .top).imp_right (⟨.top, ·⟩)
  | ⋆, _, _ => (Tm.eval_intro .star).imp_right (⟨.star, ·⟩)
  | μ c a, _, _ => (Tm.eval_intro (.mu c a)).imp_right (⟨.mu c a, ·⟩)
  | .ctor c k u, _, _ => (Tm.eval_intro (.ctor c k u)).imp_right (⟨.ctor c k u, ·⟩)
  | .app f a, hn, ρ => .inl <| by
    suffices h : Dinf.appNe (⟦ Δ ∣ f ⟧ᵈ ρ) (⟦ Δ ∣ a ⟧ᵈ ρ) = ⊥ by simp [h]
    rcases Tm.eval_normal Δ f (fun v h => hn _ (.appFun h)) ρ with hb | ⟨hi, tag⟩
    · simp [hb]
    cases hi with
    | lam b => exact absurd (.appLam b a) (hn _)
    | _ => exact Dinf.appNe_of_tagOf tag (by simp) (by simp) _
  | pr₁ p, hn, ρ => .inl <| by
    suffices h : Dinf.fstNe (⟦ Δ ∣ p ⟧ᵈ ρ) = ⊥ by simp [h]
    rcases Tm.eval_normal Δ p (fun v h => hn _ (.fst h)) ρ with hb | ⟨hi, tag⟩
    · simp [hb]
    cases hi with
    | pair a b => exact absurd (.fstPair a b) (hn _)
    | _ => exact Dinf.fstNe_of_tagOf tag (by simp) (by simp)
  | pr₂ p, hn, ρ => .inl <| by
    suffices h : Dinf.sndNe (⟦ Δ ∣ p ⟧ᵈ ρ) = ⊥ by simp [h]
    rcases Tm.eval_normal Δ p (fun v h => hn _ (.snd h)) ρ with hb | ⟨hi, tag⟩
    · simp [hb]
    cases hi with
    | pair a b => exact absurd (.sndPair a b) (hn _)
    | _ => exact Dinf.sndNe_of_tagOf tag (by simp) (by simp)
  | J C d p, hn, ρ => .inl <| by
    suffices h : Dinf.whenRefl (⟦ Δ ∣ p ⟧ᵈ ρ) (⟦ Δ ∣ d ⟧ᵈ ρ) = ⊥ by simp [h]
    rcases Tm.eval_normal Δ p (fun v h => hn _ (.jPath h)) ρ with hb | ⟨hi, tag⟩
    · simp [hb]
    cases hi with
    | «refl» => exact absurd (.jRefl C d) (hn _)
    | _ => exact Dinf.whenRefl_of_tagOf tag (by simp) (by simp) _
  | .topElim C d t, hn, ρ => .inl <| by
    suffices h : Dinf.whenStar (⟦ Δ ∣ t ⟧ᵈ ρ) (⟦ Δ ∣ d ⟧ᵈ ρ) = ⊥ by simp [h]
    rcases Tm.eval_normal Δ t (fun v h => hn _ (.topElimTarget h)) ρ with hb | ⟨hi, tag⟩
    · simp [hb]
    cases hi with
    | star => exact absurd (.topElimStar C d) (hn _)
    | _ => exact Dinf.whenStar_of_tagOf tag (by simp) (by simp) _
  | .elim c a P e j t, hn, ρ => .inl <| by
    suffices h : Dinf.elimFix a ((Δ : ActionEnv s) c a) ⟦ Δ ∣ P ⟧ᵈ (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ
        (⟦ Δ ∣ j ⟧ᵈ ρ) (⟦ Δ ∣ t ⟧ᵈ ρ) = ⊥ by simp [h]
    rw [Dinf.elimFix_eq]
    rcases Tm.eval_normal Δ t (fun v h => hn _ (.elimTarget h)) ρ with hb | ⟨hi, tag⟩
    · simp [hb]
    cases hi with
    | ctor c₂ k u =>
      refine Dinf.dispatchNe_of_tagOf tag (by simp) (fun _ _ he => ?_) _
      simp at he
      obtain ⟨-, rfl⟩ := he
      by_contra hk
      exact hn _ (Step.elimCtor ⟨k, Nat.lt_of_not_le hk⟩ P e j u)
    | _ => exact Dinf.dispatchNe_of_tagOf tag (by simp) (by simp) _

theorem DefEq.eval_mu (hΔ : ⊢ Δ) (h : Δ ∣ ∅ ⊢ t ∶ μ c j) :
    ⟦ Δ ∣ t ⟧ᵈ (neEnv 0) = Dinf.ne ∨ ∃ k u, ⟦ Δ ∣ t ⟧ᵈ (neEnv 0) = Dinf.inj c k u := by
  obtain ⟨W, hW⟩ := Sig.admissible Δ
  obtain ⟨k, R, d, r⟩ := h.sound hΔ hW (Models.neEnv hΔ hW .nil)
  have hd : ∀ {x y : D∞} {S}, (⊨[W] x ∼ y ∈[k] S) → x ≠ ⊥ := by
    intro x y S d
    cases d <;> simp
  have hI : ⟦ Δ ∣ j ⟧ᵈ (neEnv 0) ≠ ⊥ := fun e => hd d (by simp [e])
  simp [Dinf.seq_of_ne_bot hI] at d
  obtain ⟨_, _, _, _, entry, -, -, -, rfl⟩ := DecodeAt.mu_left d
  cases (hW.fixed c c.isLt).symm.trans entry
  rcases Sig.fix_cases r with ⟨e, -⟩ | ⟨k, u, -, e, -⟩
  · exact .inl e
  · exact .inr ⟨k, u, e⟩

public theorem DefEq.canonicity (hΔ : ⊢ Δ) (h : Δ ∣ ∅ ⊢ t ∶ μ c j) :
    ∃ k u, Δ ⊢ t ⟶* Tm.ctor c k u := by
  obtain ⟨n, hs, hn⟩ := (DefEq.sn hΔ .nil h).exists_normal
  have hle := Steps.eval_le hs (neEnv 0)
  rcases Tm.eval_normal Δ n hn (neEnv 0) with hb | ⟨hi, tag⟩
  · exact absurd (le_bot_iff.mp (hb ▸ hle)) (DefEq.total hΔ .nil h)
  rcases DefEq.eval_mu hΔ h with he | ⟨k, u, he⟩
  · have hne := Dinf.tagOf_mono (t := .ne) hle (by simp [he])
    simp [tag] at hne
    cases hi <;> simp at hne
  · have hinj := Dinf.tagOf_mono (t := .inj c k) hle (by simp [he])
    simp [tag] at hinj
    cases hi with
    | ctor c₁ k₁ u₁ =>
      simp at hinj
      obtain ⟨hc, rfl⟩ := hinj
      obtain rfl : c₁ = c := Fin.ext hc
      exact ⟨k₁, u₁, hs⟩
    | _ => simp at hinj

end Normalization
