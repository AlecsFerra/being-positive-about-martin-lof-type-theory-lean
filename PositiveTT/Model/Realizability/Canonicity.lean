module

public import PositiveTT.Model.Realizability.Consistency
public import PositiveTT.OperationalSemantics.Reduction
import PositiveTT.Model.Realizability.Body
import PositiveTT.OperationalSemantics.ReductionProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Syntax.SignatureProperties

namespace Realizability

open Realizability

theorem Dinf.dispatch_of_tagOf (h : x.tagOf = some t) (hi : ∀ c k, t = .inj c k → a ≤ k)
    (g : Fin a → D∞ →ₛ D∞) : Dinf.dispatch a g x = ⊥ := by
  cases t with
  | inj c k => simp [Dinf.dispatch, h, Nat.not_lt.mpr (hi c k rfl)]
  | _ => simp [Dinf.dispatch, h]

theorem Dinf.recursor_le {Φ : Fin a → ValEnv 1 →ₛ (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞}
    {E₁ E₂ : Fin a → ValEnv (n + 2) →ₛ D∞} (hE : ∀ k ρ, E₁ k ρ ≤ E₂ k ρ) (ρ : ValEnv n) :
    Dinf.recursor a Φ E₁ ρ ≤ Dinf.recursor a Φ E₂ ρ := by
  simp [Dinf.recursor]
  refine ScottContinuousF.le₁ ScottContinuous.lfp fun g k x => ?_
  simp
  exact ScottContinuousF.le₂ _ (fun i v => by simpa using hE i _) le_rfl

theorem Sig.eval_elimArg (Δ : Sig s) (c : Fin s) (κ : Fin a) (P : Tm s (n + 2))
    (e : Fin a → Tm s (n + 2)) (j u : Tm s n) (ρ : ValEnv n) :
    ⟦ Δ ∣ Δ.elimArg c a κ P e j u ⟧ᵈ ρ = (Δ : DescEnv s) c a κ (∅ ∷ ⟦ Δ ∣ j ⟧ᵈ ρ)
      (Dinf.recursor a ((Δ : DescEnv s) c a) (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ) (⟦ Δ ∣ u ⟧ᵈ ρ) := by
  by_cases ha : a = (Δ c).arity
  · subst ha
    rw [Sig.elimArg, dite_eq_left (Sig.decl_arity Δ c).symm]
    refine (Sig.eval_up Δ le_rfl c κ e j u ρ).trans ?_
    erw [Sig.descEnv_body Δ le_rfl c κ]
    rfl
  · simp [Sig.elimArg, Sig.descEnv, Sig.desc, ha, show ¬ a = Δ[c].arity from ha]

theorem Step.eval_le (h : Δ ⊢ t₁ ⟶ t₂) (ρ : ValEnv _) : ⟦ Δ ∣ t₁ ⟧ᵈ ρ ≤ ⟦ Δ ∣ t₂ ⟧ᵈ ρ := by
  induction h with
  | appLam τ b a => simp [Tm.eval_subst1]
  | fstPair => simp
  | sndPair => simp
  | jRefl => simp
  | topElimStar C d => simp
  | elimCtor κ P e j u =>
    simp [Tm.eval, Tm.eval_subst2, Sig.eval_elimArg]
    rw [Dinf.recursor_fix, Dinf.dispatch_inj]
    rfl
  | piDom _ ih => exact ScottContinuousF.le₂ Dinf.pi (ih ρ) le_rfl
  | piCod _ ih => exact ScottContinuousF.le₂ Dinf.pi le_rfl fun d => ih (ρ ∷ d)
  | sigmaDom _ ih => exact ScottContinuousF.le₂ Dinf.sigma (ih ρ) le_rfl
  | sigmaCod _ ih => exact ScottContinuousF.le₂ Dinf.sigma le_rfl fun d => ih (ρ ∷ d)
  | lamDom _ _ => exact le_rfl
  | lamBody _ ih => exact ScottContinuousF.le₁ Dinf.lam fun d => ih (ρ ∷ d)
  | appFun _ ih => exact ScottContinuousF.le₂ Dinf.app (ih ρ) le_rfl
  | appArg _ ih => exact ScottContinuousF.le₂ Dinf.app le_rfl (ih ρ)
  | pairCod _ _ | reflType _ _ | reflPoint _ _ | ctorIndex _ _ => exact le_rfl
  | pairFst _ ih => exact ScottContinuousF.le₂ Dinf.pair (ih ρ) le_rfl
  | pairSnd _ ih => exact ScottContinuousF.le₂ Dinf.pair le_rfl (ih ρ)
  | fst _ ih => exact ScottContinuousF.le₁ Dinf.fst (ih ρ)
  | snd _ ih => exact ScottContinuousF.le₁ Dinf.snd (ih ρ)
  | idType _ ih => exact ScottContinuousF.le₃ Dinf.id (ih ρ) le_rfl le_rfl
  | idLeft _ ih => exact ScottContinuousF.le₃ Dinf.id le_rfl (ih ρ) le_rfl
  | idRight _ ih => exact ScottContinuousF.le₃ Dinf.id le_rfl le_rfl (ih ρ)
  | jMotive _ _ => exact le_rfl
  | jBase _ ih => exact ScottContinuousF.le₂ Dinf.whenRefl le_rfl (ih ρ)
  | jPath _ ih => exact ScottContinuousF.le₂ Dinf.whenRefl (ih ρ) le_rfl
  | topElimMotive _ _ => exact le_rfl
  | topElimBase _ ih => exact ScottContinuousF.le₂ Dinf.whenStar le_rfl (ih ρ)
  | topElimTarget _ ih => exact ScottContinuousF.le₂ Dinf.whenStar (ih ρ) le_rfl
  | mu _ ih => exact ScottContinuousF.le₁ (Dinf.mu _) (ih ρ)
  | ctor _ ih => exact ScottContinuousF.le₁ (Dinf.inj _ _) (ih ρ)
  | elimMotive _ _ => exact le_rfl
  | @elimMethod _ _ e u _ _ _ _ κ h ih =>
    have hE : ∀ k ρ, ⟦ Δ ∣ e k ⟧ᵈ ρ ≤ ⟦ Δ ∣ Function.update e κ u k ⟧ᵈ ρ := fun k ρ => by
      by_cases hk : k = κ
      · subst hk
        simpa using ih ρ
      · simp [hk]
    exact Dinf.recursor_le hE ρ _ _
  | elimIndex _ ih => exact (Dinf.recursor _ _ _ ρ).monotone (ih ρ) _
  | elimTarget _ ih => exact (Dinf.recursor _ _ _ ρ _).monotone (ih ρ)

public theorem Steps.eval_le (h : Δ ⊢ t₁ ⟶* t₂) (ρ : ValEnv _) : ⟦ Δ ∣ t₁ ⟧ᵈ ρ ≤ ⟦ Δ ∣ t₂ ⟧ᵈ ρ := by
  induction h with
  | «refl» => exact le_rfl
  | tail _ h ih => exact ih.trans (h.eval_le ρ)

@[simp, expose]
public def Tm.introTag : Tm s n → Option Tag
  | 𝓤 ℓ => some (.univ ℓ)
  | Π̶ _ _ => some .pi
  | ƛ _ _ => some .lam
  | Σ̶ _ _ => some .sigma
  | ⸨ _ , _ ⸩[ _ ] => some .pair
  | Id _ _ _ => some .id
  | refl _ _ => some .refl
  | ⊤̶ => some .top
  | ⋆ => some .star
  | μ c _ => some (.mu c)
  | .ctor c k _ _ => some (.inj c k)
  | _ => none

theorem Tm.eval_intro (h : t.IsIntro) : (⟦ Δ ∣ t ⟧ᵈ ρ).tagOf = t.introTag := by
  cases h <;> simp

public theorem Tm.eval_normal (Δ : Sig s) : (t : Tm s 0) → (∀ v, ¬ Δ ⊢ t ⟶ v) → (ρ : ValEnv 0) →
    ⟦ Δ ∣ t ⟧ᵈ ρ = ⊥ ∨ t.IsIntro ∧ (⟦ Δ ∣ t ⟧ᵈ ρ).tagOf = t.introTag
  | # i, _, _ => i.elim0
  | 𝓤 ℓ, _, _ => .inr ⟨.univ ℓ, Tm.eval_intro (.univ ℓ)⟩
  | Π̶ τ υ, _, _ => .inr ⟨.pi τ υ, Tm.eval_intro (.pi τ υ)⟩
  | Σ̶ τ υ, _, _ => .inr ⟨.sigma τ υ, Tm.eval_intro (.sigma τ υ)⟩
  | ƛ τ b, _, _ => .inr ⟨.lam τ b, Tm.eval_intro (.lam τ b)⟩
  | ⸨ a , b ⸩[ υ ], _, _ => .inr ⟨.pair υ a b, Tm.eval_intro (.pair υ a b)⟩
  | Id τ a b, _, _ => .inr ⟨.id τ a b, Tm.eval_intro (.id τ a b)⟩
  | refl τ a, _, _ => .inr ⟨.refl τ a, Tm.eval_intro (.refl τ a)⟩
  | ⊤̶, _, _ => .inr ⟨.top, Tm.eval_intro .top⟩
  | ⋆, _, _ => .inr ⟨.star, Tm.eval_intro .star⟩
  | μ c a, _, _ => .inr ⟨.mu c a, Tm.eval_intro (.mu c a)⟩
  | .ctor c k i u, _, _ => .inr ⟨.ctor c k i u, Tm.eval_intro (.ctor c k i u)⟩
  | .app f a, hn, ρ => .inl <| by
    suffices h : Dinf.app (⟦ Δ ∣ f ⟧ᵈ ρ) (⟦ Δ ∣ a ⟧ᵈ ρ) = ⊥ by simp [h]
    rcases Tm.eval_normal Δ f (fun v h => hn _ (.appFun h)) ρ with hb | ⟨hi, tag⟩
    · simp [hb]
    cases hi with
    | lam τ b => exact absurd (.appLam τ b a) (hn _)
    | _ => exact Dinf.projW_of_tagOf tag (by simp) _ _
  | pr₁ p, hn, ρ => .inl <| by
    suffices h : Dinf.fst (⟦ Δ ∣ p ⟧ᵈ ρ) = ⊥ by simp [h]
    rcases Tm.eval_normal Δ p (fun v h => hn _ (.fst h)) ρ with hb | ⟨hi, tag⟩
    · simp [hb]
    cases hi with
    | pair υ a b => exact absurd (.fstPair υ a b) (hn _)
    | _ => exact Dinf.projV_of_tagOf tag (by simp) _
  | pr₂ p, hn, ρ => .inl <| by
    suffices h : Dinf.snd (⟦ Δ ∣ p ⟧ᵈ ρ) = ⊥ by simp [h]
    rcases Tm.eval_normal Δ p (fun v h => hn _ (.snd h)) ρ with hb | ⟨hi, tag⟩
    · simp [hb]
    cases hi with
    | pair υ a b => exact absurd (.sndPair υ a b) (hn _)
    | _ => exact Dinf.projV_of_tagOf tag (by simp) _
  | J C d p, hn, ρ => .inl <| by
    suffices h : Dinf.whenRefl (⟦ Δ ∣ p ⟧ᵈ ρ) (⟦ Δ ∣ d ⟧ᵈ ρ) = ⊥ by simp [h]
    rcases Tm.eval_normal Δ p (fun v h => hn _ (.jPath h)) ρ with hb | ⟨hi, tag⟩
    · simp [hb]
    cases hi with
    | «refl» τ a => exact absurd (.jRefl C d τ a) (hn _)
    | _ => exact Dinf.whenRefl_of_tagOf tag (by simp) (by simp) _
  | .topElim C d t, hn, ρ => .inl <| by
    suffices h : Dinf.whenStar (⟦ Δ ∣ t ⟧ᵈ ρ) (⟦ Δ ∣ d ⟧ᵈ ρ) = ⊥ by simp [h]
    rcases Tm.eval_normal Δ t (fun v h => hn _ (.topElimTarget h)) ρ with hb | ⟨hi, tag⟩
    · simp [hb]
    cases hi with
    | star => exact absurd (.topElimStar C d) (hn _)
    | _ => exact Dinf.whenStar_of_tagOf tag (by simp) (by simp) _
  | .elim c a P e j t, hn, ρ => .inl <| by
    suffices h : Dinf.recursor a ((Δ : DescEnv s) c a) (fun k => ⟦ Δ ∣ e k ⟧ᵈ) ρ
        (⟦ Δ ∣ j ⟧ᵈ ρ) (⟦ Δ ∣ t ⟧ᵈ ρ) = ⊥ by simp [h]
    rw [Dinf.recursor_fix]
    rcases Tm.eval_normal Δ t (fun v h => hn _ (.elimTarget h)) ρ with hb | ⟨hi, tag⟩
    · simp [hb, Dinf.dispatch]
    cases hi with
    | ctor c₂ k _ u =>
      refine Dinf.dispatch_of_tagOf tag (fun _ _ he => ?_) _
      simp at he
      obtain ⟨-, rfl⟩ := he
      by_contra hk
      exact hn _ (Step.elimCtor ⟨k, Nat.lt_of_not_le hk⟩ P e j u)
    | _ => exact Dinf.dispatch_of_tagOf tag (by simp) _

end Realizability
