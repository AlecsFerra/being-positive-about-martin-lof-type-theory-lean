module

public import PositiveTT.Model.Normalization.Valid
import PositiveTT.Syntax.PolarityProperties
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties
public import Mathlib.Order.FixedPoints

namespace Normalization

open Normalization

public theorem Sig.eval_indexTy (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (ρ : ValEnv n) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].indexTy ⟧ᵈ ρ = Sig.indexVal Δ (Fin.castLE hk c) := by
  rw [Decl.indexTy, Sig.decl, Tm.ofClosed, Tm.eval_rename,
    Tm.eval_embed (Nat.le_of_lt c.isLt) (fun _ => rfl), Sig.indexVal]
  exact congrArg _ (Env.ext fun i => i.elim0)

public theorem Sig.eval_body (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity) (X i : Tm k n) (ρ : ValEnv n) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].body j [/ X , i ] ⟧ᵈ ρ
      = Sig.bodyVal Δ (Fin.castLE hk c) j (⟦ Δ ∣ X ⟧ᵈ ρ) (⟦ Δ ∣ i ⟧ᵈ ρ) := by
  have hnil : (Subst.nil : Subst 0 n k).eval Δ ρ = ∅ := funext fun i => i.elim0
  rw [Sig.decl_body_subst2, Tm.eval_subst, Sig.decl_body_zero, Subst.pair,
    Subst.eval_extend, Subst.eval_extend, hnil]
  exact Tm.eval_embed (Nat.le_of_lt c.isLt) (fun _ => rfl) _ _

public theorem Sig.eval_family (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (ρ : ValEnv n) :
    ⟦ Δ ∣ ((Δ.prefix hk)[c].family : Tm k n) ⟧ᵈ ρ
      = Sig.indexVal Δ (Fin.castLE hk c) ⨾ Dinf.strictFam c := by
  rw [Decl.eval_family, Sig.eval_indexTy]
  rfl

public theorem Sig.eval_argTy (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity) (ix : Tm k n) (ρ : ValEnv n)
    (hI : Sig.indexVal Δ (Fin.castLE hk c) ≠ ⊥) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].body j [/ (Δ.prefix hk)[c].family , ix ] ⟧ᵈ ρ
      = Sig.bodyVal Δ (Fin.castLE hk c) j (Dinf.strictFam c) (⟦ Δ ∣ ix ⟧ᵈ ρ) := by
  rw [Sig.eval_body, Sig.eval_family, Dinf.seq_of_ne_bot hI]

public theorem Sig.eval_argTotal (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity) (P : Tm k (n + 2)) (ρ : ValEnv n) (d : D∞) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].body j [/ ⇡ ((Δ.prefix hk)[c].total P) , # 0 ] ⟧ᵈ (ρ ∷ d)
      = Sig.bodyVal Δ (Fin.castLE hk c) j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ ρ) d := by
  rw [Sig.eval_body, Tm.eval_weaken]
  simp

public theorem Sig.eval_methodTy_ctor (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity) (P : Tm k (n + 2)) (ρ : ValEnv n) (d v : D∞) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].methodTy j P ⟧ᵈ (ρ ∷ d ∷ v)
      = ⟦ Δ ∣ P ⟧ᵈ (ρ ∷ d ∷ ⟦ Δ ∣ Tm.ctor c j (# 1) ((Δ.prefix hk)[c].down j P.weakenUnder2 # 1 # 0) ⟧ᵈ
          (ρ ∷ d ∷ v)) := by
  rw [Decl.methodTy, Tm.eval_subst2, Tm.eval_weakenUnder2]
  simp

public theorem Sig.Sound.index_stage {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) :
    ⊨[Δ.stage c W] Sig.indexVal Δ c ∼ Sig.indexVal Δ c ∈[Δ[c].level] Sig.idx Δ c (Δ.stage c W) := by
  have hadm := Sig.recompute_admissible Δ c (Δ.stage_levels hW.levels c) (hW.finite.stage Δ c)
    (World.Good.stage hW.good Δ c)
  obtain ⟨⟨R, d⟩, -, -⟩ :=
    (ih 0 ∅ _ _ _ (WfSig.entry_wf hΔ c).index _ hadm).types (Models.nil _ _ ∅ ∅)
  have d' : ⊨[Δ.stage c W] Sig.indexVal Δ c ∼ Sig.indexVal Δ c ∈[Δ[c].level] R :=
    Decode.agree (Sig.recompute_agree hW hc (Δ.stageLike_stage c W)) d
  rw [Sig.idx, Decode.per_eq d']
  exact d'

public theorem Sig.Sound.index {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) :
    ⊨[W] Sig.indexVal Δ c ∼ Sig.indexVal Δ c ∈[Δ[c].level] Sig.idx Δ c (Δ.stage c W) :=
  Decode.extend (Δ.stage_le c W) (Δ.stage_agree hW.levels c) (ih.index_stage hΔ hW hc)

public theorem Sig.Sound.body {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) (hV : Δ.StageLike c W V) (hlev : Δ.Levels V)
    (hfin : V.Finite) (hgood : V.Good) (ha : c.val ≤ a) (X : Sig.idx Δ c (Δ.stage c W) →ₚ PER D∞)
    (hX : V a = some ⟨Δ[c].level, Sig.idx Δ c (Δ.stage c W), X⟩) (j : Fin (Δ c).arity)
    (r : i ~ i' ∈ₚ Sig.idx Δ c (Δ.stage c W)) :
    ∃ R, ⊨[V] Sig.bodyVal Δ c j (Dinf.strictFam a) i ∼ Sig.bodyVal Δ c j (Dinf.strictFam a) i'
      ∈[Δ[c].level] R := by
  have hadm := Sig.recompute_admissible Δ c hlev hfin hgood
  have agree : World.Agree Δ[c].level (Sig.recompute Δ c V) V := Sig.recompute_agree hW hc hV
  have dIV := Decode.extend hV.le (hV.agree hlev) (ih.index_stage hΔ hW hc)
  have dIR := Decode.agree agree.symm dIV
  have hXR : Sig.recompute Δ c V a = some ⟨Δ[c].level, Sig.idx Δ c (Δ.stage c W), X⟩ := by
    simp [Sig.recompute, show ¬ (a < s ∧ a < c.val) by omega, hX]
  obtain ⟨F, dFam, hF⟩ := Decode.pi_eval
    (υ := 𝓤 (Δ c).level) (υ' := 𝓤 (Δ c).level) hadm.good
    (dIR.cumul (Nat.le_succ _)) fun _ _ _ => ⟨_, by simp; exact Decode.univ _⟩
  have rX : Dinf.strictFam a ~ Dinf.strictFam a ∈ₚ PiRel Dinf.appNe _ F := by
    intro d d' rd
    obtain ⟨hd, hd'⟩ := dIR.ne_bot hadm.good rd
    rw [hF d d' _ (Universe (Sig.recompute Δ c V) Δ[c].level) rd (by simp; exact Decode.univ _)]
    refine Universe.rel_iff.mpr ⟨X d, ?_⟩
    simpa [Dinf.strictFam, Dinf.seq_of_ne_bot hd, Dinf.seq_of_ne_bot hd'] using
      Decode.mu hXR le_rfl rd
  have hρ := ((Models.nil _ _ ∅ ∅).cons dFam rX).cons (τ := ⇡ (Δ c).index)
    (by simpa [Sig.indexVal] using dIR) r
  obtain ⟨⟨R, d⟩, -, -⟩ := (ih _ _ _ _ _ (Sig.body_typed hΔ c j) _ hadm).types hρ
  exact ⟨R, Decode.agree agree d⟩

public theorem Sig.Sound.decodes {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) (hV : Δ.StageLike c W V) (hlev : Δ.Levels V)
    (hfin : V.Finite) (hgood : V.Good) (ha : c.val ≤ a) (X : Sig.idx Δ c (Δ.stage c W) →ₚ PER D∞)
    (hX : V a = some ⟨Δ[c].level, Sig.idx Δ c (Δ.stage c W), X⟩) (j : Fin (Δ c).arity) :
    Decodes V (Sig.idx Δ c (Δ.stage c W))
      (Sig.bodyVal Δ c j (Dinf.strictFam a)) (Sig.bodyVal Δ c j (Dinf.strictFam a)) := by
  intro _ _ r
  exact ⟨_, ih.body hΔ hW hc hV hlev hfin hgood ha X hX j r⟩

public theorem Sig.Sound.body_set {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    (j : Fin (Δ c).arity) (Z : Sig.idx Δ c (Δ.stage c W) →ₚ PER D∞) (gZ : GoodFam Z)
    (fresh : W.Fresh c a) (ha : c.val ≤ a) (rd : d ~ d' ∈ₚ Sig.idx Δ c (Δ.stage c W)) :
    ∃ R, ⊨[(Δ.stage c W).set a Δ[c].level _ Z]
      Sig.bodyVal Δ c j (Dinf.strictFam a) d ∼ Sig.bodyVal Δ c j (Dinf.strictFam a) d' ∈[Δ[c].level] R := by
  obtain ⟨sv, lev⟩ := Δ.stageLike_set hW.levels fresh _ Z
  exact ih.body hΔ hW hc sv lev ((hW.finite.stage Δ c).set _ _ _ _)
    (World.Good.set (World.Good.stage hW.good Δ c) gZ _ _) ha Z (by simp [World.set_apply]) j rd

public theorem Sig.Sound.ne_idx {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ)
    (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k) :
    Dinf.ne ~ Dinf.ne ∈ₚ Sig.idx Δ c (Δ.stage c W) :=
  (ih.index_stage hΔ hW hc).ne_mem (World.Good.stage hW.good Δ c)

theorem Sig.fix_extend {Δ : Sig s} {c : Fin s} (hW : Δ.Admissible k W) (hc : c.val < k)
    (d : ⊨[(Δ.stage c W).set c Δ[c].level _ (Sig.fix Δ c (Δ.stage c W))] u ∼ v ∈[Δ[c].level] R) :
    ⊨[W] u ∼ v ∈[Δ[c].level] R := by
  obtain ⟨hle, hag⟩ := Sig.fix_world hW hc
  exact Decode.extend hle hag d

theorem Tm.decode_absent (A : Tm s' m) (habs : A.VarAbsent i)
    (hbdd : BddAbove ({W₁, W₂} : Set World)) (hag : ∀ ℓ < k, World.Agree ℓ W₁ W₂)
    (ag₁ : Env.Agree i ρ₁ σ₁) (ag₂ : Env.Agree i ρ₂ σ₂)
    (h₁ : ⊨[W₁] ⟦ Δ ∣ A ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ ρ₂ ∈[k] R)
    (h₂ : ⊨[W₂] ⟦ Δ ∣ A ⟧ᵈ σ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ σ₂ ∈[k] R') : R = R' := by
  rw [← Tm.eval_varAbsent A habs ag₁, ← Tm.eval_varAbsent A habs ag₂] at h₂
  exact Decode.meet_eq hbdd hag h₁ h₂

theorem Tm.decode_mono (A : Tm s' m) (hbdd : BddAbove ({W₁, W₂} : Set World))
    (hag : ∀ ℓ < k, World.Agree ℓ W₁ W₂)
    (hX : W₁ a₁ = some ⟨l, I, X⟩) (hY : W₂ a₂ = some ⟨l, I, Y⟩)
    (hXY : ∀ d x y, x ~ y ∈ₚ X d → x ~ y ∈ₚ Y d)
    (hρ₁ : ρ₁.get i = Dinf.strictFam a₁) (hσ₁ : σ₁.get i = Dinf.strictFam a₂)
    (ag₁ : Env.Agree i ρ₁ σ₁) (ag₂ : Env.Agree i ρ₂ σ₂)
    (h₁ : ⊨[W₁] ⟦ Δ ∣ A ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ ρ₂ ∈[k] R)
    (h₂ : ⊨[W₂] ⟦ Δ ∣ A ⟧ᵈ σ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ σ₂ ∈[k] R') :
    (A.VarPositive i → ∀ x y, x ~ y ∈ₚ R → x ~ y ∈ₚ R') ∧
    (A.VarNegative i → ∀ x y, x ~ y ∈ₚ R' → x ~ y ∈ₚ R) := by
  induction A generalizing R R' with
  | var x =>
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain rfl := Tm.decode_absent _ (Tm.varAbsent_of_var (.inl hp)) hbdd hag ag₁ ag₂ h₁ h₂
      exact fun _ _ r => r
    · obtain rfl := Tm.decode_absent _ (Tm.varAbsent_of_var (.inr hn)) hbdd hag ag₁ ag₂ h₁ h₂
      exact fun _ _ r => r
  | app f a _ _ =>
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · rcases Tm.app_varPolar (.inl hp) with ⟨rfl, habs, -⟩ | habs
      · have e := Tm.eval_varAbsent (Δ := Δ) a habs ag₁
        simp [hρ₁] at h₁
        simp [hσ₁, ← e] at h₂
        have h₁' := Decode.unseq_left h₁
        have h₂' := Decode.unseq_left h₂
        simp [Dinf.strictFam, Dinf.appNe_lam] at h₁' h₂'
        obtain ⟨_, _, _, _, entry₁, -, -, -, -, rfl⟩ := DecodeAt.mu_left (Decode.unseq_left h₁')
        obtain ⟨_, _, _, _, entry₂, -, -, -, -, rfl⟩ := DecodeAt.mu_left (Decode.unseq_left h₂')
        cases hX.symm.trans entry₁
        cases hY.symm.trans entry₂
        exact hXY _
      · obtain rfl := Tm.decode_absent _ habs hbdd hag ag₁ ag₂ h₁ h₂
        exact fun _ _ r => r
    · rcases Tm.app_varPolar (.inr hn) with ⟨rfl, -, hneg⟩ | habs
      · exact absurd hn hneg
      · obtain rfl := Tm.decode_absent _ habs hbdd hag ag₁ ag₂ h₁ h₂
        exact fun _ _ r => r
  | pi τ υ ihτ ihυ =>
    simp at h₁ h₂
    obtain ⟨A₁, F₁, dom₁, cod₁, rfl⟩ :=
      Decode.pi_inv (Decode.unseq_right (Decode.unseq_right
        (Decode.unseq_left (Decode.unseq_left h₁))))
    obtain ⟨A₂, F₂, dom₂, cod₂, rfl⟩ :=
      Decode.pi_inv (Decode.unseq_right (Decode.unseq_right
        (Decode.unseq_left (Decode.unseq_left h₂))))
    have iτ := ihτ hρ₁ hσ₁ ag₁ ag₂ dom₁ dom₂
    have iυ := fun d d' (r₁ : d ~ d' ∈ₚ A₁) (r₂ : d ~ d' ∈ₚ A₂) =>
      ihυ (by simpa using hρ₁)
        (by simpa using hσ₁) (ag₁.cons d) (ag₂.cons d') (by simpa using cod₁ d d' r₁)
        (by simpa using cod₂ d d' r₂)
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain ⟨nτ, pυ⟩ := Tm.varPolarity_pi_le.mp hp
      intro f g r d d' r₂
      have r₁ := iτ.2 nτ d d' r₂
      exact (iυ d d' r₁ r₂).1 pυ _ _ (r d d' r₁)
    · obtain ⟨pτ, nυ⟩ := Tm.varPolarity_pi_le.mp hn
      intro f g r d d' r₁
      have r₂ := iτ.1 pτ d d' r₁
      exact (iυ d d' r₁ r₂).2 nυ _ _ (r d d' r₂)
  | sigma τ υ ihτ ihυ =>
    simp at h₁ h₂
    obtain ⟨A₁, F₁, dom₁, cod₁, rfl⟩ :=
      Decode.sigma_inv (Decode.unseq_right (Decode.unseq_right
        (Decode.unseq_left (Decode.unseq_left h₁))))
    obtain ⟨A₂, F₂, dom₂, cod₂, rfl⟩ :=
      Decode.sigma_inv (Decode.unseq_right (Decode.unseq_right
        (Decode.unseq_left (Decode.unseq_left h₂))))
    have iτ := ihτ hρ₁ hσ₁ ag₁ ag₂ dom₁ dom₂
    have iυ := fun d d' (r₁ : d ~ d' ∈ₚ A₁) (r₂ : d ~ d' ∈ₚ A₂) =>
      ihυ (by simpa using hρ₁)
        (by simpa using hσ₁) (ag₁.cons d) (ag₂.cons d') (by simpa using cod₁ d d' r₁)
        (by simpa using cod₂ d d' r₂)
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain ⟨pτ, pυ⟩ := Tm.varPolarity_sigma_le.mp hp
      intro p q ⟨r₁, r⟩
      have r₂ := iτ.1 pτ _ _ r₁
      exact ⟨r₂, (iυ _ _ r₁ r₂).1 pυ _ _ r⟩
    · obtain ⟨nτ, nυ⟩ := Tm.varPolarity_sigma_le.mp hn
      intro p q ⟨r₂, r⟩
      have r₁ := iτ.2 nτ _ _ r₂
      exact ⟨r₁, (iυ _ _ r₁ r₂).2 nυ _ _ r⟩
  | lam =>
    simp at h₁
    exact (Decode.not_lam (Decode.unseq_left (Decode.unseq_left h₁))).elim
  | pair =>
    simp at h₁
    exact (Decode.not_pair (Decode.unseq_left (Decode.unseq_left (Decode.unseq_left h₁)))).elim
  | top | star | u =>
    obtain rfl := Tm.decode_absent _ (by simp [Tm.VarAbsent]) hbdd hag ag₁ ag₂ h₁ h₂
    exact ⟨fun _ _ _ r => r, fun _ _ _ r => r⟩
  | fst | snd | id | «refl» | j | topElim | mu | ctor | elim =>
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain rfl := Tm.decode_absent _ (Tm.varAbsent_of_rigid rfl (.inl hp)) hbdd hag ag₁ ag₂ h₁ h₂
      exact fun _ _ r => r
    · obtain rfl := Tm.decode_absent _ (Tm.varAbsent_of_rigid rfl (.inr hn)) hbdd hag ag₁ ag₂ h₁ h₂
      exact fun _ _ r => r

theorem Tm.decode_mono_set (A : Tm s' 2) {S : World} {X Y : I →ₚ PER D∞} (ha : S a = none)
    (hb : S b = none) (hab : a ≠ b) (hXY : ∀ d x y, x ~ y ∈ₚ X d → x ~ y ∈ₚ Y d)
    (pos : A.VarPositive 1)
    (h₁ : ⊨[S.set a l I X] ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.strictFam a ∷ i₁)
      ∼ ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.strictFam a ∷ i₂) ∈[l] R)
    (h₂ : ⊨[S.set b l I Y] ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.strictFam b ∷ i₁)
      ∼ ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.strictFam b ∷ i₂) ∈[l] R')
    (r : x ~ y ∈ₚ R) : x ~ y ∈ₚ R' := by
  refine (Tm.decode_mono (l := l) _ ?_ ?_ ?_ ?_ hXY rfl rfl ?_ ?_ h₁ h₂).1 pos _ _ r
  · exact World.bddAbove_set ha hb hab I I X Y
  · exact fun _ hℓ => (World.upTo_set ha hℓ I X).trans (World.upTo_set hb hℓ I Y).symm
  all_goals simp [World.set_apply]

theorem Sig.body_mono {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) {X Y : Sig.idx Δ c (Δ.stage c W) →ₚ PER D∞}
    (gX : GoodFam X) (gY : GoodFam Y)
    (hXY : ∀ d x y, x ~ y ∈ₚ X d → x ~ y ∈ₚ Y d) (j : Fin (Δ c).arity)
    (r : i ~ i' ∈ₚ Sig.idx Δ c (Δ.stage c W))
    (m : u ~ u' ∈ₚ Decode.per ((Δ.stage c W).set c Δ[c].level _ X)
      (Sig.bodyVal Δ c j (Dinf.strictFam c) i) (Sig.bodyVal Δ c j (Dinf.strictFam c) i')) :
    u ~ u' ∈ₚ Decode.per ((Δ.stage c W).set c Δ[c].level _ Y)
      (Sig.bodyVal Δ c j (Dinf.strictFam c) i) (Sig.bodyVal Δ c j (Dinf.strictFam c) i') := by
  have := c.isLt
  obtain ⟨a, hs, ha⟩ := hW.finite.fresh s
  have f₀ : W.Fresh c c.val := .inl rfl
  have f₁ : W.Fresh c a := .inr ⟨hs, ha⟩
  have hne : c.val ≠ a := by omega
  have pos := Sig.body_varPositive hΔ c j
  obtain ⟨R₁, d₁⟩ := ih.body_set hΔ hW hc j X gX f₀ le_rfl r
  obtain ⟨R₂, d₂⟩ := ih.body_set hΔ hW hc j Y gY f₁ (by omega) r
  obtain ⟨R₃, d₃⟩ := ih.body_set hΔ hW hc j Y gY f₀ le_rfl r
  rw [Decode.per_eq d₁] at m
  rw [Decode.per_eq d₃]
  refine Tm.decode_mono_set _ (Δ.stage_none f₁) (Δ.stage_none f₀) hne.symm (fun _ _ _ r => r) pos
    d₂ d₃ ?_
  exact Tm.decode_mono_set _ (Δ.stage_none f₀) (Δ.stage_none f₁) hne hXY pos d₁ d₂ m

public theorem Sig.read_mono {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) {X Y : Sig.idx Δ c (Δ.stage c W) →ₚ PER D∞}
    (gX : GoodFam X) (gY : GoodFam Y) (hXY : ∀ d x y, x ~ y ∈ₚ X d → x ~ y ∈ₚ Y d) (i x y : D∞)
    (h : Sig.read Δ c (Δ.stage c W) X i x y) : Sig.read Δ c (Δ.stage c W) Y i x y := by
  obtain ⟨i', j, u, u', r, rfl, rfl, m⟩ := h
  exact ⟨i', j, u, u', r, rfl, rfl, Sig.body_mono hΔ ih hW hc gX gY hXY j r m⟩

public theorem Sig.fix_closed {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) :
    Sig.Closed Δ c (Δ.stage c W) (Sig.fix Δ c (Δ.stage c W)) := by
  intro i x y h X hX
  exact hX.2 i x y (Sig.read_mono hΔ ih hW hc (Sig.fix_good Δ c _) hX.1
    (fun d _ _ r => Sig.fix_le Δ c _ hX.1 hX.2 d r) i x y h)

public theorem Sig.fix_intro {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) (j : Fin (Δ c).arity)
    (r : i ~ i' ∈ₚ Sig.idx Δ c (Δ.stage c W))
    (h : ⊨[W] Sig.bodyVal Δ c j (Dinf.strictFam c) i ∼ Sig.bodyVal Δ c j (Dinf.strictFam c) i' ∈[K] R)
    (x : u ~ u' ∈ₚ R) :
    Dinf.inj c j u ~ Dinf.inj c j u' ∈ₚ (Sig.fix Δ c (Δ.stage c W)) i := by
  obtain ⟨R', d⟩ := ih.body_set hΔ hW hc j _ (Sig.fix_good Δ c _) (.inl rfl) le_rfl r
  obtain rfl := Decode.left_eq h (Sig.fix_extend hW hc d)
  refine Sig.fix_closed hΔ ih hW hc i _ _ ⟨i', j, u, u', r, rfl, rfl, ?_⟩
  rw [Decode.per_eq d]
  exact x

public theorem Sig.read_fix {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) {X : Sig.idx Δ c (Δ.stage c W) →ₚ PER D∞}
    (gX : GoodFam X) (hX : ∀ d x y, x ~ y ∈ₚ X d → x ~ y ∈ₚ (Sig.fix Δ c (Δ.stage c W)) d)
    (j : Fin (Δ c).arity)
    (r : i ~ i' ∈ₚ Sig.idx Δ c (Δ.stage c W)) (r' : i ~ i'' ∈ₚ Sig.idx Δ c (Δ.stage c W))
    (r₀ : i₀ ~ i'' ∈ₚ Sig.idx Δ c (Δ.stage c W))
    (m : u ~ u' ∈ₚ Decode.per ((Δ.stage c W).set c Δ[c].level _ X)
      (Sig.bodyVal Δ c j (Dinf.strictFam c) i) (Sig.bodyVal Δ c j (Dinf.strictFam c) i')) :
    ∃ RB,
      (⊨[W] Sig.bodyVal Δ c j (Dinf.strictFam c) i₀ ∼ Sig.bodyVal Δ c j (Dinf.strictFam c) i''
        ∈[Δ[c].level] RB) ∧
      u ~ u' ∈ₚ RB := by
  have := c.isLt
  have hfin := (hW.finite.stage Δ c).set c Δ[c].level _ (Sig.fix Δ c (Δ.stage c W))
  have hgood := World.Good.set (World.Good.stage hW.good Δ c) (Sig.fix_good Δ c (Δ.stage c W)) c Δ[c].level
  obtain ⟨sv, lev⟩ := Δ.stageLike_set hW.levels (.inl rfl : W.Fresh c c) _ (Sig.fix Δ c (Δ.stage c W))
  have e : (Δ.stage c W).set c Δ[c].level _ (Sig.fix Δ c (Δ.stage c W)) c =
      some ⟨Δ[c].level, _, Sig.fix Δ c (Δ.stage c W)⟩ := by
    simp [World.set_apply]
  have mFix := Sig.body_mono hΔ ih hW hc gX (Sig.fix_good Δ c _) hX j r m
  obtain ⟨_, _, d₁⟩ := ih.decodes hΔ hW hc sv lev hfin hgood le_rfl _ e j _ _ r
  obtain ⟨_, _, d₂⟩ := ih.decodes hΔ hW hc sv lev hfin hgood le_rfl _ e j _ _ r'
  obtain ⟨RB, dB⟩ := ih.body hΔ hW hc sv lev hfin hgood le_rfl _ e j r₀
  rw [Decode.per_left d₁ d₂, Decode.per_right d₂ dB, Decode.per_eq dB] at mFix
  exact ⟨RB, Sig.fix_extend hW hc dB, mFix⟩

@[expose]
public noncomputable def Sig.methodsVal (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (P : Tm k (n + 2))
    (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (ρ : ValEnv n) : D∞ :=
  Dinf.methodsTest _ ⟦ Δ ∣ P ⟧ᵈ (fun j => ⟦ Δ ∣ e j ⟧ᵈ) ρ

@[expose]
public noncomputable def Sig.recVal (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (P : Tm k (n + 2))
    (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (ρ : ValEnv n) : D∞ →ₛ D∞ →ₛ D∞ :=
  Dinf.elimFix _ ((Δ : ActionEnv k) c (Δ.prefix hk)[c].arity) ⟦ Δ ∣ P ⟧ᵈ (fun j => ⟦ Δ ∣ e j ⟧ᵈ) ρ

@[expose]
public noncomputable def Sig.motiveFn (Δ : Sig s) (P : Tm k (n + 2)) (ρ : ValEnv n) :
    D∞ →ₛ D∞ →ₛ D∞ :=
  ƛₛ i x ↦ ⟦ Δ ∣ P ⟧ᵈ (ρ ∷ i ∷ x)

@[expose]
public noncomputable def Sig.motiveCall (Δ : Sig s) (c : Fin s) (P : Tm k (n + 2)) (ρ : ValEnv n) :
    D∞ →ₛ D∞ →ₛ D∞ :=
  Dinf.callNe (Dinf.motiveVal c (Sig.indexVal Δ c) (Sig.motiveFn Δ P ρ))

@[expose]
public noncomputable def Sig.recFn (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (P : Tm k (n + 2))
    (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (ρ : ValEnv n) : D∞ →ₛ D∞ →ₛ D∞ :=
  Dinf.callNe (Sig.indexVal Δ (Fin.castLE hk c) ⨾
    Dinf.elimFun (Sig.methodsVal Δ hk c P e ρ) (Sig.recVal Δ hk c P e ρ))

public theorem Sig.recFn_apply (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (ρ : ValEnv n) (d x : D∞) :
    Sig.recFn Δ hk c P e ρ d x = Sig.indexVal Δ (Fin.castLE hk c) ⨾ Sig.methodsVal Δ hk c P e ρ ⨾
      d ⨾ x ⨾ Sig.recVal Δ hk c P e ρ d x := by
  rw [Sig.recFn, Dinf.callNe_seq, Dinf.callNe_elimFun]

public theorem Sig.recVal_fix (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (ρ : ValEnv n)
    (j : Fin (Δ.prefix hk)[c].arity) {c' : Nat} (d v : D∞) :
    Sig.recVal Δ hk c P e ρ d (Dinf.inj c' j v) = ⟦ Δ ∣ e j ⟧ᵈ (ρ ∷ d ∷
      ⟦ Δ ∣ (Δ (Fin.castLE hk c)).body j ∣ 1 ⟧⁺ (Sig.motiveCall Δ (Fin.castLE hk c) P ρ)
        (∅ ∷ (Sig.indexVal Δ (Fin.castLE hk c) ⨾ Dinf.strictFam c) ∷ d)
        (∅ ∷ Dinf.totalVal c (Sig.indexVal Δ (Fin.castLE hk c)) (Sig.motiveFn Δ P ρ) ∷ d)
        (Sig.recFn Δ hk c P e ρ) v) := by
  rw [Sig.recVal, Dinf.elimFix_eq, Dinf.dispatchNe_inj]
  simp [Sig.actions_sem]
  rfl

public theorem Sig.recVal_ne (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (ρ : ValEnv n) (d : D∞) :
    Sig.recVal Δ hk c P e ρ d Dinf.ne = Dinf.ne := by
  rw [Sig.recVal, Dinf.elimFix_eq, Dinf.dispatchNe_ne]

public theorem Sig.eval_elim (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (ix t : Tm k n) (ρ : ValEnv n) :
    ⟦ Δ ∣ Tm.elim c (Δ.prefix hk)[c].arity P e ix t ⟧ᵈ ρ
      = Sig.methodsVal Δ hk c P e ρ ⨾ ⟦ Δ ∣ ix ⟧ᵈ ρ ⨾ Sig.recVal Δ hk c P e ρ (⟦ Δ ∣ ix ⟧ᵈ ρ) (⟦ Δ ∣ t ⟧ᵈ ρ) :=
  rfl

theorem Sig.body_embed_map (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (j : Fin (Δ.prefix hk)[c].arity)
    (θ θ' : Subst 2 n k) (C r u : Tm k n) (ρ : ValEnv n) :
    ⟦ Δ ∣ ((Δ.prefix hk)[c].body j : Tm k 2).map 1 θ θ' C r u ⟧ᵈ ρ
      = ⟦ Δ ∣ (Δ (Fin.castLE hk c)).body j ∣ 1 ⟧⁺ (Dinf.callNe (⟦ Δ ∣ C ⟧ᵈ ρ)) (θ.eval Δ ρ)
          (θ'.eval Δ ρ) (Dinf.callNe (⟦ Δ ∣ r ⟧ᵈ ρ)) (⟦ Δ ∣ u ⟧ᵈ ρ) ∧
      ⟦ Δ ∣ ((Δ.prefix hk)[c].body j : Tm k 2).comap 1 θ θ' C r u ⟧ᵈ ρ
      = ⟦ Δ ∣ (Δ (Fin.castLE hk c)).body j ∣ 1 ⟧⁻ (Dinf.callNe (⟦ Δ ∣ C ⟧ᵈ ρ)) (θ.eval Δ ρ)
          (θ'.eval Δ ρ) (Dinf.callNe (⟦ Δ ∣ r ⟧ᵈ ρ)) (⟦ Δ ∣ u ⟧ᵈ ρ) := by
  rw [Sig.decl_body_zero, (Tm.eval_map _ _ _ _ _ _).1, (Tm.eval_map _ _ _ _ _ _).2]
  exact Tm.mapDen_embed (Nat.le_of_lt c.isLt) (fun _ => rfl) ..

theorem Sig.eval_pair (Δ : Sig s) (X ix : Tm k n) (ρ : ValEnv n) :
    (Subst.pair X ix).eval Δ ρ = ∅ ∷ ⟦ Δ ∣ X ⟧ᵈ ρ ∷ ⟦ Δ ∣ ix ⟧ᵈ ρ :=
  Env.ext fun x => by
    match x with
    | 0 => rfl
    | 1 => rfl

public theorem Sig.eval_total (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (P : Tm k (n + 2)) (ρ : ValEnv n) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ ρ
      = Dinf.totalVal c (Sig.indexVal Δ (Fin.castLE hk c)) (Sig.motiveFn Δ P ρ) := by
  rw [Decl.eval_total, Sig.eval_indexTy]
  rfl

public theorem Sig.eval_motive (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (P : Tm k (n + 2))
    (ρ : ValEnv n) :
    Dinf.callNe (⟦ Δ ∣ (Δ.prefix hk)[c].motive P ⟧ᵈ ρ) = Sig.motiveCall Δ (Fin.castLE hk c) P ρ := by
  rw [Decl.eval_motive, Sig.eval_indexTy]
  rfl

public theorem Sig.eval_up (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity) (e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2))
    (ix u : Tm k n) (ρ : ValEnv n) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].up j P e ix u ⟧ᵈ ρ = ⟦ Δ ∣ (Δ (Fin.castLE hk c)).body j ∣ 1 ⟧⁺
      (Sig.motiveCall Δ (Fin.castLE hk c) P ρ)
      (∅ ∷ (Sig.indexVal Δ (Fin.castLE hk c) ⨾ Dinf.strictFam c) ∷ ⟦ Δ ∣ ix ⟧ᵈ ρ)
      (∅ ∷ Dinf.totalVal c (Sig.indexVal Δ (Fin.castLE hk c)) (Sig.motiveFn Δ P ρ) ∷ ⟦ Δ ∣ ix ⟧ᵈ ρ)
      (Sig.recFn Δ hk c P e ρ) (⟦ Δ ∣ u ⟧ᵈ ρ) := by
  rw [Decl.up, (Sig.body_embed_map ..).1, Sig.eval_pair, Sig.eval_pair, Sig.eval_family,
    Sig.eval_total, Sig.eval_motive, Decl.eval_recursor, Sig.eval_indexTy]
  rfl

public theorem Sig.eval_down (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity) (ix u : Tm k n) (ρ : ValEnv n) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].down j P ix u ⟧ᵈ ρ = ⟦ Δ ∣ (Δ (Fin.castLE hk c)).body j ∣ 1 ⟧⁻
      (Sig.motiveCall Δ (Fin.castLE hk c) P ρ)
      (∅ ∷ (Sig.indexVal Δ (Fin.castLE hk c) ⨾ Dinf.strictFam c) ∷ ⟦ Δ ∣ ix ⟧ᵈ ρ)
      (∅ ∷ Dinf.totalVal c (Sig.indexVal Δ (Fin.castLE hk c)) (Sig.motiveFn Δ P ρ) ∷ ⟦ Δ ∣ ix ⟧ᵈ ρ)
      (Dinf.callNe Dinf.star) (⟦ Δ ∣ u ⟧ᵈ ρ) := by
  rw [Decl.down, (Sig.body_embed_map ..).2, Sig.eval_pair, Sig.eval_pair, Sig.eval_family,
    Sig.eval_total, Sig.eval_motive]
  rfl

public theorem Sig.eval_methodTy (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix hk)[c].arity) (P : Tm k (n + 2)) (ρ : ValEnv n) (d v : D∞) :
    ⟦ Δ ∣ (Δ.prefix hk)[c].methodTy j P ⟧ᵈ (ρ ∷ d ∷ v) = ⟦ Δ ∣ P ⟧ᵈ (ρ ∷ d ∷ (d ⨾
      ⟦ Δ ∣ (Δ (Fin.castLE hk c)).body j ∣ 1 ⟧⁻ (Sig.motiveCall Δ (Fin.castLE hk c) P ρ)
          (∅ ∷ (Sig.indexVal Δ (Fin.castLE hk c) ⨾ Dinf.strictFam c) ∷ d)
          (∅ ∷ Dinf.totalVal c (Sig.indexVal Δ (Fin.castLE hk c)) (Sig.motiveFn Δ P ρ) ∷ d)
          (Dinf.callNe Dinf.star) v ⨾
        Dinf.inj c j (⟦ Δ ∣ (Δ (Fin.castLE hk c)).body j ∣ 1 ⟧⁻
          (Sig.motiveCall Δ (Fin.castLE hk c) P ρ) (∅ ∷ (Sig.indexVal Δ (Fin.castLE hk c) ⨾ Dinf.strictFam c) ∷ d)
          (∅ ∷ Dinf.totalVal c (Sig.indexVal Δ (Fin.castLE hk c)) (Sig.motiveFn Δ P ρ) ∷ d)
          (Dinf.callNe Dinf.star) v))) := by
  rw [Sig.eval_methodTy_ctor]
  simp [Sig.eval_down]
  congr 4 <;> simp [Sig.motiveCall, Sig.motiveFn, Tm.eval_weakenUnder2]

end Normalization
