module

public import PositiveTT.Model.Normalization.Candidates
public import PositiveTT.Model.Normalization.Eval
import PositiveTT.OperationalSemantics.ReductionProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Syntax.SignatureProperties

namespace Normalization

open Normalization

noncomputable section

@[expose]
public def CandSubst (Δ : Sig s) (σ : Subst n m s) (ρ : ValEnv n) : Prop :=
  ∀ i, Δ ⊢ σ i ⊩ ρ.get i

theorem CandSubst.nil {Δ : Sig s} : CandSubst Δ (Subst.nil : Subst 0 m s) ∅ :=
  fun i => i.elim0

theorem CandSubst.extend (hσ : CandSubst Δ σ ρ) (ha : Δ ⊢ a ⊩ d) :
    CandSubst Δ (σ.extend a) (ρ ∷ d) := by
  intro i
  induction i using Fin.cases with
  | zero => simpa using ha
  | succ i => simpa using hσ i

theorem SN.elim_ne {Δ : Sig s} {c : Fin s} {P : Tm s (n + 2)} {e : Fin a → Tm s (n + 2)}
    (hP : SN Δ P) (he : ∀ κ, SN Δ (e κ)) (hx : SN Δ x) : SN Δ (Tm.elim c a P e x Tm.ne) := by
  have hacc := FamilyStep.acc he
  clear he
  induction hP generalizing e x with
  | intro P _ ihP =>
    induction hacc generalizing x with
    | intro e hacc₁ ihe =>
      induction hx with
      | intro x hx₁ ihx =>
        refine SN.intro fun t' hs => ?_
        cases hs with
        | elimMotive h => exact ihP _ h (Acc.intro x hx₁) (Acc.intro e hacc₁)
        | elimMethod κ h => exact ihe _ ⟨κ, _, h, rfl⟩ (Acc.intro x hx₁)
        | elimIndex h => exact ihx _ h
        | elimTarget h => exact absurd h (Tm.ne_stuck _)

theorem Cand.recursor {Δ : Sig s} {c : Fin s} {P : Tm s (m + 2)} {e : Fin a → Tm s (m + 2)}
    {τ : Tm s m} {I M : D∞} {g : D∞ →ₛ D∞ →ₛ D∞} (hτ : Δ ⊢ τ ⊩ I) (hM : M ≠ ⊥) (hP : SN Δ P)
    (he : ∀ κ, SN Δ (e κ))
    (hg : ∀ x y X Y, Δ ⊢ x ⊩ X → Δ ⊢ y ⊩ Y → Δ ⊢ Tm.elim c a P e x y ⊩ M ⨾ X ⨾ g X Y) :
    Δ ⊢ ƛ τ (ƛ (μ c # 0) (Tm.elim c a P.weakenUnder2 (fun k => (e k).weakenUnder2) # 1 # 0))
      ⊩ I ⨾ Dinf.elimFun M g := by
  by_cases hI : I = ⊥
  · simpa [hI] using Cand.bot
  rw [Dinf.seq_of_ne_bot hI]
  have hsn : ∀ x, SN Δ x →
      SN Δ ((Tm.elim c a P.weakenUnder2 (fun k => (e k).weakenUnder2) # 1 # 0).subst
        (Subst.single x).lift) :=
    fun x hx => SN.of_subst
      (by rw [← Tm.subst1, Tm.recursor_body]; exact SN.elim_ne hP he hx)
  simp [Dinf.elimFun, Dinf.seq_of_ne_bot hM]
  refine Cand.lam_of_sn (hτ.sn hI) (SN.lam (SN.mu (SN.of_stuck nofun))
    (SN.of_subst (hsn _ (SN.of_stuck Tm.ne_stuck)))) fun x X hx => ?_
  simp
  by_cases hX : X = ⊥
  · simpa [hX] using Cand.bot
  rw [Dinf.seq_of_ne_bot hX]
  show Δ ⊢ ƛ (μ c x) ((Tm.elim c a P.weakenUnder2 (fun k => (e k).weakenUnder2) # 1 # 0).subst
    (Subst.single x).lift) ⊩ _
  refine Cand.lam_of_sn (SN.mu (hx.sn hX)) (hsn x (hx.sn hX)) fun y Y hy => ?_
  rw [Tm.recursor_body]
  simpa [Dinf.seq_of_ne_bot hM, Dinf.seq_of_ne_bot hX] using hg x y X Y hx hy

@[expose]
public def CandMotive (Δ : Sig s) (Pm : ValEnv (n + 2) →ₛ D∞) (ρ : ValEnv n) (P : Tm s (m + 2)) :
    Prop :=
  ∀ x y X Y, Δ ⊢ x ⊩ X → Δ ⊢ y ⊩ Y → Δ ⊢ P [/ x , y ] ⊩ Pm (ρ ∷ X ∷ Y)

theorem CandMotive.step (hP : CandMotive Δ Pm ρ P) (hs : Δ ⊢ P ⟶ P') : CandMotive Δ Pm ρ P' :=
  fun x y X Y hx hy => (hP x y X Y hx hy).steps (hs.subst _).steps

theorem Cand.fam {Δ : Sig s} (c : Fin s) {τ : Tm s m} (hτ : Δ ⊢ τ ⊩ I) :
    Δ ⊢ (ƛ τ (μ c # 0) : Tm s m) ⊩ I ⨾ Dinf.strictFam c := by
  have h := Cand.lam (Δ := Δ) (b := (μ c # 0 : Tm s (m + 1))) (g := ƛₛ d ↦ d ⨾ Dinf.mu c d) hτ
    fun a d ha => by simpa [Tm.subst1] using Cand.mu ha
  simpa [Dinf.strictFam] using h

theorem Cand.total {Δ : Sig s} (c : Fin s) {τ : Tm s m} {P : Tm s (m + 2)} {pm : D∞ →ₛ D∞ →ₛ D∞}
    (hτ : Δ ⊢ τ ⊩ I) (hP : ∀ x y X Y, Δ ⊢ x ⊩ X → Δ ⊢ y ⊩ Y → Δ ⊢ P [/ x , y ] ⊩ pm X Y) :
    Δ ⊢ (ƛ τ (Σ̶ (μ c # 0) P) : Tm s m) ⊩ Dinf.totalVal c I pm := by
  refine Cand.lam (g := Dinf.sigmaAt c pm) hτ fun x X hx => ?_
  have h := Cand.sigma (F := pm X) (Cand.mu (c := c) hx) fun y Y hy => by
    rw [Tm.subst_lift_subst1]
    simpa [Tm.subst2] using hP x y X Y hx hy
  simpa [Tm.subst1, Subst.single, Dinf.sigmaAt, Dinf.seq_assoc] using h

theorem Cand.motive {Δ : Sig s} (c : Fin s) {τ : Tm s m} {P : Tm s (m + 2)} {pm : D∞ →ₛ D∞ →ₛ D∞}
    (hτ : Δ ⊢ τ ⊩ I) (hP : ∀ x y X Y, Δ ⊢ x ⊩ X → Δ ⊢ y ⊩ Y → Δ ⊢ P [/ x , y ] ⊩ pm X Y) :
    Δ ⊢ (ƛ τ (ƛ (μ c # 0) P) : Tm s m) ⊩ Dinf.motiveVal c I pm := by
  refine Cand.lam (g := Dinf.motiveAt c pm) hτ fun x X hx => ?_
  have h := Cand.lam (g := pm X) (Cand.mu (c := c) hx) fun y Y hy => by
    rw [Tm.subst_lift_subst1]
    simpa [Tm.subst2] using hP x y X Y hx hy
  simpa [Tm.subst1, Subst.single, Dinf.motiveAt, Dinf.seq_assoc] using h

@[expose]
public def CandMethods (Δ : Sig s) (E : Fin a → ValEnv (n + 2) →ₛ D∞) (ρ : ValEnv n)
    (e : Fin a → Tm s (m + 2)) : Prop :=
  ∀ κ, SN Δ (e κ) ∧ ∀ x y X Y, Δ ⊢ x ⊩ X → Δ ⊢ y ⊩ Y → Δ ⊢ e κ [/ x , y ] ⊩ E κ (ρ ∷ X ∷ Y)

theorem CandMethods.step (he : CandMethods Δ E ρ e) (hs : FamilyStep Δ e' e) :
    CandMethods Δ E ρ e' := by
  obtain ⟨κ, u, hs, rfl⟩ := hs
  intro κ'
  by_cases h : κ' = κ
  · subst h
    simp
    exact ⟨(he κ').1.step hs, fun x y X Y hx hy =>
      ((he κ').2 x y X Y hx hy).steps (hs.subst _).steps⟩
  · simpa [Function.update_of_ne h] using he κ'

theorem Cand.elim {Δ : Sig s} {c : Fin s}
    {U : Fin a → (D∞ →ₛ D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞ →ₛ D∞ →ₛ D∞}
    {Pm : ValEnv (n + 2) →ₛ D∞} {E : Fin a → ValEnv (n + 2) →ₛ D∞} {ρ : ValEnv n}
    {τ : Tm s m} {Iv : D∞} (hτ : Δ ⊢ τ ⊩ Iv)
    (hU : ∀ κ (P : Tm s (m + 2)) (e : Fin a → Tm s (m + 2)) (j u : Tm s m) (I R V : D∞),
      CandMotive Δ Pm ρ P → Δ ⊢ j ⊩ I →
      Δ ⊢ ƛ τ (ƛ (μ c # 0) (Tm.elim c a P.weakenUnder2 (fun k => (e k).weakenUnder2) # 1 # 0))
        ⊩ Iv ⨾ R →
      Δ ⊢ u ⊩ V → Δ ⊢ Δ.elimArg c a κ P e j u ⊩ U κ (ƛₛ i' x' ↦ Pm (ρ ∷ i' ∷ x')) I R V)
    {P : Tm s (m + 2)} {e : Fin a → Tm s (m + 2)} {j t : Tm s m} {I T : D∞} (hP : SN Δ P)
    (hPc : CandMotive Δ Pm ρ P) (he : CandMethods Δ E ρ e) (hj : Δ ⊢ j ⊩ I) (ht : Δ ⊢ t ⊩ T) :
    Δ ⊢ Tm.elim c a P e j t ⊩ Dinf.methodsTest a Pm E ρ ⨾ I ⨾ Dinf.elimFix a U Pm E ρ I T := by
  generalize hMd : Dinf.methodsTest a Pm E ρ = M
  by_cases hM : M = ⊥
  · simpa [hM] using Cand.bot
  obtain ⟨Φ, hfix, hΦ⟩ : ∃ Φ : (D∞ →ₛ D∞ →ₛ D∞) →ₛ (D∞ →ₛ D∞ →ₛ D∞),
      Dinf.elimFix a U Pm E ρ = ScottContinuous.lfp Φ ∧ ∀ g i x, Φ g i x =
        Dinf.dispatchNe a (fun k => ƛₛ v ↦
          E k (ρ ∷ i ∷ U k (ƛₛ i' x' ↦ Pm (ρ ∷ i' ∷ x')) i (Dinf.elimFun M g) v)) x :=
    ⟨_, rfl, fun _ _ _ => by subst hMd; rfl⟩
  have step : ∀ g : D∞ →ₛ D∞ →ₛ D∞, (∀ (P : Tm s (m + 2)), SN Δ P → CandMotive Δ Pm ρ P →
      ∀ (e : Fin a → Tm s (m + 2)), CandMethods Δ E ρ e →
      ∀ (j t : Tm s m) (I T : D∞), Δ ⊢ j ⊩ I → Δ ⊢ t ⊩ T →
        Δ ⊢ Tm.elim c a P e j t ⊩ M ⨾ I ⨾ g I T) →
      ∀ (P : Tm s (m + 2)), SN Δ P → CandMotive Δ Pm ρ P →
      ∀ (e : Fin a → Tm s (m + 2)), CandMethods Δ E ρ e → ∀ (j t : Tm s m) (I T : D∞),
        Δ ⊢ j ⊩ I → Δ ⊢ t ⊩ T → Δ ⊢ Tm.elim c a P e j t ⊩ M ⨾ I ⨾ Φ g I T := by
    intro g hg P hP hPc e he j t I T hj ht
    by_cases hv : M ⨾ I ⨾ Φ g I T = ⊥
    · exact hv ▸ Cand.bot
    obtain ⟨hI, hv⟩ := Dinf.seq_ne_bot (Dinf.seq_ne_bot hv).2
    have hT : T ≠ ⊥ := fun h => hv (by simp [hΦ, h])
    induction hP generalizing e j t with
    | intro P hP₁ ihP =>
      have hacc := FamilyStep.acc fun κ => (he κ).1
      induction hacc generalizing j t with
      | intro e _ ihe =>
        refine SN.induction₂
          (P := fun j t => Δ ⊢ j ⊩ I → Δ ⊢ t ⊩ T → Δ ⊢ Tm.elim c a P e j t ⊩ M ⨾ I ⨾ Φ g I T)
          ?_ (hj.sn hI) (ht.sn hT) hj ht
        intro j t _ _ ihj iht hj ht
        refine Cand.expand nofun fun t' hs => ?_
        cases hs with
        | @elimCtor _ _ _ c₂ _ κ P e j u =>
          obtain ⟨tag, hu⟩ := Cand.ctor_inv ht hT
          have hd : Φ g I T = E κ (ρ ∷ I ∷ U κ (ƛₛ i' x' ↦ Pm (ρ ∷ i' ∷ x')) I (Dinf.elimFun M g)
              (Dinf.projV (.inj c₂ κ) ⟨0, Nat.one_pos⟩ T)) := by
            rw [hΦ, Dinf.dispatchNe_apply, Dinf.guard_of_tagOf tag nofun]
            simp [Dinf.dispatch, tag]
          rw [hd]
          refine Cand.seq (Cand.seq ?_ _) _
          refine (he κ).2 _ _ _ _ hj (hU κ P e j u _ _ _ hPc hj ?_ hu)
          exact Cand.recursor hτ hM (Acc.intro P hP₁) (fun κ => (he κ).1)
            fun x y X Y hx hy => hg P (Acc.intro P hP₁) hPc e he x y X Y hx hy
        | elimMotive h => exact ihP _ h (hPc.step h) e he j t hj ht
        | elimMethod κ h => exact ihe _ ⟨κ, _, h, rfl⟩ (he.step ⟨κ, _, h, rfl⟩) _ _ hj ht
        | elimIndex h => exact ihj _ h (hj.steps h.steps) ht
        | elimTarget h => exact iht _ h hj (ht.steps h.steps)
  have iter : ∀ (k : Nat) (P : Tm s (m + 2)), SN Δ P → CandMotive Δ Pm ρ P →
      ∀ (e : Fin a → Tm s (m + 2)), CandMethods Δ E ρ e →
      ∀ (j t : Tm s m) (I T : D∞), Δ ⊢ j ⊩ I → Δ ⊢ t ⊩ T →
        Δ ⊢ Tm.elim c a P e j t ⊩ M ⨾ I ⨾ ((⇑Φ)^[k] ⊥) I T := by
    intro k
    induction k with
    | zero =>
      intro _ _ _ _ _ _ _ I T _ _
      have hb : (⊥ : D∞ →ₛ D∞ →ₛ D∞) I T = ⊥ := le_bot_iff.mp
        ((bot_le : (⊥ : D∞ →ₛ D∞ →ₛ D∞) ≤ ⟨fun _ => ⊥, ScottContinuous.const_fun ⊥⟩) I T)
      rw [Function.iterate_zero_apply, hb, Dinf.seq_bot_right, Dinf.seq_bot_right]
      exact Cand.bot
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact step _ ih
  have hmono : Monotone fun k => (⇑Φ)^[k] ⊥ := by
    apply monotone_nat_of_le_succ
    intro k
    induction k with
    | zero => exact bot_le
    | succ k ih => simpa [Function.iterate_succ_apply'] using Φ.monotone ih
  have hdir := directedOn_range_of_monotone hmono
  have hcont : ScottContinuous fun g : D∞ →ₛ D∞ →ₛ D∞ => M ⨾ I ⨾ g I T := by fun_prop
  have hlfp : IsLUB (Set.range fun k => (⇑Φ)^[k] ⊥) (ScottContinuous.lfp Φ) := by
    simpa [ScottContinuous.lfp] using hdir.isLUB_sSup
  have hlub := hcont (Set.range_nonempty _) hdir hlfp
  rw [← Set.range_comp] at hlub
  rw [hfix]
  exact Cand.of_isLUB (directedOn_range_of_monotone (hcont.monotone.comp hmono)) hlub
    (by rintro _ ⟨k, rfl⟩; exact iter k P hP hPc e he j t I T hj ht)

public theorem Sig.up_eq (Δ : Sig s) (c : Fin s) (κ : Fin Δ[c].arity) (P : Tm s (m + 2))
    (e : Fin Δ[c].arity → Tm s (m + 2)) (j u : Tm s m) :
    Δ[c].up κ P e j u = (((Δ c).actionTm κ).embed (Nat.le_of_lt c.isLt)).subst
      ((((((Subst.nil.extend Δ[c].family).extend (Δ[c].total P)).extend (Δ[c].motive P)).extend
        j).extend (Δ[c].recursor P e)).extend u) := by
  rw [Decl.up, Sig.decl_body_zero]
  unfold Entry.actionTm
  rw [(Tm.map_comap_embed ..).1, (Tm.map_comap_subst ..).1]
  congr 1 <;> first | rfl | exact Subst.ext_two _ _ rfl rfl

theorem Cand.elimArg {Δ : Sig s} (c : Fin s)
    (hF : ∀ (t : Tm c 6) {σ : Subst 6 m s} {ρ : ValEnv 6}, CandSubst Δ σ ρ →
      Δ ⊢ (t.embed (Nat.le_of_lt c.isLt)).subst σ ⊩ ⟦ (Δ : ActionEnv c) ∣ t ⟧ᵈ ρ)
    (hτ : Δ ⊢ (Δ[c].indexTy : Tm s m) ⊩ Δ.indexDen c)
    (κ : Fin a) (P : Tm s (m + 2)) (e : Fin a → Tm s (m + 2)) {pm : D∞ →ₛ D∞ →ₛ D∞}
    {j u : Tm s m} {I R V : D∞}
    (hP : ∀ x y X Y, Δ ⊢ x ⊩ X → Δ ⊢ y ⊩ Y → Δ ⊢ P [/ x , y ] ⊩ pm X Y)
    (hj : Δ ⊢ j ⊩ I)
    (hr : Δ ⊢ ƛ (Δ[c].indexTy) (ƛ (μ c # 0)
      (Tm.elim c a P.weakenUnder2 (fun k => (e k).weakenUnder2) # 1 # 0)) ⊩ Δ.indexDen c ⨾ R)
    (hu : Δ ⊢ u ⊩ V) :
    Δ ⊢ Δ.elimArg c a κ P e j u ⊩ Δ.action c a κ pm I R V := by
  by_cases ha : a = (Δ c).arity
  · subst ha
    have h := hF ((Δ c).actionTm κ) ((((((CandSubst.nil.extend (Cand.fam c hτ)).extend
      (Cand.total c hτ hP)).extend (Cand.motive c hτ hP)).extend hj).extend hr).extend hu)
    rw [Sig.elimArg, dite_eq_left (show (Δ c).arity = Δ[c].arity from rfl), Sig.action,
      dite_eq_left c.isLt, dite_eq_left (show (Δ c).arity = (Δ ⟨c, c.isLt⟩).arity from rfl)]
    rw [Sig.up_eq]
    exact h
  · rw [Sig.elimArg, dite_eq_right (show ¬ a = Δ[c].arity from ha), Sig.action,
      dite_eq_left c.isLt, dite_eq_right (show ¬ a = (Δ ⟨c, c.isLt⟩).arity from ha)]
    exact hu

public theorem Tm.fundamental (Δ : Sig s) : ∀ (k : Nat) (hk : k ≤ s) {n m : Nat} (t : Tm k n)
    {σ : Subst n m s} {ρ : ValEnv n}, CandSubst Δ σ ρ →
    Δ ⊢ (t.embed hk).subst σ ⊩ ⟦ (Δ : ActionEnv k) ∣ t ⟧ᵈ ρ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  intro hk n m t
  induction t generalizing m with
  | var i => exact fun hσ => hσ i
  | u ℓ => exact fun _ => Cand.univ ℓ
  | pi τ υ ihτ ihυ =>
    intro σ ρ hσ
    refine Cand.pi (ihτ hσ) fun a d ha => ?_
    rw [Tm.subst_lift_subst1]
    exact ihυ (hσ.extend ha)
  | sigma τ υ ihτ ihυ =>
    intro σ ρ hσ
    refine Cand.sigma (ihτ hσ) fun a d ha => ?_
    rw [Tm.subst_lift_subst1]
    exact ihυ (hσ.extend ha)
  | lam τ b ihτ ih =>
    intro σ ρ hσ
    refine Cand.lam (g := ƛₛ d ↦ ⟦ (Δ : ActionEnv k) ∣ b ⟧ᵈ (ρ ∷ d)) (ihτ hσ) fun a d ha => ?_
    rw [Tm.subst_lift_subst1]
    exact ih (hσ.extend ha)
  | app f a ihf iha => exact fun hσ => Cand.app (ihf hσ) (iha hσ)
  | pair υ a b ihυ iha ihb =>
    intro σ ρ hσ
    refine Cand.pair (F := ƛₛ d ↦ ⟦ (Δ : ActionEnv k) ∣ υ ⟧ᵈ (ρ ∷ d)) (fun a d ha => ?_)
      (iha hσ) (ihb hσ)
    rw [Tm.subst_lift_subst1]
    exact ihυ (hσ.extend ha)
  | fst p ih => exact fun hσ => Cand.fst (ih hσ)
  | snd p ih => exact fun hσ => Cand.snd (ih hσ)
  | id τ a b ihτ iha ihb => exact fun hσ => Cand.id (ihτ hσ) (iha hσ) (ihb hσ)
  | «refl» τ a ihτ iha => exact fun hσ => Cand.refl (ihτ hσ) (iha hσ)
  | j C d p ihC ihd ihp =>
    intro σ ρ hσ
    simp [Tm.embed, Tm.subst]
    by_cases hM : ⟦ (Δ : ActionEnv k) ∣ C ⟧ᵈ (ρ ∷ Dinf.ne ∷ Dinf.ne) = ⊥
    · rw [hM, Dinf.seq_bot]
      exact Cand.bot
    have h := ihC ((hσ.extend Cand.ne).extend Cand.ne)
    rw [← Tm.subst_lift_subst2] at h
    exact Cand.seq (Cand.j (SN.of_subst (h.sn hM)) (ihd hσ) (ihp hσ)) _
  | top => exact fun _ => Cand.top
  | star => exact fun _ => Cand.star
  | topElim C d t ihC ihd iht =>
    intro σ ρ hσ
    simp [Tm.embed, Tm.subst]
    by_cases hM : ⟦ (Δ : ActionEnv k) ∣ C ⟧ᵈ (ρ ∷ Dinf.ne) = ⊥
    · rw [hM, Dinf.seq_bot]
      exact Cand.bot
    have h := ihC (hσ.extend Cand.ne)
    rw [← Tm.subst_lift_subst1] at h
    exact Cand.seq (Cand.topElim (SN.of_subst (h.sn hM)) (ihd hσ) (iht hσ)) _
  | mu c a ih => exact fun hσ => Cand.mu (ih hσ)
  | ctor c κ ix t ihix iht => exact fun hσ => Cand.ctor (ihix hσ) (iht hσ)
  | elim c a P e ix t ihP ihe ihix iht =>
    intro σ ρ hσ
    simp [Tm.embed, Tm.subst]
    by_cases hM : Dinf.methodsTest a ⟦ (Δ : ActionEnv k) ∣ P ⟧ᵈ
        (fun κ => ⟦ (Δ : ActionEnv k) ∣ e κ ⟧ᵈ) ρ = ⊥
    · rw [hM, Dinf.seq_bot]
      exact Cand.bot
    have hM' : ⟦ (Δ : ActionEnv k) ∣ P ⟧ᵈ (ρ ∷ Dinf.ne ∷ Dinf.ne) ⨾
        Dinf.seqFin a (fun κ => ⟦ (Δ : ActionEnv k) ∣ e κ ⟧ᵈ (ρ ∷ Dinf.ne ∷ Dinf.ne)) Dinf.ne ≠ ⊥ := by
      simpa [Dinf.methodsTest] using hM
    obtain ⟨hPd, hS⟩ := Dinf.seq_ne_bot hM'
    have hE := (Dinf.seqFin_ne_bot hS).1
    have hτ : Δ ⊢ (Δ[Fin.castLE hk c].indexTy : Tm s m) ⊩ Δ.indexDen (Fin.castLE hk c) := by
      have h := ihk c c.isLt (le_trans (Nat.le_of_lt c.isLt) hk) ((Δ (Fin.castLE hk c)).index)
        (CandSubst.nil (m := m))
      rw [Tm.subst_closed] at h
      exact h
    refine Cand.elim hτ ?_ ?_ ?_ (fun κ => ⟨?_, fun x y X Y hx hy => ?_⟩) (ihix hσ) (iht hσ)
    · intro κ P' e' j u I R V hP' hj hr hu
      refine Cand.elimArg (Fin.castLE hk c) (fun t' σ' ρ' h => ?_) hτ κ P' e'
        (fun x y X Y hx hy => by simpa using hP' x y X Y hx hy) hj hr hu
      exact ihk c c.isLt (le_trans (Nat.le_of_lt c.isLt) hk) t' h
    · have h := ihP ((hσ.extend Cand.ne).extend Cand.ne)
      rw [← Tm.subst_lift_subst2] at h
      exact SN.of_subst (h.sn hPd)
    · intro x y X Y hx hy
      rw [Tm.subst_lift_subst2]
      exact ihP ((hσ.extend hx).extend hy)
    · have h := ihe κ ((hσ.extend Cand.ne).extend Cand.ne)
      rw [← Tm.subst_lift_subst2] at h
      exact SN.of_subst (h.sn (hE κ))
    · rw [Tm.subst_lift_subst2]
      exact ihe κ ((hσ.extend hx).extend hy)

end

end Normalization
