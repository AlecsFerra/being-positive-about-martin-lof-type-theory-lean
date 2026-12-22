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

theorem SN.elim_ne {e : Fin a → Tm s (n + 2)} (he : ∀ κ, SN Δ (e κ))
    (hx : SN Δ x) : SN Δ (Tm.elim c a e x Tm.ne) := by
  have hacc := FamilyStep.acc he
  clear he
  induction hacc generalizing x with
  | intro e _ ihe =>
    induction hx with
    | intro x _ ihx =>
      refine SN.intro fun t' hs => ?_
      cases hs with
      | elimMethod κ h => exact ihe _ ⟨κ, _, h, rfl⟩ (Acc.intro x ‹_›)
      | elimIndex h => exact ihx _ h
      | elimTarget h => exact absurd h (Tm.ne_stuck _)

theorem Cand.recursor {e : Fin a → Tm s (m + 2)}
    (hM : M ≠ ⊥) (he : ∀ κ, SN Δ (e κ))
    (hg : ∀ x y X Y, Δ ⊢ x ⊩ X → Δ ⊢ y ⊩ Y → Δ ⊢ Tm.elim c a e x y ⊩ M ⨾ X ⨾ g X Y) :
    Δ ⊢ ƛ (ƛ (Tm.elim c a (fun k => (e k).weakenUnder2) # 1 # 0)) ⊩ Dinf.elimFun M g := by
  have hsn : ∀ x, SN Δ x →
      SN Δ ((Tm.elim c a (fun k => (e k).weakenUnder2) # 1 # 0).subst (Subst.single x).lift) :=
    fun x hx => SN.of_subst (Tm.recursor_body c e x Tm.ne ▸ SN.elim_ne he hx)
  simp [Dinf.elimFun, hM]
  refine Cand.lam_of_sn (SN.lam (SN.of_subst (hsn _ (SN.of_stuck Tm.ne_stuck)))) fun x X hx => ?_
  by_cases hX : X = ⊥
  · simpa [hX] using Cand.bot
  simp [hX]
  refine Cand.lam_of_sn (hsn x (hx.sn hX)) fun y Y hy => ?_
  rw [Tm.recursor_body]
  simpa [Dinf.seq_of_ne_bot hM, Dinf.seq_of_ne_bot hX] using hg x y X Y hx hy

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
    rw [Function.update_self]
    exact ⟨(he κ').1.step hs, fun x y X Y hx hy =>
      ((he κ').2 x y X Y hx hy).steps (hs.subst _).steps⟩
  · simpa [Function.update_of_ne h] using he κ'

@[expose]
public def CandElim (Δ : Sig s) (m : Nat) (c : Fin s) (E : Fin a → ValEnv (n + 2) →ₛ D∞)
    (ρ : ValEnv n) (M : D∞) (g : D∞ →ₛ D∞ →ₛ D∞) : Prop :=
  ∀ (e : Fin a → Tm s (m + 2)) (j t : Tm s m) (I T : D∞), CandMethods Δ E ρ e →
    Δ ⊢ j ⊩ I → Δ ⊢ t ⊩ T → Δ ⊢ Tm.elim c a e j t ⊩ M ⨾ I ⨾ g I T

@[expose]
public def CandArg (Δ : Sig s) (m : Nat) (c : Fin s) (U : Fin a → D∞ →ₛ D∞ →ₛ D∞ →ₛ D∞) : Prop :=
  ∀ κ (e : Fin a → Tm s (m + 2)) (j u : Tm s m) (I R V : D∞), Δ ⊢ j ⊩ I →
    Δ ⊢ ƛ (ƛ (Tm.elim c a (fun k => (e k).weakenUnder2) # 1 # 0)) ⊩ R → Δ ⊢ u ⊩ V →
    Δ ⊢ Δ.elimArg c a κ e j u ⊩ U κ I R V

theorem CandElim.redex {E : Fin a → ValEnv (n + 2) →ₛ D∞}
    {e : Fin a → Tm s (m + 2)} {κ : Fin a} (hU : CandArg Δ m c U) (hM : M ≠ ⊥)
    (hg : CandElim Δ m c E ρ M g) (he : CandMethods Δ E ρ e) (hj : Δ ⊢ j ⊩ I)
    (ht : Δ ⊢ Tm.ctor c₂ κ u ⊩ T) (hT : T ≠ ⊥) :
    Δ ⊢ e κ [/ j , Δ.elimArg c a κ e j u ] ⊩ M ⨾ I ⨾
      Dinf.dispatchNe a (fun k => ƛₛ v ↦ E k (ρ ∷ I ∷ U k I (Dinf.elimFun M g) v)) T := by
  obtain ⟨tag, hu⟩ := Cand.ctor_inv ht hT
  refine Cand.seq (Cand.seq ?_ _) _
  simpa [Dinf.dispatchNe_apply, Dinf.guard_of_tagOf tag nofun, Dinf.dispatch, tag] using
    (he κ).2 _ _ _ _ hj (hU κ e j u _ _ _ hj
      (Cand.recursor hM (fun κ => (he κ).1) fun x y X Y => hg e x y X Y he) hu)

theorem CandElim.step {E : Fin a → ValEnv (n + 2) →ₛ D∞}
    (hU : CandArg Δ m c U) (hM : M ≠ ⊥) (hg : CandElim Δ m c E ρ M g)
    (hg' : ∀ i x, g' i x =
      Dinf.dispatchNe a (fun k => ƛₛ v ↦ E k (ρ ∷ i ∷ U k i (Dinf.elimFun M g) v)) x) :
    CandElim Δ m c E ρ M g' := by
  intro e j t I T he hj ht
  by_cases hv : M ⨾ I ⨾ g' I T = ⊥
  · exact hv ▸ Cand.bot
  obtain ⟨hI, hv⟩ := Dinf.seq_ne_bot (Dinf.seq_ne_bot hv).2
  have hT : T ≠ ⊥ := fun h => hv (by simp [hg', h])
  induction FamilyStep.acc fun κ => (he κ).1 generalizing j t with
  | intro e _ ihe =>
    refine SN.induction₂
      (P := fun j t => Δ ⊢ j ⊩ I → Δ ⊢ t ⊩ T → Δ ⊢ Tm.elim c a e j t ⊩ M ⨾ I ⨾ g' I T)
      ?_ (hj.sn hI) (ht.sn hT) hj ht
    intro j t _ _ ihj iht hj ht
    refine Cand.expand nofun fun t' hs => ?_
    cases hs with
    | elimCtor => exact hg' I T ▸ CandElim.redex hU hM hg he hj ht hT
    | elimMethod κ h => exact ihe _ ⟨κ, _, h, rfl⟩ _ _ (he.step ⟨κ, _, h, rfl⟩) hj ht
    | elimIndex h => exact ihj _ h (hj.steps h.steps) ht
    | elimTarget h => exact iht _ h hj (ht.steps h.steps)

theorem CandElim.bot : CandElim Δ m c E ρ M ⊥ := by
  intro _ _ _ I T _ _ _
  have hb : (⊥ : D∞ →ₛ D∞ →ₛ D∞) I T = ⊥ := le_bot_iff.mp
    ((bot_le : (⊥ : D∞ →ₛ D∞ →ₛ D∞) ≤ ⟨fun _ => ⊥, ScottContinuous.const_fun ⊥⟩) I T)
  simpa [hb] using Cand.bot

theorem Cand.lfp {Φ : (D∞ →ₛ D∞ →ₛ D∞) →ₛ (D∞ →ₛ D∞ →ₛ D∞)}
    (hF : ScottContinuous F) (h : ∀ k : Nat, Δ ⊢ t ⊩ F ((⇑Φ)^[k] ⊥)) :
    Δ ⊢ t ⊩ F (ScottContinuous.lfp Φ) := by
  have hmono : Monotone fun k => (⇑Φ)^[k] ⊥ := Φ.monotone.monotone_iterate_of_le_map bot_le
  have hdir := directedOn_range_of_monotone hmono
  have hlub := hF (Set.range_nonempty _) hdir
    (by simpa [ScottContinuous.lfp] using hdir.isLUB_sSup : IsLUB _ (ScottContinuous.lfp Φ))
  refine Cand.of_isLUB ?_ hlub (by rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact h k)
  exact Set.range_comp F _ ▸ directedOn_range_of_monotone (hF.monotone.comp hmono)

theorem Cand.elim {E : Fin a → ValEnv (n + 2) →ₛ D∞}
    {j t : Tm s m} (hU : CandArg Δ m c U) (he : CandMethods Δ E ρ e)
    (hj : Δ ⊢ j ⊩ I) (ht : Δ ⊢ t ⊩ T) :
    Δ ⊢ Tm.elim c a e j t ⊩ Dinf.methodsTest a E ρ ⨾ I ⨾ Dinf.elimFix a U E ρ I T := by
  by_cases hM : Dinf.methodsTest a E ρ = ⊥
  · simpa [hM] using Cand.bot
  refine Cand.lfp (F := fun g => Dinf.methodsTest a E ρ ⨾ I ⨾ g I T) (by fun_prop) fun k => ?_
  suffices h : CandElim Δ m c E ρ (Dinf.methodsTest a E ρ) _ from h e j t I T he hj ht
  induction k with
  | zero => exact CandElim.bot
  | succ k ih =>
    exact Function.iterate_succ_apply' _ k _ ▸ CandElim.step hU hM ih fun _ _ => rfl

theorem Cand.fam (c : Fin s) : Δ ⊢ (ƛ (μ c # 0) : Tm s m) ⊩ Dinf.strictFam c := by
  have h := Cand.lam (Δ := Δ) (b := (μ c # 0 : Tm s (m + 1))) (g := ƛₛ d ↦ d ⨾ Dinf.mu c d)
    fun a d ha => by simpa [Tm.subst1] using Cand.mu ha
  simpa [Dinf.strictFam] using h

public theorem Sig.map_eq (Δ : Sig s) (c : Fin s) (κ : Fin Δ[c].arity)
    (e : Fin Δ[c].arity → Tm s (m + 2)) (j u : Tm s m) :
    Δ[c].map κ e j u = (((Δ c).actionTm κ).embed (Nat.le_of_lt c.isLt)).subst
      ((((Subst.nil.extend (ƛ (μ c # 0))).extend j).extend (Δ[c].recursor e)).extend u) := by
  rw [Decl.map, Sig.decl_body_zero]
  unfold Entry.actionTm
  rw [Tm.act_embed, Tm.act_subst]
  congr 1
  exact Subst.ext_two _ _ rfl rfl

theorem Cand.elimArg (c : Fin s)
    (hF : ∀ (t : Tm c 4) {σ : Subst 4 m s} {ρ : ValEnv 4}, CandSubst Δ σ ρ →
      Δ ⊢ (t.embed (Nat.le_of_lt c.isLt)).subst σ ⊩ ⟦ (Δ : ActionEnv c) ∣ t ⟧ᵈ ρ)
    (κ : Fin a) (e : Fin a → Tm s (m + 2)) {j u : Tm s m} (hj : Δ ⊢ j ⊩ I)
    (hr : Δ ⊢ ƛ (ƛ (Tm.elim c a (fun k => (e k).weakenUnder2) # 1 # 0)) ⊩ R) (hu : Δ ⊢ u ⊩ V) :
    Δ ⊢ Δ.elimArg c a κ e j u ⊩ Δ.action c a κ I R V := by
  by_cases ha : a = (Δ c).arity
  · subst ha
    have h := hF ((Δ c).actionTm κ)
      ((((CandSubst.nil.extend (Cand.fam c)).extend hj).extend hr).extend hu)
    rw [Sig.elimArg, dite_eq_left (show (Δ c).arity = Δ[c].arity from rfl), Sig.action,
      dite_eq_left c.isLt, dite_eq_left (show (Δ c).arity = (Δ ⟨c, c.isLt⟩).arity from rfl)]
    rw [Sig.map_eq]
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
    exact Cand.pi (ihτ hσ) fun a d ha => by
      simpa [Tm.subst_lift_subst1] using ihυ (hσ.extend ha)
  | sigma τ υ ihτ ihυ =>
    intro σ ρ hσ
    exact Cand.sigma (ihτ hσ) fun a d ha => by
      simpa [Tm.subst_lift_subst1] using ihυ (hσ.extend ha)
  | lam b ih =>
    intro σ ρ hσ
    exact Cand.lam (g := ƛₛ d ↦ ⟦ (Δ : ActionEnv k) ∣ b ⟧ᵈ (ρ ∷ d)) fun a d ha => by
      simpa [Tm.subst_lift_subst1] using ih (hσ.extend ha)
  | app f a ihf iha => exact fun hσ => Cand.app (ihf hσ) (iha hσ)
  | pair a b iha ihb => exact fun hσ => Cand.pair (iha hσ) (ihb hσ)
  | fst p ih => exact fun hσ => Cand.fst (ih hσ)
  | snd p ih => exact fun hσ => Cand.snd (ih hσ)
  | id τ a b ihτ iha ihb => exact fun hσ => Cand.id (ihτ hσ) (iha hσ) (ihb hσ)
  | «refl» => exact fun _ => Cand.refl
  | j d p ihd ihp => exact fun hσ => Cand.j (ihd hσ) (ihp hσ)
  | top => exact fun _ => Cand.top
  | star => exact fun _ => Cand.star
  | topElim d t ihd iht => exact fun hσ => Cand.topElim (ihd hσ) (iht hσ)
  | mu c a ih => exact fun hσ => Cand.mu (ih hσ)
  | ctor c κ t ih => exact fun hσ => Cand.ctor (ih hσ)
  | elim c a e ix t ihe ihix iht =>
    intro σ ρ hσ
    simp
    by_cases hM : Dinf.methodsTest a (fun κ => ⟦ (Δ : ActionEnv k) ∣ e κ ⟧ᵈ) ρ = ⊥
    · simpa [hM] using Cand.bot
    have hE := (Dinf.seqFin_ne_bot hM).1
    refine Cand.elim ?_ (fun κ => ⟨?_, fun x y X Y hx hy => ?_⟩) (ihix hσ) (iht hσ)
    · intro κ e' j u I R V hj hr hu
      refine Cand.elimArg (Fin.castLE hk c) (fun t' σ' ρ' h => ?_) κ e' hj hr hu
      exact ihk c c.isLt (le_trans (Nat.le_of_lt c.isLt) hk) t' h
    · exact SN.of_subst ((Tm.subst_lift_subst2 _ σ _ _ ▸
        ihe κ ((hσ.extend Cand.ne).extend Cand.ne)).sn (hE κ))
    · exact Tm.subst_lift_subst2 _ σ x y ▸ ihe κ ((hσ.extend hx).extend hy)

end

end Normalization
