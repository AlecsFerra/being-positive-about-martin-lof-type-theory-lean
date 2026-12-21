module

public import PositiveTT.Model.Normalization.Body
import PositiveTT.Model.Normalization.Valid
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties
public import PositiveTT.Typing.Positivity

namespace Normalization

open Normalization

@[simp]
public theorem Polarity.src_fam (p : Polarity) (F G : A →ₚ PER D∞) (d : D∞) :
    (p.src F G) d = p.src (F d) (G d) := by
  cases p <;> rfl

@[simp]
public theorem Polarity.src_pi (p : Polarity) (F G : A →ₚ PER D∞) :
    p.src (PiRel Dinf.appNe A F) (PiRel Dinf.appNe A G) = PiRel Dinf.appNe A (p.src F G) := by
  cases p <;> rfl

@[simp]
public theorem Polarity.src_sigma (p : Polarity) (F G : A →ₚ PER D∞) :
    p.src (SigmaRel Dinf.fstNe Dinf.sndNe A F) (SigmaRel Dinf.fstNe Dinf.sndNe A G)
      = SigmaRel Dinf.fstNe Dinf.sndNe A (p.src F G) := by
  cases p <;> rfl

@[simp]
public theorem Polarity.src_apply_src (p : Polarity) (f g : α → β) (a b : α) :
    p.src (f (p.src a b)) (g (p.src b a)) = p.src (f a) (g a) := by
  cases p <;> rfl

public theorem Polarity.src_good (p : Polarity) {R₁ R₂ : PER D∞} (h₁ : R₁.Good) (h₂ : R₂.Good) :
    (p.src R₁ R₂).Good := by
  cases p <;> assumption

public theorem PiRel.of_guard {b₁ b₂ : D∞ →ₛ D∞} (h₁ : a₁ ≠ ⊥) (h₂ : a₂ ≠ ⊥)
    (h : ∀ d d', d ~ d' ∈ₚ A → b₁ d ~ b₂ d' ∈ₚ F d) :
    a₁ ⨾ Dinf.lam b₁ ~ a₂ ⨾ Dinf.lam b₂ ∈ₚ PiRel Dinf.appNe A F := fun d d' r => by
  simpa [Dinf.appNe_seq, Dinf.seq_of_ne_bot h₁, Dinf.seq_of_ne_bot h₂] using h d d' r

public theorem PiRel.of_guard_left {b : D∞ →ₛ D∞} (h₁ : a ≠ ⊥)
    (h : ∀ d d', d ~ d' ∈ₚ A → b d ~ Dinf.appNe u d' ∈ₚ F d) :
    a ⨾ Dinf.lam b ~ u ∈ₚ PiRel Dinf.appNe A F := fun d d' r => by
  simpa [Dinf.appNe_seq, Dinf.seq_of_ne_bot h₁] using h d d' r


@[simp]
public theorem SigmaRel.pair_iff {F : A →ₚ PER D∞} :
    Dinf.pair a b ~ Dinf.pair a' b' ∈ₚ SigmaRel Dinf.fstNe Dinf.sndNe A F ↔
      a ~ a' ∈ₚ A ∧ b ~ b' ∈ₚ F a := by
  show _ ∧ _ ↔ _
  simp

public theorem SigmaRel.of_pair {F : A →ₚ PER D∞} (hA : A.Good) (hF : (F a₁).Good)
    (ra : a₁ ~ a₂ ∈ₚ A) (rb : b₁ ~ b₂ ∈ₚ F a₁) :
    a₁ ⨾ b₁ ⨾ Dinf.pair a₁ b₁ ~ a₂ ⨾ b₂ ⨾ Dinf.pair a₂ b₂ ∈ₚ
      SigmaRel Dinf.fstNe Dinf.sndNe A F := by
  simp [Dinf.seq_of_ne_bot (hA.2 _ _ ra), Dinf.seq_of_ne_bot (hA.ne_bot_right ra),
    Dinf.seq_of_ne_bot (hF.2 _ _ rb), Dinf.seq_of_ne_bot (hF.ne_bot_right rb), ra, rb]

public theorem SigmaRel.of_pair_src (p : Polarity) {F₀ : A₀ →ₚ PER D∞} {F₁ : A₁ →ₚ PER D∞}
    (hA : (p.src A₀ A₁).Good) (hF : (p.src (F₀ a₁) (F₁ a₁)).Good) (ra : a₁ ~ a₂ ∈ₚ p.src A₀ A₁)
    (rb : b₁ ~ b₂ ∈ₚ p.src (F₀ a₁) (F₁ a₁)) :
    a₁ ⨾ b₁ ⨾ Dinf.pair a₁ b₁ ~ a₂ ⨾ b₂ ⨾ Dinf.pair a₂ b₂ ∈ₚ
      p.src (SigmaRel Dinf.fstNe Dinf.sndNe A₀ F₀) (SigmaRel Dinf.fstNe Dinf.sndNe A₁ F₁) := by
  simp [Dinf.seq_of_ne_bot (hA.2 _ _ ra), Dinf.seq_of_ne_bot (hA.ne_bot_right ra),
    Dinf.seq_of_ne_bot (hF.2 _ _ rb), Dinf.seq_of_ne_bot (hF.ne_bot_right rb), ra, rb]

public theorem Tm.actDen_rename (t : Tm s k) {r : Ren k m} (hr : Function.Injective r) (i : Fin k)
    (ρ : ValEnv m) : Tm.actDen Δ (t.rename r) (r i) ρ = Tm.actDen Δ t i (ρ.rename r) := by
  induction t generalizing m with
  | app f a =>
    cases f with
    | var x => by_cases h : x = i <;> simp [h, hr.eq_iff, Tm.eval_rename]
    | _ => simp
  | pi τ υ ihτ ihυ =>
    have e := fun d => ihυ (Ren.lift_injective r hr) i.succ (ρ ∷ d)
    have o := Tm.occurs_rename υ r.lift (Ren.lift_injective r hr) i.succ
    simp [Ren.lift_succ] at e o
    by_cases h : (Π̶ τ υ).occurs i <;> simp_all [Tm.occurs_rename]
  | sigma τ υ ihτ ihυ =>
    have e := fun d => ihυ (Ren.lift_injective r hr) i.succ (ρ ∷ d)
    have o := Tm.occurs_rename υ r.lift (Ren.lift_injective r hr) i.succ
    simp [Ren.lift_succ] at e o
    by_cases h : (Σ̶ τ υ).occurs i <;> simp_all [Tm.occurs_rename]
  | _ => simp

@[simp]
public theorem Tm.actDen_weaken (t : Tm s (n + 1)) (ρ : ValEnv (n + 1)) (d : D∞) :
    Tm.actDen Δ (⇡ t) (Fin.last (n + 1)) (ρ ∷ d) = Tm.actDen Δ t (Fin.last n) ρ := by
  simpa [Tm.weaken, Env.rename_succ_cons] using
    Tm.actDen_rename t (fun _ _ h => Fin.succ_inj.mp h) (Fin.last n) (ρ ∷ d) (r := Ren.succ)

theorem Positive.act_or {X Y : I →ₚ PER D∞} {g₁ g₂ : D∞ →ₛ D∞ →ₛ D∞}
    (H₁ : Sig.Fam Δ c I R V₁ x₁ x₂ X) (H₂ : Sig.Fam Δ c I R V₂ y₁ y₂ Y)
    (hB : Δ.prefix (Nat.le_of_lt c.isLt) ∣ Γ ⊢[p, (Δ c).index, (Δ c).level] B)
    (hρ : Δ ⊨[R] ρ₁ ≡ ρ₂ ∶ Γ)
    (hS : ⊨[V₁] ⟦ Δ ∣ B ⟧ᵈ (ρ₁.inst x₁) ∼ ⟦ Δ ∣ B ⟧ᵈ (ρ₂.inst x₂) ∈[k₁] S)
    (hC : ⊨[V₂] ⟦ Δ ∣ B ⟧ᵈ (ρ₁.inst y₁) ∼ ⟦ Δ ∣ B ⟧ᵈ (ρ₂.inst y₂) ∈[k₂] C)
    (h : B.occurs (Fin.last _) = true → ∀ u u', u ~ u' ∈ₚ p.src S C →
      Tm.actDen Δ B (Fin.last _) σ₁ g₁ u ~ Tm.actDen Δ B (Fin.last _) σ₂ g₂ u' ∈ₚ p.src C S) :
    ∀ u u', u ~ u' ∈ₚ p.src S C →
      Tm.actDen Δ B (Fin.last _) σ₁ g₁ u ~ Tm.actDen Δ B (Fin.last _) σ₂ g₂ u' ∈ₚ p.src C S := by
  cases hocc : B.occurs (Fin.last _)
  · simpa [Tm.actDen_of_not_occurs _ hocc] using Positive.mono H₁ H₂ hB hρ (by simp [hocc]) hS hC
  · exact h hocc

public theorem Positive.act {X Y : I →ₚ PER D∞} {g₁ g₂ : D∞ →ₛ D∞ →ₛ D∞}
    (H₁ : Sig.Fam Δ c I R V₁ x₁ x₂ X) (H₂ : Sig.Fam Δ c I R V₂ y₁ y₂ Y)
    (hB : Δ.prefix (Nat.le_of_lt c.isLt) ∣ Γ ⊢[p, (Δ c).index, (Δ c).level] B)
    (hρ : Δ ⊨[R] ρ₁ ≡ ρ₂ ∶ Γ)
    (hg : ∀ d d' u u', d ~ d' ∈ₚ I → u ~ u' ∈ₚ X d → g₁ d u ~ g₂ d' u' ∈ₚ Y d)
    (hS : ⊨[V₁] ⟦ Δ ∣ B ⟧ᵈ (ρ₁.inst x₁) ∼ ⟦ Δ ∣ B ⟧ᵈ (ρ₂.inst x₂) ∈[k₁] S)
    (hC : ⊨[V₂] ⟦ Δ ∣ B ⟧ᵈ (ρ₁.inst y₁) ∼ ⟦ Δ ∣ B ⟧ᵈ (ρ₂.inst y₂) ∈[k₂] C) :
    ∀ u u', u ~ u' ∈ₚ p.src S C → Tm.actDen Δ B (Fin.last _) (ρ₁.inst z₁) g₁ u ~
      Tm.actDen Δ B (Fin.last _) (ρ₂.inst z₂) g₂ u' ∈ₚ p.src C S := by
  induction hB generalizing S C with
  | leaf hA => exact Positive.act_or H₁ H₂ (.leaf hA) hρ hS hC fun h => by simp at h
  | family ha =>
    simp [Tm.eval_rename] at hS hC ⊢
    have r := H₁.index_rel ha hρ
    obtain ⟨_, h₁⟩ := H₁.fam _ _ r
    obtain ⟨_, h₂⟩ := H₂.fam _ _ r
    obtain rfl := Decode.left_eq (Decode.unseq hS) h₁
    obtain rfl := Decode.left_eq (Decode.unseq hC) h₂
    exact fun u u' => hg _ _ u u' r
  | @pi _ _ _ p _ hA hB ih =>
    refine Positive.act_or H₁ H₂ (.pi hA hB) hρ hS hC fun hocc => ?_
    obtain ⟨_, G₁, dom₁, cod₁, rfl⟩ := Decode.strict_pi_inv hS
    obtain ⟨_, G₂, dom₂, cod₂, rfl⟩ := Decode.strict_pi_inv hC
    simp at dom₁ dom₂ hocc
    obtain rfl := Decode.left_eq dom₁ (H₁.leaf hA hρ)
    obtain rfl := Decode.left_eq dom₂ (H₂.leaf hA hρ)
    have hZ := H₁.leafR hA hρ
    have hne := hZ.ne_mem H₁.adm.good
    have gd := p.src_good ((cod₂ _ _ hne).good H₂.good) ((cod₁ _ _ hne).good H₁.good)
    simp [hocc, Tm.actDen_of_not_occurs]
    intro u u' hu
    have k := fun d d' (r : d ~ d' ∈ₚ Decode.per R _ _) => ih (H₁.cons hA hρ r)
      (by simpa using cod₁ d d' r) (by simpa using cod₂ d d' r) _ _ (by simpa using hu d d' r)
    refine PiRel.of_guard (by simpa using gd.2 _ _ (k _ _ hne))
      (by simpa using gd.ne_bot_right (k _ _ hne)) fun d d' r => ?_
    have hd := hZ.ne_bot H₁.adm.good r
    simpa [Dinf.seq_of_ne_bot hd.1, Dinf.seq_of_ne_bot hd.2] using k d d' r
  | @sigma _ _ _ p _ hA hB ih =>
    refine Positive.act_or H₁ H₂ (.sigma hA hB) hρ hS hC fun hocc => ?_
    obtain ⟨_, G₁, dom₁, cod₁, rfl⟩ := Decode.strict_sigma_inv hS
    obtain ⟨_, G₂, dom₂, cod₂, rfl⟩ := Decode.strict_sigma_inv hC
    simp at dom₁ dom₂ hocc
    obtain rfl := Decode.left_eq dom₁ (H₁.leaf hA hρ)
    obtain rfl := Decode.left_eq dom₂ (H₂.leaf hA hρ)
    simp [hocc, Tm.actDen_of_not_occurs]
    intro u u' hu
    have k := ih (H₁.cons hA hρ hu.1) (by simpa using cod₁ _ _ hu.1) (by simpa using cod₂ _ _ hu.1)
      _ _ (by simpa using hu.2)
    exact SigmaRel.of_pair ((H₁.leafR hA hρ).good H₁.adm.good)
      (by simpa using p.src_good ((cod₂ _ _ hu.1).good H₂.good) ((cod₁ _ _ hu.1).good H₁.good))
      hu.1 (by simpa using k)
  | @arr _ _ _ p _ h₁ h₂ ih₁ ih₂ =>
    refine Positive.act_or H₁ H₂ (.arr h₁ h₂) hρ hS hC fun hocc => ?_
    obtain ⟨A₁, G₁, dom₁, cod₁, rfl⟩ := Decode.strict_pi_inv hS
    obtain ⟨A₂, G₂, dom₂, cod₂, rfl⟩ := Decode.strict_pi_inv hC
    have k₁ := ih₁ hρ dom₁ dom₂
    have gs := p.src_good (dom₁.good H₁.good) (dom₂.good H₂.good)
    have r₀ := (p.src_good (dom₂.good H₂.good) (dom₁.good H₁.good)).1
    simp at hocc k₁
    simp [hocc]
    intro u u' hu
    have k := fun z z' (r : z ~ z' ∈ₚ p.src A₂ A₁) =>
      ih₂ hρ (by simpa using cod₁ _ _ (Polarity.rel_src _ (k₁ _ _ r) r))
        (by simpa using cod₂ _ _ (Polarity.rel_src _ r (k₁ _ _ r))) _ _
        (by simpa using hu _ _ (k₁ _ _ r))
    have gd := p.src_good ((cod₂ _ _ (Polarity.rel_src _ r₀ (k₁ _ _ r₀))).good H₂.good)
      ((cod₁ _ _ (Polarity.rel_src _ (k₁ _ _ r₀) r₀)).good H₁.good)
    intro z z' r
    simpa [Dinf.appNe_seq, Dinf.seq_of_ne_bot (gs.2 _ _ (k₁ _ _ r)),
      Dinf.seq_of_ne_bot (gs.ne_bot_right (k₁ _ _ r)), Dinf.seq_of_ne_bot (gs.2 _ _ (k₁ _ _ r₀)),
      Dinf.seq_of_ne_bot (gs.ne_bot_right (k₁ _ _ r₀)), Dinf.seq_of_ne_bot (gd.2 _ _ (k _ _ r₀)),
      Dinf.seq_of_ne_bot (gd.ne_bot_right (k _ _ r₀))] using k z z' r
  | @prod _ _ p _ _ h₁ h₂ ih₁ ih₂ =>
    refine Positive.act_or H₁ H₂ (.prod h₁ h₂) hρ hS hC fun hocc => ?_
    obtain ⟨A₁, G₁, dom₁, cod₁, rfl⟩ := Decode.strict_sigma_inv hS
    obtain ⟨A₂, G₂, dom₂, cod₂, rfl⟩ := Decode.strict_sigma_inv hC
    have k₁ := ih₁ hρ dom₁ dom₂
    simp at hocc
    intro u u' hu
    simp at hu
    have d₁ := cod₁ _ _ (Polarity.rel_src _ hu.1 (k₁ _ _ hu.1))
    have d₂ := cod₂ _ _ (Polarity.rel_src _ (k₁ _ _ hu.1) hu.1)
    have k := ih₂ hρ (by simpa using d₁) (by simpa using d₂) _ _ (by simpa using hu.2)
    simpa [hocc] using SigmaRel.of_pair_src p (p.src_good (dom₂.good H₂.good) (dom₁.good H₁.good))
      (by simpa using p.src_good (d₂.good H₂.good) (d₁.good H₁.good)) (k₁ _ _ hu.1)
      (by simpa using k)

theorem Positive.act_def {X Y M : I →ₚ PER D∞} {f g : D∞ →ₛ D∞ →ₛ D∞}
    (H₁ : Sig.Fam Δ c I R V₁ x₁ x₂ X) (H₂ : Sig.Fam Δ c I R V₂ y₁ y₂ Y)
    (H₃ : Sig.Fam Δ c I R V₃ m₁ m₂ M)
    (hB : Δ.prefix (Nat.le_of_lt c.isLt) ∣ Γ ⊢[p, (Δ c).index, (Δ c).level] B)
    (hρ : Δ ⊨[R] ρ₁ ≡ ρ₂ ∶ Γ)
    (hf : ∀ d d' u u', d ~ d' ∈ₚ I → u ~ u' ∈ₚ X d → f d u ~ f d' u' ∈ₚ Y d)
    (hg : ∀ d d' u u', d ~ d' ∈ₚ I → u ~ u' ∈ₚ Y d → g d u ~ g d' u' ∈ₚ M d)
    (hS : ⊨[V₁] ⟦ Δ ∣ B ⟧ᵈ (ρ₁.inst x₁) ∼ ⟦ Δ ∣ B ⟧ᵈ (ρ₂.inst x₂) ∈[k₁] S)
    (hT : ⊨[V₂] ⟦ Δ ∣ B ⟧ᵈ (ρ₁.inst y₁) ∼ ⟦ Δ ∣ B ⟧ᵈ (ρ₂.inst y₂) ∈[k₂] T)
    (hU : ⊨[V₃] ⟦ Δ ∣ B ⟧ᵈ (ρ₁.inst m₁) ∼ ⟦ Δ ∣ B ⟧ᵈ (ρ₂.inst m₂) ∈[k₃] U) :
    ∀ u u', u ~ u' ∈ₚ p.src S U → Tm.actDen Δ B (Fin.last _) (ρ₁.inst z) (p.src f g) u ≠ ⊥ := by
  cases p
  · exact fun u u' hu =>
      (hT.good H₂.good).2 _ _ (Positive.act H₁ H₂ hB hρ hf hS hT (z₂ := z) u u' hu)
  · exact fun u u' hu =>
      (hT.good H₂.good).2 _ _ (Positive.act H₂ H₃ hB hρ hg hT hU (z₂ := z) u u' hu)

theorem Positive.cancel_or {X M : I →ₚ PER D∞} {f g : D∞ →ₛ D∞ →ₛ D∞}
    (H₁ : Sig.Fam Δ c I R V₁ x₁ x₂ X) (H₃ : Sig.Fam Δ c I R V₃ m₁ m₂ M)
    (hB : Δ.prefix (Nat.le_of_lt c.isLt) ∣ Γ ⊢[p, (Δ c).index, (Δ c).level] B)
    (hρ : Δ ⊨[R] ρ₁ ≡ ρ₂ ∶ Γ) (hXM : ∀ d u u', u ~ u' ∈ₚ X d → u ~ u' ∈ₚ M d)
    (hS : ⊨[V₁] ⟦ Δ ∣ B ⟧ᵈ (ρ₁.inst x₁) ∼ ⟦ Δ ∣ B ⟧ᵈ (ρ₂.inst x₂) ∈[k₁] S)
    (hU : ⊨[V₃] ⟦ Δ ∣ B ⟧ᵈ (ρ₁.inst m₁) ∼ ⟦ Δ ∣ B ⟧ᵈ (ρ₂.inst m₂) ∈[k₃] U)
    (h : B.occurs (Fin.last _) = true → ∀ u u', u ~ u' ∈ₚ p.src S U →
      Tm.actDen Δ B (Fin.last _) σ g (Tm.actDen Δ B (Fin.last _) σ f u) ~ u' ∈ₚ p.src U S) :
    ∀ u u', u ~ u' ∈ₚ p.src S U →
      Tm.actDen Δ B (Fin.last _) σ g (Tm.actDen Δ B (Fin.last _) σ f u) ~ u' ∈ₚ p.src U S := by
  cases hocc : B.occurs (Fin.last _)
  · simpa [Tm.actDen_of_not_occurs _ hocc] using Positive.mono H₁ H₃ hB hρ (fun _ => hXM) hS hU
  · exact h hocc

public theorem Positive.cancel {X Y M : I →ₚ PER D∞} {f g : D∞ →ₛ D∞ →ₛ D∞}
    (H₁ : Sig.Fam Δ c I R V₁ x₁ x₂ X) (H₂ : Sig.Fam Δ c I R V₂ y₁ y₂ Y)
    (H₃ : Sig.Fam Δ c I R V₃ m₁ m₂ M)
    (hB : Δ.prefix (Nat.le_of_lt c.isLt) ∣ Γ ⊢[p, (Δ c).index, (Δ c).level] B)
    (hρ : Δ ⊨[R] ρ₁ ≡ ρ₂ ∶ Γ) (hXM : ∀ d u u', u ~ u' ∈ₚ X d → u ~ u' ∈ₚ M d)
    (hf : ∀ d d' u u', d ~ d' ∈ₚ I → u ~ u' ∈ₚ X d → f d u ~ f d' u' ∈ₚ Y d)
    (hg : ∀ d d' u u', d ~ d' ∈ₚ I → u ~ u' ∈ₚ Y d → g d u ~ g d' u' ∈ₚ M d)
    (hgf : ∀ d d' u u', d ~ d' ∈ₚ I → u ~ u' ∈ₚ X d → g d (f d u) ~ u' ∈ₚ M d)
    (hS : ⊨[V₁] ⟦ Δ ∣ B ⟧ᵈ (ρ₁.inst x₁) ∼ ⟦ Δ ∣ B ⟧ᵈ (ρ₂.inst x₂) ∈[k₁] S)
    (hT : ⊨[V₂] ⟦ Δ ∣ B ⟧ᵈ (ρ₁.inst y₁) ∼ ⟦ Δ ∣ B ⟧ᵈ (ρ₂.inst y₂) ∈[k₂] T)
    (hU : ⊨[V₃] ⟦ Δ ∣ B ⟧ᵈ (ρ₁.inst m₁) ∼ ⟦ Δ ∣ B ⟧ᵈ (ρ₂.inst m₂) ∈[k₃] U) :
    ∀ u u', u ~ u' ∈ₚ p.src S U → Tm.actDen Δ B (Fin.last _) (ρ₁.inst z) (p.src g f)
      (Tm.actDen Δ B (Fin.last _) (ρ₁.inst z) (p.src f g) u) ~ u' ∈ₚ p.src U S := by
  induction hB generalizing S T U with
  | leaf hA => exact Positive.cancel_or H₁ H₃ (.leaf hA) hρ hXM hS hU fun h => by simp at h
  | family ha =>
    simp [Tm.eval_rename] at hS hU ⊢
    have r := H₁.index_rel ha hρ
    obtain ⟨_, h₁⟩ := H₁.fam _ _ r
    obtain ⟨_, h₃⟩ := H₃.fam _ _ r
    obtain rfl := Decode.left_eq (Decode.unseq hS) h₁
    obtain rfl := Decode.left_eq (Decode.unseq hU) h₃
    exact fun u u' => hgf _ _ u u' r
  | @pi _ _ _ p _ hA hB ih =>
    refine Positive.cancel_or H₁ H₃ (.pi hA hB) hρ hXM hS hU fun hocc => ?_
    have hI := Positive.act_def H₁ H₂ H₃ (.pi hA hB) hρ hf hg hS hT hU (z := z)
    obtain ⟨_, G₁, dom₁, cod₁, rfl⟩ := Decode.strict_pi_inv hS
    obtain ⟨_, G₂, dom₂, cod₂, rfl⟩ := Decode.strict_pi_inv hT
    obtain ⟨_, G₃, dom₃, cod₃, rfl⟩ := Decode.strict_pi_inv hU
    simp at dom₁ dom₂ dom₃ hocc
    obtain rfl := Decode.left_eq dom₁ (H₁.leaf hA hρ)
    obtain rfl := Decode.left_eq dom₂ (H₂.leaf hA hρ)
    obtain rfl := Decode.left_eq dom₃ (H₃.leaf hA hρ)
    have hZ := H₁.leafR hA hρ
    have hne := hZ.ne_mem H₁.adm.good
    have gd := p.src_good ((cod₃ _ _ hne).good H₃.good) ((cod₁ _ _ hne).good H₁.good)
    simp at hI ⊢
    intro u u' hu
    have k := fun d d' (r : d ~ d' ∈ₚ Decode.per R _ _) => ih (H₁.cons hA hρ r)
      (by simpa using cod₁ d d' r) (by simpa using cod₂ d d' r) (by simpa using cod₃ d d' r) _ _
      (by simpa using hu d d' r)
    have hI' := hI u u' hu
    simp [hocc, Tm.actDen_of_not_occurs] at hI'
    simp [hocc, Tm.actDen_of_not_occurs, Dinf.seq_of_ne_bot (Dinf.seq_ne_bot hI').1]
    refine PiRel.of_guard_left (by simpa using gd.2 _ _ (k _ _ hne)) fun d d' r => ?_
    simpa [Dinf.seq_of_ne_bot (hZ.ne_bot H₁.adm.good r).1] using k d d' r
  | @sigma _ _ _ p _ hA hB ih =>
    refine Positive.cancel_or H₁ H₃ (.sigma hA hB) hρ hXM hS hU fun hocc => ?_
    have hI := Positive.act_def H₁ H₂ H₃ (.sigma hA hB) hρ hf hg hS hT hU (z := z)
    obtain ⟨_, G₁, dom₁, cod₁, rfl⟩ := Decode.strict_sigma_inv hS
    obtain ⟨_, G₂, dom₂, cod₂, rfl⟩ := Decode.strict_sigma_inv hT
    obtain ⟨_, G₃, dom₃, cod₃, rfl⟩ := Decode.strict_sigma_inv hU
    simp at dom₁ dom₂ dom₃ hocc
    obtain rfl := Decode.left_eq dom₁ (H₁.leaf hA hρ)
    obtain rfl := Decode.left_eq dom₂ (H₂.leaf hA hρ)
    obtain rfl := Decode.left_eq dom₃ (H₃.leaf hA hρ)
    simp at hI ⊢
    intro u u' hu
    have k := ih (H₁.cons hA hρ hu.1) (by simpa using cod₁ _ _ hu.1) (by simpa using cod₂ _ _ hu.1)
      (by simpa using cod₃ _ _ hu.1) _ _ (by simpa using hu.2)
    have gd := p.src_good ((cod₃ _ _ hu.1).good H₃.good) ((cod₁ _ _ hu.1).good H₁.good)
    have hI' := hI u u' hu
    simp [hocc, Tm.actDen_of_not_occurs] at hI'
    obtain ⟨h₁, h₂⟩ := Dinf.seq_ne_bot hI'
    have hb := gd.2 _ _ k
    simp at hb
    simp [hocc, Tm.actDen_of_not_occurs, Dinf.seq_of_ne_bot h₁,
      Dinf.seq_of_ne_bot (Dinf.seq_ne_bot h₂).1, Dinf.seq_of_ne_bot hb]
    exact ⟨by simpa using hu.1, by simpa using k⟩
  | @arr _ _ B₁ p B₂ h₁ h₂ ih₁ ih₂ =>
    refine Positive.cancel_or H₁ H₃ (.arr h₁ h₂) hρ hXM hS hU fun hocc => ?_
    have hI := Positive.act_def H₁ H₂ H₃ (.arr h₁ h₂) hρ hf hg hS hT hU (z := z)
    obtain ⟨A₁, G₁, dom₁, cod₁, rfl⟩ := Decode.strict_pi_inv hS
    obtain ⟨A₂, G₂, dom₂, cod₂, rfl⟩ := Decode.strict_pi_inv hT
    obtain ⟨A₃, G₃, dom₃, cod₃, rfl⟩ := Decode.strict_pi_inv hU
    have c₁ := ih₁ hρ dom₁ dom₂ dom₃
    have ad := Positive.act_def H₁ H₂ H₃ h₁ hρ hf hg dom₁ dom₂ dom₃ (z := z)
    have gs := p.src_good (dom₁.good H₁.good) (dom₃.good H₃.good)
    have r₀ := (p.src_good (dom₃.good H₃.good) (dom₁.good H₁.good)).1
    simp at hocc c₁ ad
    intro u u' hu
    have hI' := hI u u' hu
    simp [hocc] at hI' hu
    simp [hocc, Dinf.seq_of_ne_bot (Dinf.seq_ne_bot hI').1]
    have k := fun w w' (r : w ~ w' ∈ₚ p.src A₃ A₁) =>
      ih₂ hρ (by simpa using cod₁ _ _ (Polarity.rel_src _ (c₁ _ _ r) r))
        (by simpa using cod₂ _ _ (dom₂.good H₂.good).1)
        (by simpa using cod₃ _ _ (Polarity.rel_src _ r (c₁ _ _ r))) _ _
        (by simpa using hu _ _ (c₁ _ _ r))
    have gd := p.src_good ((cod₃ _ _ (Polarity.rel_src _ r₀ (c₁ _ _ r₀))).good H₃.good)
      ((cod₁ _ _ (Polarity.rel_src _ (c₁ _ _ r₀) r₀)).good H₁.good)
    intro w w' r
    simpa [Dinf.appNe_seq, Dinf.seq_of_ne_bot (gs.2 _ _ (c₁ _ _ r)), Dinf.seq_of_ne_bot (ad _ _ r),
      Dinf.seq_of_ne_bot (gs.2 _ _ (c₁ _ _ r₀)), Dinf.seq_of_ne_bot (ad _ _ r₀),
      Dinf.seq_of_ne_bot (gd.2 _ _ (k _ _ r₀))] using k w w' r
  | @prod _ _ p B₁ B₂ h₁ h₂ ih₁ ih₂ =>
    refine Positive.cancel_or H₁ H₃ (.prod h₁ h₂) hρ hXM hS hU fun hocc => ?_
    have hI := Positive.act_def H₁ H₂ H₃ (.prod h₁ h₂) hρ hf hg hS hT hU (z := z)
    obtain ⟨A₁, G₁, dom₁, cod₁, rfl⟩ := Decode.strict_sigma_inv hS
    obtain ⟨A₂, G₂, dom₂, cod₂, rfl⟩ := Decode.strict_sigma_inv hT
    obtain ⟨A₃, G₃, dom₃, cod₃, rfl⟩ := Decode.strict_sigma_inv hU
    have c₁ := ih₁ hρ dom₁ dom₂ dom₃
    simp at hocc
    intro u u' hu
    have hI' := hI u u' hu
    simp [hocc] at hI' hu
    obtain ⟨n₁, n₂⟩ := Dinf.seq_ne_bot hI'
    have d₁ := cod₁ _ _ (Polarity.rel_src _ hu.1 (c₁ _ _ hu.1))
    have d₃ := cod₃ _ _ (Polarity.rel_src _ (c₁ _ _ hu.1) hu.1)
    have k := ih₂ hρ (by simpa using d₁) (by simpa using cod₂ _ _ (dom₂.good H₂.good).1)
      (by simpa using d₃) _ _ (by simpa using hu.2)
    have gd := p.src_good (d₃.good H₃.good) (d₁.good H₁.good)
    simpa [hocc, Dinf.seq_of_ne_bot n₁, Dinf.seq_of_ne_bot (Dinf.seq_ne_bot n₂).1,
      Dinf.seq_of_ne_bot ((p.src_good (dom₃.good H₃.good) (dom₁.good H₁.good)).2 _ _ (c₁ _ _ hu.1)),
      Dinf.seq_of_ne_bot (gd.2 _ _ k)] using And.intro (c₁ _ _ hu.1) k


public theorem Sig.Fam.body_act {X Y : I →ₚ PER D∞} {g₁ g₂ : D∞ →ₛ D∞ →ₛ D∞}
    (F₁ : Sig.Fam Δ c I R V₁ x₁ x₂ X) (F₂ : Sig.Fam Δ c I R V₂ y₁ y₂ Y)
    (hg : ∀ d d' u u', d ~ d' ∈ₚ I → u ~ u' ∈ₚ X d → g₁ d u ~ g₂ d' u' ∈ₚ Y d)
    (j : Fin (Δ c).arity) (r : i ~ i' ∈ₚ I)
    (hS : ⊨[V₁] Sig.bodyVal Δ c j x₁ i ∼ Sig.bodyVal Δ c j x₂ i' ∈[k₁] S)
    (hC : ⊨[V₂] Sig.bodyVal Δ c j y₁ i ∼ Sig.bodyVal Δ c j y₂ i' ∈[k₂] C) (hu : u ~ u' ∈ₚ S) :
    Tm.actDen Δ ((Δ c).body j) 1 (∅ ∷ z₁ ∷ i) g₁ u ~
      Tm.actDen Δ ((Δ c).body j) 1 (∅ ∷ z₂ ∷ i') g₂ u' ∈ₚ C := by
  simpa [Polarity.src] using Positive.act F₁ F₂ (Sig.body_positive F₁.wf c j) (F₁.ctx r) hg
    (by simpa [Sig.bodyVal] using hS) (by simpa [Sig.bodyVal] using hC) (z₁ := z₁) (z₂ := z₂)
    u u' hu

public theorem Sig.Fam.body_cancel {X Y M : I →ₚ PER D∞} {f g : D∞ →ₛ D∞ →ₛ D∞}
    (F₁ : Sig.Fam Δ c I R V₁ x₁ x₂ X) (F₂ : Sig.Fam Δ c I R V₂ y₁ y₂ Y)
    (F₃ : Sig.Fam Δ c I R V₃ m₁ m₂ M) (hXM : ∀ d u u', u ~ u' ∈ₚ X d → u ~ u' ∈ₚ M d)
    (hf : ∀ d d' u u', d ~ d' ∈ₚ I → u ~ u' ∈ₚ X d → f d u ~ f d' u' ∈ₚ Y d)
    (hg : ∀ d d' u u', d ~ d' ∈ₚ I → u ~ u' ∈ₚ Y d → g d u ~ g d' u' ∈ₚ M d)
    (hgf : ∀ d d' u u', d ~ d' ∈ₚ I → u ~ u' ∈ₚ X d → g d (f d u) ~ u' ∈ₚ M d)
    (j : Fin (Δ c).arity) (r : i ~ i' ∈ₚ I)
    (hS : ⊨[V₁] Sig.bodyVal Δ c j x₁ i ∼ Sig.bodyVal Δ c j x₂ i' ∈[k₁] S)
    (hT : ⊨[V₂] Sig.bodyVal Δ c j y₁ i ∼ Sig.bodyVal Δ c j y₂ i' ∈[k₂] T)
    (hU : ⊨[V₃] Sig.bodyVal Δ c j m₁ i ∼ Sig.bodyVal Δ c j m₂ i' ∈[k₃] U) (hu : u ~ u' ∈ₚ S) :
    Tm.actDen Δ ((Δ c).body j) 1 (∅ ∷ z ∷ i) g
      (Tm.actDen Δ ((Δ c).body j) 1 (∅ ∷ z ∷ i) f u) ~ u' ∈ₚ U := by
  simpa [Polarity.src] using
    Positive.cancel F₁ F₂ F₃ (Sig.body_positive F₁.wf c j) (F₁.ctx r) hXM hf hg hgf
    (by simpa [Sig.bodyVal] using hS) (by simpa [Sig.bodyVal] using hT)
    (by simpa [Sig.bodyVal] using hU) (z := z) u u' hu

public theorem Sig.fixFam {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) :
    Sig.Fam Δ c (Sig.idx Δ c (Δ.stage c W)) (Sig.recompute Δ c (Δ.stage c W)) W
      (Dinf.strictFam c) (Dinf.strictFam c) (Sig.fix Δ c (Δ.stage c W)) :=
  ⟨Sig.Frame.world hΔ ih hW hc, fun _ _ r =>
    ⟨_, (Sig.Frame.world hΔ ih hW hc).fam (hW.fixed c hc) r⟩⟩

theorem Sig.fix_body {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) (j : Fin (Δ c).arity)
    (r : i ~ i' ∈ₚ Sig.idx Δ c (Δ.stage c W)) :
    ∃ S, ⊨[W] Sig.bodyVal Δ c j (Dinf.strictFam c) i ∼ Sig.bodyVal Δ c j (Dinf.strictFam c) i'
      ∈[Δ[c].level] S :=
  (Sig.Frame.world hΔ ih hW hc).body le_rfl
    (fun _ _ => (Sig.Frame.world hΔ ih hW hc).fam (hW.fixed c hc)) j r

theorem Sig.read_inv {Δ : Sig s} {c : Fin s} {Z : Sig.idx Δ c (Δ.stage c W) →ₚ PER D∞}
    (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    (gZ : GoodFam Z) (hr : Sig.read Δ c (Δ.stage c W) Z i x y)
    (h₀ : i ~ i₀ ∈ₚ Sig.idx Δ c (Δ.stage c W)) (h₁ : i ~ i₁ ∈ₚ Sig.idx Δ c (Δ.stage c W)) :
    ∃ (j : Fin (Δ c).arity) (u u' : D∞) (S : PER D∞), x = Dinf.inj c j u ∧ y = Dinf.inj c j u' ∧
      (⊨[(Δ.stage c W).set c Δ[c].level _ Z] Sig.bodyVal Δ c j (Dinf.strictFam c) i₀ ∼
        Sig.bodyVal Δ c j (Dinf.strictFam c) i₁ ∈[Δ[c].level] S) ∧ u ~ u' ∈ₚ S := by
  obtain ⟨i', j, u, u', r, rfl, rfl, m⟩ := hr
  have F := Sig.Frame.set hΔ ih hW hc gZ
  obtain ⟨_, d₁⟩ := F.body le_rfl (fun _ _ => F.set_fam) j r
  obtain ⟨_, d₂⟩ := F.body le_rfl (fun _ _ => F.set_fam) j h₁
  obtain ⟨S, d⟩ := F.body le_rfl (fun _ _ => F.set_fam) j (PER.trans _ (PER.symm _ h₀) h₁)
  exact ⟨j, u, u', S, rfl, rfl, d,
    by simpa [Decode.per_left d₁ d₂, Decode.per_right d₂ d, Decode.per_eq d] using m⟩

@[expose]
public noncomputable def Sig.recFam {I : PER D∞} (Fx : I →ₚ PER D∞) (W : World) (o : ι)
    (P r : ι → D∞ → D∞ → D∞)
    (hP : ∀ a b i i' v v', i ~ i' ∈ₚ I → v ~ v' ∈ₚ Fx i →
      ∃ k R, ⊨[W] P a i v ∼ P b i' v' ∈[k] R) :
    I →ₚ PER D∞ where
  toFun i :=
    { rel v v' := (v ~ v' ∈ₚ Fx i) ∧ ∀ a b i₀ i₁, i ~ i₀ ∈ₚ I → i ~ i₁ ∈ₚ I →
        r a i₀ v ~ r b i₁ v' ∈ₚ Decode.per W (P a i₀ v) (P b i₁ v')
      sym := by
        constructor
        intro v v' hv
        refine ⟨(Fx i).symm hv.1, fun a b i₀ i₁ h₀ h₁ => ?_⟩
        obtain ⟨_, _, d⟩ := hP b a i₁ i₀ _ _ (I.trans (I.symm h₁) h₀) (Fx.congr h₁ ▸ hv.1)
        simpa [Decode.per_eq d.symm] using PER.symm _ (Decode.per_eq d ▸ hv.2 b a i₁ i₀ h₁ h₀)
      tra := by
        constructor
        intro v v' v'' hv hv'
        refine ⟨(Fx i).trans hv.1 hv'.1, fun a b i₀ i₁ h₀ h₁ => ?_⟩
        obtain ⟨_, _, D₁⟩ := hP a o i₀ i _ _ (I.symm h₀) (Fx.congr h₀ ▸ hv.1)
        obtain ⟨_, _, D₂⟩ := hP o b i i₁ _ _ h₁ hv'.1
        obtain ⟨_, _, D₃⟩ := hP a b i₀ i₁ _ _ (I.trans (I.symm h₀) h₁)
          (Fx.congr h₀ ▸ (Fx i).trans hv.1 hv'.1)
        obtain rfl := Decode.left_eq D₁ D₃
        obtain rfl := Decode.mid_eq D₁ D₂
        simpa [Decode.per_eq D₃] using
          PER.trans _ (Decode.per_eq D₁ ▸ hv.2 a o i₀ i h₀ (I.refl_left h₀))
            (Decode.per_eq D₂ ▸ hv'.2 o b i i₁ (I.refl_left h₀) h₁) }
  respCarrier _ _ _ := rfl
  respRelation _ _ hd := by
    show _ = _
    ext v v'
    constructor
    · rintro ⟨x, y⟩
      refine ⟨?_, fun a b i₀ i₁ h₀ h₁ => y a b i₀ i₁ (I.trans hd h₀) (I.trans hd h₁)⟩
      simpa [Fx.congr hd] using x
    · rintro ⟨x, y⟩
      refine ⟨?_, fun a b i₀ i₁ h₀ h₁ =>
        y a b i₀ i₁ (I.trans (I.symm hd) h₀) (I.trans (I.symm hd) h₁)⟩
      simpa [Fx.congr hd] using x

public theorem Sig.recFam_good {I : PER D∞} {Fx : I →ₚ PER D∞} {o : ι} {P r : ι → D∞ → D∞ → D∞}
    {hP : ∀ a b i i' v v', i ~ i' ∈ₚ I → v ~ v' ∈ₚ Fx i → ∃ k R, ⊨[W] P a i v ∼ P b i' v' ∈[k] R}
    (hW : W.Good) (hF : GoodFam Fx) (hr : ∀ a i, r a i Dinf.ne = Dinf.ne) :
    GoodFam (Sig.recFam Fx W o P r hP) := by
  intro i hi
  refine ⟨?_, fun x y h => (hF i hi).2 x y (show _ ∧ _ from h).1⟩
  change (Dinf.ne ~ Dinf.ne ∈ₚ Fx i) ∧ _
  refine ⟨(hF i hi).1, fun a b i₀ i₁ h₀ h₁ => ?_⟩
  obtain ⟨_, _, d⟩ := hP a b i₀ i₁ _ _ (I.trans (I.symm h₀) h₁) (Fx.congr h₀ ▸ (hF i hi).1)
  simpa [hr, Decode.per_eq d] using d.ne_mem hW

theorem Sig.recFam_closed {Δ : Sig s} {c : Fin s} {o : ι} {P r : ι → D∞ → D∞ → D∞}
    {hP : ∀ a b i i' v v', i ~ i' ∈ₚ Sig.idx Δ c (Δ.stage c W) →
      v ~ v' ∈ₚ Sig.fix Δ c (Δ.stage c W) i → ∃ k R, ⊨[W] P a i v ∼ P b i' v' ∈[k] R}
    (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt)) (hW : Δ.Admissible k W) (hc : c.val < k)
    (gZ : GoodFam (Sig.recFam (Sig.fix Δ c (Δ.stage c W)) W o P r hP))
    (h : ∀ a b i₀ i₁ (j : Fin (Δ c).arity) u u' S, i₀ ~ i₁ ∈ₚ Sig.idx Δ c (Δ.stage c W) →
      (⊨[(Δ.stage c W).set c Δ[c].level _ (Sig.recFam (Sig.fix Δ c (Δ.stage c W)) W o P r hP)]
        Sig.bodyVal Δ c j (Dinf.strictFam c) i₀ ∼ Sig.bodyVal Δ c j (Dinf.strictFam c) i₁
          ∈[Δ[c].level] S) → u ~ u' ∈ₚ S →
      r a i₀ (Dinf.inj c j u) ~ r b i₁ (Dinf.inj c j u') ∈ₚ
        Decode.per W (P a i₀ (Dinf.inj c j u)) (P b i₁ (Dinf.inj c j u'))) :
    Sig.Closed Δ c (Δ.stage c W) (Sig.recFam (Sig.fix Δ c (Δ.stage c W)) W o P r hP) := by
  intro i x y hr
  refine ⟨Sig.fix_closed hΔ ih hW hc i x y
    (Sig.read_mono hΔ ih hW hc gZ (Sig.fix_good _ _ _) (fun _ _ _ h => h.1) i x y hr),
    fun a b i₀ i₁ h₀ h₁ => ?_⟩
  obtain ⟨j, u, u', S, rfl, rfl, d, m⟩ := Sig.read_inv hΔ ih hW hc gZ hr h₀ h₁
  exact h a b i₀ i₁ j u u' S (PER.trans _ (PER.symm _ h₀) h₁) d m

public theorem Sig.methodsVal_ne_bot {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)}
    (h : ∀ j, ⟦ Δ ∣ e j ⟧ᵈ (ρ ∷ Dinf.ne ∷ Dinf.ne) ≠ ⊥) : Sig.methodsVal Δ hk c e ρ ≠ ⊥ := by
  simp [Sig.methodsVal, Dinf.methodsTest, Dinf.seqFin_of_ne_bot h]

theorem Sig.recFn_eq_recVal {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)}
    (hm : Sig.methodsVal Δ hk c e ρ ≠ ⊥) (hd : d ≠ ⊥) (hx : x ≠ ⊥) :
    Sig.recFn Δ hk c e ρ d x = Sig.recVal Δ hk c e ρ d x := by
  simp [Sig.recFn_apply, Dinf.seq_of_ne_bot hm, Dinf.seq_of_ne_bot hd, Dinf.seq_of_ne_bot hx]

public structure Sig.ElimData (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (Γ : Ctx k n) (P : Tm k (n + 2))
    (ℓ : Nat) (e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (W : World)
    (ρ : Bool → ValEnv n) : Prop where
  wf : ⊢ Δ
  sound : Δ.Sound (Fin.castLE hk c) (le_of_lt (Fin.castLE hk c).isLt)
  adm : Δ.Admissible k W
  models : ∀ a b, Δ ⊨[W] ρ a ≡ ρ b ∶ Γ
  motive : Δ ∣ Γ ∷ (Δ.prefix hk)[c].indexTy ∷ μ c # 0 ⊨[W] P ≡ P ∶ 𝓤 ℓ
  methods : ∀ a b j, Δ ∣ Γ ∷ (Δ.prefix hk)[c].indexTy ∷
    ((Δ.prefix hk)[c].body j [/ ⇡ ((Δ.prefix hk)[c].total P) , # 0 ]) ⊨[W]
    e a j ≡ e b j ∶ (Δ.prefix hk)[c].methodTy j P

public theorem Sig.ElimData.index (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) :
    ⊨[W] Sig.indexVal Δ (Fin.castLE hk c) ∼ Sig.indexVal Δ (Fin.castLE hk c)
      ∈[Δ[Fin.castLE hk c].level] Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) :=
  h.sound.index h.wf h.adm c.isLt

theorem Sig.ElimData.ne_idx (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) :
    Dinf.ne ~ Dinf.ne ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) :=
  h.index.ne_mem h.adm.good

theorem Sig.ElimData.mu_dec (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) (a b : Bool)
    (r : i ~ i' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) :
    ⊨[W] ⟦ Δ ∣ μ c # 0 ⟧ᵈ (ρ a ∷ i) ∼ ⟦ Δ ∣ μ c # 0 ⟧ᵈ (ρ b ∷ i') ∈[Δ[Fin.castLE hk c].level]
      Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) i := by
  simpa using Decode.seq_both (h.index.ne_bot h.adm.good r)
    (Decode.mu (h.adm.fixed (Fin.castLE hk c) c.isLt) le_rfl r)

public theorem Sig.ElimData.motive_dec (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) (a b : Bool)
    (r : i ~ i' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (x : v ~ v' ∈ₚ Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) i) :
    ∃ R, ⊨[W] ⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ i ∷ v) ∼ ⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ i' ∷ v') ∈[ℓ] R :=
  (h.motive.types (((h.models a b).cons (by simpa [Sig.eval_indexTy] using h.index) r).cons
    (h.mu_dec a b r) x)).1

theorem Sig.ElimData.motive_max (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) (a b : Bool)
    (r : i ~ i' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (x : v ~ v' ∈ₚ Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) i) :
    ∃ R, ⊨[W] ⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ i ∷ v) ∼ ⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ i' ∷ v')
      ∈[max Δ[Fin.castLE hk c].level ℓ] R :=
  have ⟨R, d⟩ := h.motive_dec a b r x
  ⟨R, d.cumul (le_max_right _ ℓ)⟩

theorem Sig.ElimData.sigma_ne (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) (g : Bool) :
    ⟦ Δ ∣ Σ̶ (μ c # 0) P ⟧ᵈ (ρ g ∷ Dinf.ne) ≠ ⊥ :=
  (Decode.sigma_eval h.adm.good ((h.mu_dec g g h.ne_idx).cumul (le_max_left _ ℓ))
    fun _ _ => h.motive_max g g h.ne_idx).choose_spec.1.left_ne_bot.1

public theorem Sig.ElimData.total (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) (a b : Bool)
    (r : d ~ d' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) :
    ∃ F : Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) d →ₚ PER D∞,
      (⊨[W] Dinf.appNe (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ a)) d ∼
        Dinf.appNe (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ b)) d' ∈[max Δ[Fin.castLE hk c].level ℓ]
          SigmaRel Dinf.fstNe Dinf.sndNe _ F) ∧
      ∀ x y p q, x ~ y ∈ₚ Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) d →
        (Dinf.pair x p ~ Dinf.pair y q ∈ₚ SigmaRel Dinf.fstNe Dinf.sndNe _ F ↔
          p ~ q ∈ₚ Decode.per W (⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ d ∷ x)) (⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ d' ∷ y))) := by
  obtain ⟨F, dS, hF⟩ := Decode.sigma_eval h.adm.good ((h.mu_dec a b r).cumul (le_max_left _ ℓ))
    fun _ _ => h.motive_max a b r
  refine ⟨F, ?_, fun x y p q rx => ?_⟩
  · have ha := h.sigma_ne a
    have hb := h.sigma_ne b
    simp [Decl.total, Sig.decl_code] at ha hb dS ⊢
    simpa [ha, hb] using dS
  · obtain ⟨R, d⟩ := h.motive_dec a b r rx
    obtain rfl := hF x y _ _ rx d
    simp [Decode.per_eq d, rx]

theorem Sig.ElimData.decodes (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) :
    Decodes W (Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
      (Dinf.appNe (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ false)))
      (Dinf.appNe (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ false))) := fun _ _ r =>
  have ⟨_, d, _⟩ := h.total false false r
  ⟨_, _, d⟩

public noncomputable def Sig.ElimData.tot (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) :
    Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) →ₚ PER D∞ :=
  h.decodes.fam

public theorem Sig.ElimData.tot_dec (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) (a b : Bool)
    (r : d ~ d' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) :
    ⊨[W] Dinf.appNe (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ a)) d ∼
      Dinf.appNe (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ b)) d' ∈[max Δ[Fin.castLE hk c].level ℓ]
        h.tot d := by
  obtain ⟨_, e, -⟩ := h.total a b r
  obtain ⟨_, e₀, -⟩ := h.total false a (PER.refl_left _ r)
  obtain ⟨_, e₁, -⟩ := h.total false false (PER.refl_left _ r)
  simpa [Sig.ElimData.tot, Decodes.fib_eq h.decodes (PER.refl_left _ r) e₁, Decode.left_eq e₁ e₀,
    Decode.mid_eq e₀ e] using e

public theorem Sig.ElimData.tot_fib (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) (a b : Bool)
    (r : d ~ d' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (hx : x ~ y ∈ₚ Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) d) :
    Dinf.pair x p ~ Dinf.pair y q ∈ₚ h.tot d ↔
      p ~ q ∈ₚ Decode.per W (⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ d ∷ x)) (⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ d' ∷ y)) := by
  obtain ⟨_, e, hR⟩ := h.total a b r
  simpa [Decode.left_eq (h.tot_dec a b r) e] using hR x y p q hx

theorem Sig.ElimData.tot_fst (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) :
    ∀ d d' x y, d ~ d' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) →
      x ~ y ∈ₚ h.tot d →
        Dinf.fstFn d x ~ Dinf.fstFn d' y ∈ₚ
          Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) d :=
  fun _ _ _ _ r hx => by
    obtain ⟨_, dd, -⟩ := h.total false false (PER.refl_left _ r)
    simp [Sig.ElimData.tot, Decodes.fib_eq h.decodes (PER.refl_left _ r) dd] at hx
    simpa [Dinf.fstFn] using hx.1

@[expose]
public noncomputable def Sig.ElimData.pred (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) :
    Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) →ₚ PER D∞ :=
  Sig.recFam (Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) W false
    (fun a i v => ⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ i ∷ v)) (fun a i v => Sig.recVal Δ hk c (e a) (ρ a) i v)
    fun a b _ _ _ _ r x => have ⟨R, d⟩ := h.motive_dec a b r x; ⟨ℓ, R, d⟩

public theorem Sig.ElimData.pred_good (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) : GoodFam h.pred :=
  Sig.recFam_good h.adm.good (Sig.fix_good _ _ _) fun _ _ => Sig.recVal_ne ..

public theorem Sig.ElimData.predFam (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) :
    Sig.Fam Δ (Fin.castLE hk c) (Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
      (Sig.recompute Δ c (Δ.stage (Fin.castLE hk c) W))
      ((Δ.stage (Fin.castLE hk c) W).set (Fin.castLE hk c) Δ[Fin.castLE hk c].level _ h.pred)
      (Dinf.strictFam c) (Dinf.strictFam c) h.pred :=
  (Sig.Frame.set h.wf h.sound h.adm c.isLt h.pred_good).setFam

public theorem Sig.ElimData.totFam (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) (a b : Bool) :
    Sig.Fam Δ (Fin.castLE hk c) (Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
      (Sig.recompute Δ c (Δ.stage (Fin.castLE hk c) W)) W
      (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ a)) (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ b)) h.tot :=
  ⟨Sig.Frame.world h.wf h.sound h.adm c.isLt, fun _ _ r => ⟨_, h.tot_dec a b r⟩⟩

public theorem Sig.ElimData.body_tot (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ)
    (j : Fin (Δ (Fin.castLE hk c)).arity) (a b : Bool)
    (r : i ~ i' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) :
    ⊨[W] Sig.bodyVal Δ (Fin.castLE hk c) j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ a)) i ∼
      Sig.bodyVal Δ (Fin.castLE hk c) j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ b)) i'
        ∈[max Δ[Fin.castLE hk c].level ℓ] Decode.per W
          (Sig.bodyVal Δ (Fin.castLE hk c) j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ a)) i)
          (Sig.bodyVal Δ (Fin.castLE hk c) j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ b)) i') := by
  obtain ⟨_, d⟩ := (h.totFam a b).body (le_max_left _ ℓ) (fun _ _ r => h.tot_dec a b r) j r
  exact Decode.per_eq d ▸ d

theorem Sig.ElimData.arg_models (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ)
    (j : Fin (Δ.prefix hk)[c].arity) (a b : Bool)
    (r : i ~ i' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (x : v ~ v' ∈ₚ Decode.per W
      (Sig.bodyVal Δ (Fin.castLE hk c) j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ a)) i)
      (Sig.bodyVal Δ (Fin.castLE hk c) j (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ b)) i')) :
    Δ ⊨[W] ρ a ∷ i ∷ v ≡ ρ b ∷ i' ∷ v' ∶ Γ ∷ (Δ.prefix hk)[c].indexTy ∷
      ((Δ.prefix hk)[c].body j [/ ⇡ ((Δ.prefix hk)[c].total P) , # 0 ]) :=
  ((h.models a b).cons (by simpa [Sig.eval_indexTy] using h.index) r).cons
    (by rw [Sig.eval_argTotal, Sig.eval_argTotal]; exact h.body_tot j a b r) x

public theorem Sig.ElimData.methods_def (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) (a : Bool) :
    Sig.methodsVal Δ hk c (e a) (ρ a) ≠ ⊥ :=
  Sig.methodsVal_ne_bot fun j => ((h.methods a a j).ne_bot h.adm.good
    (h.arg_models j a a h.ne_idx ((h.body_tot j a a h.ne_idx).ne_mem h.adm.good))).1

theorem Sig.ElimData.pred_rec (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) (a : Bool)
    (r : d ~ d' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (hx : x ~ y ∈ₚ h.pred d) :
    Sig.recFn Δ hk c (e a) (ρ a) d x = Sig.recVal Δ hk c (e a) (ρ a) d x ∧ x ≠ ⊥ ∧
      Sig.recVal Δ hk c (e a) (ρ a) d x ≠ ⊥ := by
  have hx₀ := (Sig.fix_good _ _ _ d (PER.refl_left _ r)).2 _ _ hx.1
  exact ⟨Sig.recFn_eq_recVal (h.methods_def a) (h.index.ne_bot h.adm.good r).1 hx₀, hx₀,
    Decode.per_ne_bot h.adm.good (hx.2 a a d d (PER.refl_left _ r) (PER.refl_left _ r))⟩

theorem Sig.ElimData.sect (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) (a b : Bool) :
    ∀ d d' x y, d ~ d' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) →
      x ~ y ∈ₚ h.pred d → Dinf.sectionFn (Sig.recFn Δ hk c (e a) (ρ a)) d x ~
        Dinf.sectionFn (Sig.recFn Δ hk c (e b) (ρ b)) d' y ∈ₚ h.tot d := fun d d' _ _ r hx => by
  obtain ⟨ea, nx, na⟩ := h.pred_rec a (PER.refl_left _ r) hx
  obtain ⟨eb, ny, nb⟩ := h.pred_rec b (PER.refl_right _ r) (h.pred.congr r ▸ PER.refl_right _ hx)
  simpa [Dinf.sectionFn, ea, eb, Dinf.seq_of_ne_bot nx, Dinf.seq_of_ne_bot ny,
    Dinf.seq_of_ne_bot na, Dinf.seq_of_ne_bot nb] using
    (h.tot_fib a b r hx.1).2 (hx.2 a b d d' (PER.refl_left _ r) r)

theorem Sig.ElimData.fst_sect (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) (a : Bool) :
    ∀ d d' x y, d ~ d' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) →
      x ~ y ∈ₚ h.pred d → Dinf.fstFn d (Dinf.sectionFn (Sig.recFn Δ hk c (e a) (ρ a)) d x) ~ y
        ∈ₚ Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) d := fun _ _ _ _ r hx => by
  obtain ⟨ea, nx, na⟩ := h.pred_rec a (PER.refl_left _ r) hx
  simpa [Dinf.fstFn, Dinf.sectionFn, ea, Dinf.seq_of_ne_bot nx, Dinf.seq_of_ne_bot na] using hx.1

public theorem Sig.ElimData.closed (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ) :
    Sig.Closed Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) h.pred :=
  Sig.recFam_closed h.wf h.sound h.adm c.isLt h.pred_good fun a b i₀ i₁ j u u' _ r dG m => by
    have hF := Sig.fixFam h.wf h.sound h.adm c.isLt
    obtain ⟨_, dM⟩ := Sig.fix_body h.wf h.sound h.adm c.isLt j r
    have dn := h.predFam.body_cancel (h.totFam a b) hF (fun _ _ _ hx => hx.1) (h.sect a a)
      h.tot_fst (h.fst_sect a) j r dG (h.body_tot j a b r) dM m (z := Dinf.strictFam c)
    obtain ⟨_, R, dm, xm⟩ := h.methods a b j _ _ (h.arg_models j a b r
      (h.predFam.body_act (h.totFam a b) (h.sect a b) j r dG (h.body_tot j a b r) m
        (z₁ := Dinf.strictFam c) (z₂ := Dinf.strictFam c)))
    obtain ⟨_, e₁⟩ := h.motive_dec a b r (Sig.fix_intro h.wf h.sound h.adm c.isLt j r dM dn)
    obtain ⟨_, e₂⟩ := h.motive_dec a b r (Sig.fix_intro h.wf h.sound h.adm c.isLt j r dM
      (h.predFam.body_mono hF (fun _ _ _ hx => hx.1) j r dG dM _ _ m))
    simp [Sig.eval_methodTy Δ hk c j P (ρ a),
      Dinf.seq_of_ne_bot ((dM.good h.adm.good).2 _ _ dn)] at dm
    obtain rfl := Decode.left_eq dm e₁
    obtain rfl := Decode.right_eq e₁ e₂
    simp at e₂
    simpa [Sig.recVal_fix Δ hk c (e a) (ρ a) j i₀ u, Sig.recVal_fix Δ hk c (e b) (ρ b) j i₁ u',
      Decode.per_eq e₂] using xm

public theorem Sig.ElimData.induction (h : Sig.ElimData Δ hk c Γ P ℓ e W ρ)
    (r : i ~ i' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (x : v ~ v' ∈ₚ Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) i) (a b : Bool) :
    Sig.recVal Δ hk c (e a) (ρ a) i v ~ Sig.recVal Δ hk c (e b) (ρ b) i' v' ∈ₚ
      Decode.per W (⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ i ∷ v)) (⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ i' ∷ v')) :=
  (show _ ∧ _ from Sig.fix_le _ _ _ h.pred_good h.closed i x).2 a b i i' (PER.refl_left _ r) r

public theorem Sig.ElimData.ofPair {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e₁ e₂ : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (hΔ : ⊢ Δ)
    (ih : Δ.Sound (Fin.castLE hk c) (le_of_lt (Fin.castLE hk c).isLt))
    (hW : Δ.Admissible k W) (hρ : Δ ⊨[W] ρ₁ ≡ ρ₂ ∶ Γ)
    (vP : Δ ∣ Γ ∷ (Δ.prefix hk)[c].indexTy ∷ μ c # 0 ⊨[W] P ≡ P ∶ 𝓤 ℓ)
    (ve : ∀ j, Δ ∣ Γ ∷ (Δ.prefix hk)[c].indexTy ∷
      ((Δ.prefix hk)[c].body j [/ ⇡ ((Δ.prefix hk)[c].total P) , # 0 ]) ⊨[W]
      e₁ j ≡ e₂ j ∶ (Δ.prefix hk)[c].methodTy j P) :
    Δ.ElimData hk c Γ P ℓ (fun a => cond a e₂ e₁) W (fun a => cond a ρ₂ ρ₁) where
  wf := hΔ
  sound := ih
  adm := hW
  models a b := by
    cases a <;> cases b
    · exact hρ.refl_left
    · exact hρ
    · exact hρ.symm
    · exact hρ.symm.refl_left
  motive := vP
  methods a b j := by
    cases a <;> cases b
    · exact (ve j).trans (ve j).symm
    · exact ve j
    · exact (ve j).symm
    · exact (ve j).symm.trans (ve j)

@[expose]
public def Sig.etaMethods (Δ : Sig s) (hk : k ≤ s) (c : Fin k) :
    Fin (Δ.prefix hk)[c].arity → Tm k (n + 2) :=
  fun κ => Tm.ctor c κ ((Δ.prefix hk)[c].down κ # 1 # 0)

public theorem Sig.eval_etaMethods (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (κ : Fin (Δ.prefix hk)[c].arity) (ρ : ValEnv n) (d v : D∞) :
    ⟦ Δ ∣ Sig.etaMethods Δ hk c κ ⟧ᵈ (ρ ∷ d ∷ v) =
      Tm.actDen Δ ((Δ (Fin.castLE hk c)).body κ) 1 (∅ ∷ Dinf.strictFam c ∷ d) Dinf.fstFn v ⨾
        Dinf.inj c κ (Tm.actDen Δ ((Δ (Fin.castLE hk c)).body κ) 1 (∅ ∷ Dinf.strictFam c ∷ d)
          Dinf.fstFn v) := by
  simp [Sig.etaMethods, Sig.eval_down]

@[expose]
public noncomputable def Dinf.etaTot (c : Nat) : D∞ :=
  Dinf.lam (ƛₛ d ↦ Dinf.sigma (Dinf.mu c d) (ƛₛ _ ↦ Dinf.mu c d))

theorem Sig.eta_tot {Δ : Sig s} {c : Fin s} (hW : Δ.Admissible k W) (hc : c.val < k)
    (r : d ~ d' ∈ₚ Sig.idx Δ c (Δ.stage c W)) :
    ⊨[W] Dinf.appNe (Dinf.etaTot c) d ∼ Dinf.appNe (Dinf.etaTot c) d' ∈[Δ[c].level]
      SigmaRel Dinf.fstNe Dinf.sndNe (Sig.fix Δ c (Δ.stage c W) d)
        (PERRespND.const _ (Sig.fix Δ c (Δ.stage c W) d)) := by
  have m := Decode.mu (hW.fixed c hc) le_rfl r
  simp [Dinf.etaTot]
  exact DecodeAt.sigma m fun _ _ _ => m

theorem Sig.eta_decodes {Δ : Sig s} {c : Fin s} (hW : Δ.Admissible k W) (hc : c.val < k) :
    Decodes W (Sig.idx Δ c (Δ.stage c W)) (Dinf.appNe (Dinf.etaTot c))
      (Dinf.appNe (Dinf.etaTot c)) :=
  fun _ _ r => ⟨_, _, Sig.eta_tot hW hc r⟩

theorem Sig.eta_fam {Δ : Sig s} {c : Fin s} (hW : Δ.Admissible k W) (hc : c.val < k)
    (r : d ~ d' ∈ₚ Sig.idx Δ c (Δ.stage c W)) :
    ⊨[W] Dinf.appNe (Dinf.etaTot c) d ∼ Dinf.appNe (Dinf.etaTot c) d' ∈[Δ[c].level]
      (Sig.eta_decodes hW hc).fam d :=
  Decodes.fib_eq _ r (Sig.eta_tot hW hc r) ▸ Sig.eta_tot hW hc r

theorem Sig.etaTotFam {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) :
    Sig.Fam Δ c (Sig.idx Δ c (Δ.stage c W)) (Sig.recompute Δ c (Δ.stage c W)) W
      (Dinf.etaTot c) (Dinf.etaTot c) (Sig.eta_decodes hW hc).fam :=
  ⟨Sig.Frame.world hΔ ih hW hc, fun _ _ r =>
    ⟨_, Sig.eta_fam hW hc r⟩⟩

theorem Sig.eta_body {Δ : Sig s} {c : Fin s} (hΔ : ⊢ Δ) (ih : Δ.Sound c (le_of_lt c.isLt))
    (hW : Δ.Admissible k W) (hc : c.val < k) (j : Fin (Δ c).arity)
    (r : i ~ i' ∈ₚ Sig.idx Δ c (Δ.stage c W)) :
    ∃ S, ⊨[W] Sig.bodyVal Δ c j (Dinf.etaTot c) i ∼ Sig.bodyVal Δ c j (Dinf.etaTot c) i'
      ∈[Δ[c].level] S :=
  (Sig.etaTotFam hΔ ih hW hc).body le_rfl
    (fun _ _ => Sig.eta_fam hW hc) j r

theorem Sig.eta_fst {Δ : Sig s} {c : Fin s} (hW : Δ.Admissible k W) (hc : c.val < k) :
    ∀ d d' x y, d ~ d' ∈ₚ Sig.idx Δ c (Δ.stage c W) → x ~ y ∈ₚ (Sig.eta_decodes hW hc).fam d →
      Dinf.fstFn d x ~ Dinf.fstFn d' y ∈ₚ Sig.fix Δ c (Δ.stage c W) d := fun _ _ _ _ r hx => by
  simp [Decodes.fib_eq _ (PER.refl_left _ r) (Sig.eta_tot hW hc (PER.refl_left _ r))] at hx
  exact hx.1

public theorem Sig.etaMethods_def {Δ : Sig s} {hk : k ≤ s} {c : Fin k} (hΔ : ⊢ Δ)
    (ih : Δ.Sound (Fin.castLE hk c) (le_of_lt (Fin.castLE hk c).isLt))
    (hW : Δ.Admissible k W) (ρ : ValEnv n) :
    Sig.methodsVal Δ hk c (Sig.etaMethods Δ hk c) ρ ≠ ⊥ :=
  Sig.methodsVal_ne_bot fun κ => by
    have r := (ih.index hΔ hW c.isLt).ne_mem hW.good
    obtain ⟨_, dY⟩ := Sig.eta_body hΔ ih hW c.isLt κ r
    obtain ⟨_, dM⟩ := Sig.fix_body hΔ ih hW c.isLt κ r
    have h := (Sig.etaTotFam hΔ ih hW c.isLt).body_act (Sig.fixFam hΔ ih hW c.isLt)
      (Sig.eta_fst hW c.isLt) κ r dY dM (dY.good hW.good).1
      (z₁ := Dinf.strictFam c) (z₂ := Dinf.strictFam c)
    simp [Sig.eval_etaMethods, Dinf.seq_of_ne_bot ((dM.good hW.good).2 _ _ h)]

@[expose]
public noncomputable def Sig.etaFam (Δ : Sig s) (hk : k ≤ s) (c : Fin k)
    (hW : Δ.Admissible k W) (ρ : Bool → ValEnv n) :
    Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) →ₚ PER D∞ :=
  Sig.recFam (Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) W none
    (fun _ i _ => Dinf.mu c i)
    (fun a i v => a.elim v fun b => Sig.recVal Δ hk c (Sig.etaMethods Δ hk c) (ρ b) i v)
    fun _ _ _ _ _ _ r _ => ⟨_, _, Decode.mu (hW.fixed (Fin.castLE hk c) c.isLt) le_rfl r⟩

public theorem Sig.etaFam_good {Δ : Sig s} {hk : k ≤ s} {c : Fin k} (hW : Δ.Admissible k W)
    (ρ : Bool → ValEnv n) : GoodFam (Δ.etaFam hk c hW ρ) :=
  Sig.recFam_good hW.good (Sig.fix_good _ _ _) fun a _ => by
    cases a with
    | none => rfl
    | some b => exact Sig.recVal_ne ..

theorem Sig.eta_rec {Δ : Sig s} {hk : k ≤ s} {c : Fin k} (hΔ : ⊢ Δ)
    (ih : Δ.Sound (Fin.castLE hk c) (le_of_lt (Fin.castLE hk c).isLt))
    (hW : Δ.Admissible k W) (ρ : Bool → ValEnv n) (g : Bool)
    (r : d ~ d' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (hx : x ~ y ∈ₚ Δ.etaFam hk c hW ρ d) :
    Sig.recFn Δ hk c (Sig.etaMethods Δ hk c) (ρ g) d x =
      Sig.recVal Δ hk c (Sig.etaMethods Δ hk c) (ρ g) d x ∧ x ≠ ⊥ ∧
      Sig.recVal Δ hk c (Sig.etaMethods Δ hk c) (ρ g) d x ≠ ⊥ := by
  have hx₀ := (Sig.fix_good _ _ _ d (PER.refl_left _ r)).2 _ _ hx.1
  exact ⟨Sig.recFn_eq_recVal (Sig.etaMethods_def hΔ ih hW _)
    ((ih.index hΔ hW c.isLt).ne_bot hW.good r).1 hx₀, hx₀,
    Decode.per_ne_bot hW.good (hx.2 (some g) (some g) d d (PER.refl_left _ r) (PER.refl_left _ r))⟩

theorem Sig.eta_sect {Δ : Sig s} {hk : k ≤ s} {c : Fin k} (hΔ : ⊢ Δ)
    (ih : Δ.Sound (Fin.castLE hk c) (le_of_lt (Fin.castLE hk c).isLt))
    (hW : Δ.Admissible k W) (ρ : Bool → ValEnv n) (g : Bool) :
    ∀ d d' x y, d ~ d' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) →
      x ~ y ∈ₚ Δ.etaFam hk c hW ρ d →
        Dinf.sectionFn (Sig.recFn Δ hk c (Sig.etaMethods Δ hk c) (ρ g)) d x ~
          Dinf.sectionFn (Sig.recFn Δ hk c (Sig.etaMethods Δ hk c) (ρ g)) d' y ∈ₚ
            (Sig.eta_decodes (c := Fin.castLE hk c) hW c.isLt).fam d := fun d d' _ _ r hx => by
  obtain ⟨ex, nx, -⟩ := Sig.eta_rec hΔ ih hW ρ g r hx
  obtain ⟨ey, ny, -⟩ := Sig.eta_rec hΔ ih hW ρ g (PER.refl_right _ r)
    ((Δ.etaFam hk c hW ρ).congr r ▸ PER.refl_right _ hx)
  have hs := hx.2 (some g) (some g) d d' (PER.refl_left _ r) r
  simp [Decode.per_eq (Decode.mu (hW.fixed (Fin.castLE hk c) c.isLt) le_rfl r :
    ⊨[W] Dinf.mu c d ∼ Dinf.mu c d' ∈[_] _)] at hs
  have gd := Sig.fix_good _ _ _ d (PER.refl_left _ r)
  simp [Decodes.fib_eq _ (PER.refl_left _ r) (Sig.eta_tot hW c.isLt (PER.refl_left _ r)),
    Dinf.sectionFn, ex, ey, Dinf.seq_of_ne_bot nx, Dinf.seq_of_ne_bot ny,
    Dinf.seq_of_ne_bot (gd.2 _ _ hs), Dinf.seq_of_ne_bot (gd.ne_bot_right hs), hx.1]
  exact hs

theorem Sig.eta_fst_sect {Δ : Sig s} {hk : k ≤ s} {c : Fin k} (hΔ : ⊢ Δ)
    (ih : Δ.Sound (Fin.castLE hk c) (le_of_lt (Fin.castLE hk c).isLt))
    (hW : Δ.Admissible k W) (ρ : Bool → ValEnv n) (g : Bool) :
    ∀ d d' x y, d ~ d' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) →
      x ~ y ∈ₚ Δ.etaFam hk c hW ρ d →
        Dinf.fstFn d (Dinf.sectionFn (Sig.recFn Δ hk c (Sig.etaMethods Δ hk c) (ρ g)) d x) ~ y
          ∈ₚ Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) d :=
  fun _ _ _ _ r hx => by
    obtain ⟨ex, nx, nr⟩ := Sig.eta_rec hΔ ih hW ρ g r hx
    simpa [Dinf.fstFn, Dinf.sectionFn, ex, Dinf.seq_of_ne_bot nx, Dinf.seq_of_ne_bot nr] using hx.1

theorem Sig.eta_elim {Δ : Sig s} {hk : k ≤ s} {c : Fin k} (hΔ : ⊢ Δ)
    (ih : Δ.Sound (Fin.castLE hk c) (le_of_lt (Fin.castLE hk c).isLt))
    (hW : Δ.Admissible k W) (ρ : Bool → ValEnv n) (a : Option Bool)
    (j : Fin (Δ (Fin.castLE hk c)).arity)
    (r : i ~ i' ∈ₚ Sig.idx Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (dG : ⊨[(Δ.stage (Fin.castLE hk c) W).set (Fin.castLE hk c) Δ[Fin.castLE hk c].level _
      (Δ.etaFam hk c hW ρ)] Sig.bodyVal Δ (Fin.castLE hk c) j (Dinf.strictFam (Fin.castLE hk c)) i ∼
        Sig.bodyVal Δ (Fin.castLE hk c) j (Dinf.strictFam (Fin.castLE hk c)) i' ∈[K] S)
    (m : v ~ v' ∈ₚ S) :
    a.elim (Dinf.inj c j v) (fun g => Sig.recVal Δ hk c (Sig.etaMethods Δ hk c) (ρ g) i
      (Dinf.inj c j v)) ~ Dinf.inj c j v' ∈ₚ
        Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) i := by
  have hG := (Sig.Frame.set hΔ ih hW c.isLt (Sig.etaFam_good hW ρ)).setFam
  have hF := Sig.fixFam hΔ ih hW c.isLt
  obtain ⟨_, dM⟩ := Sig.fix_body hΔ ih hW c.isLt j r
  cases a with
  | none =>
    exact Sig.fix_intro hΔ ih hW c.isLt j r dM
      (hG.body_mono hF (fun _ _ _ hx => hx.1) j r dG dM _ _ m)
  | some g =>
    obtain ⟨_, dY⟩ := Sig.eta_body hΔ ih hW c.isLt j r
    have dn := hG.body_cancel (Sig.etaTotFam hΔ ih hW c.isLt) hF (fun _ _ _ hx => hx.1)
      (Sig.eta_sect hΔ ih hW ρ g) (Sig.eta_fst hW c.isLt) (Sig.eta_fst_sect hΔ ih hW ρ g) j r dG dY
      dM m (z := Dinf.strictFam c)
    simpa [Sig.recVal_fix Δ hk c _ (ρ g) j i v, Sig.eval_etaMethods Δ hk c j,
      Dinf.seq_of_ne_bot ((dM.good hW.good).2 _ _ dn)] using Sig.fix_intro hΔ ih hW c.isLt j r dM dn

public theorem Sig.eta_closed {Δ : Sig s} {hk : k ≤ s} {c : Fin k} (hΔ : ⊢ Δ)
    (ih : Δ.Sound (Fin.castLE hk c) (le_of_lt (Fin.castLE hk c).isLt))
    (hW : Δ.Admissible k W) (ρ : Bool → ValEnv n) :
    Sig.Closed Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) (Δ.etaFam hk c hW ρ) :=
  Sig.recFam_closed hΔ ih hW c.isLt (Sig.etaFam_good hW ρ) fun a b i₀ i₁ j u u' _ r dG m => by
    have hb := Sig.eta_elim hΔ ih hW ρ b j (PER.symm _ r) dG.symm (PER.symm _ m)
    simp [← (Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)).congr r] at hb
    simpa [Decode.per_eq (Decode.mu (hW.fixed (Fin.castLE hk c) c.isLt) le_rfl r :
      ⊨[W] Dinf.mu c i₀ ∼ Dinf.mu c i₁ ∈[_] _)] using
      PER.trans _ (Sig.eta_elim hΔ ih hW ρ a j r dG m)
        (PER.trans _ (PER.symm _ (Sig.eta_elim hΔ ih hW ρ none j r dG m)) (PER.symm _ hb))

end Normalization
