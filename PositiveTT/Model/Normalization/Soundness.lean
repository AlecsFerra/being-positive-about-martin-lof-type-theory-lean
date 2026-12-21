module

public import PositiveTT.Model.Normalization.Elim
import PositiveTT.Model.Normalization.Valid
import PositiveTT.Syntax.SyntaxProperties

namespace Normalization

open Normalization

end Normalization

open Normalization in
private theorem DefEq.valid {Δ : Sig s} (hΔ : ⊢ Δ)
    (hlow : ∀ c : Fin s, c.val < k → Δ.Sound c (le_of_lt c.isLt)) (hk : k ≤ s)
    (hpre : Δ.prefix hk = Δ') (h : Δ' ∣ Γ ⊢ t ≡ t' ∶ τ) : Δ.Valid k Γ t t' τ :=
  match h with
  | .symm h => fun W hW => (h.valid hΔ hlow hk hpre W hW).symm
  | .trans h₁ h₂ => fun W hW => (h₁.valid hΔ hlow hk hpre W hW).trans
      (h₂.valid hΔ hlow hk hpre W hW)
  | .conv h hτ => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, R, hR, r⟩ := h.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    obtain ⟨⟨_, d⟩, -, ⟨_, d₂⟩⟩ := (hτ.valid hΔ hlow hk hpre W hW).types hρ
    obtain rfl := Decode.left_eq hR d
    obtain rfl := Decode.right_eq d d₂
    exact ⟨_, _, d₂, r⟩
  | .cumul (ℓ' := ℓ') h hle => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, R, hR, r⟩ := h.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    obtain rfl := Decode.univ_eq (by simpa using hR)
    refine ⟨ℓ' + 1, Universe W ℓ', ?_, Universe.cumul r hle⟩
    simpa using Decode.univ ℓ'
  | .var hl => fun _ _ _ _ hρ => by
    obtain ⟨k, R, hR, r⟩ := hρ _ _ hl
    refine ⟨k, R, hR, ?_⟩
    simpa using r
  | .u (ℓ := ℓ) => fun W _ _ _ _ => by
    refine ⟨ℓ + 2, Universe W (ℓ + 1), ?_, ?_⟩
    · simpa using Decode.univ (ℓ + 1)
    · simpa using Universe.rel_iff.mpr ⟨_, Decode.univ ℓ⟩
  | .top => fun W _ _ _ _ => by
    refine ⟨1, Universe W 0, ?_, ?_⟩
    · simpa using Decode.univ 0
    · simpa using Universe.rel_iff.mpr ⟨_, Decode.top⟩
  | .star => fun _ _ _ _ _ => by
    refine ⟨0, TopRel.mixNe, ?_, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
    simpa using Decode.top
  | .topElim (t₁ := t₁) (ℓ := ℓ) hC hd ht => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, R, hR, r, r₁, -⟩ := (ht.valid hΔ hlow hk hpre W hW).diag hρ
    obtain ⟨-, rfl⟩ := DecodeAt.top_left (by simpa using hR : ⊨[W] Dinf.top ∼ Dinf.top ∈[_] R)
    obtain ⟨_, S, hS, x⟩ := hd.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    have dTop : ⊨[W] ⟦ Δ ∣ (⊤̶ : Tm k _) ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ (⊤̶ : Tm k _) ⟧ᵈ ρ₂ ∈[0] TopRel.mixNe := by
      simpa using Decode.top
    obtain ⟨-, ⟨C, d₁⟩, -⟩ := (hC.valid hΔ hlow hk hpre W hW).types (hρ.cons dTop r₁)
    obtain ⟨-, ⟨_, d₂⟩, -⟩ := (hC.valid hΔ hlow hk hpre W hW).types (hρ.cons dTop
      (⟨.inl ⟨rfl, rfl⟩, r₁.2⟩ : Dinf.star ~ ⟦ Δ ∣ t₁ ⟧ᵈ ρ₂ ∈ₚ TopRel.mixNe))
    obtain rfl := Decode.left_eq (by simpa using hS) d₂
    obtain rfl := Decode.right_eq d₁ d₂
    obtain ⟨hm₁, hm₂⟩ := (hC.valid hΔ hlow hk hpre W hW).ne_bot hW.good
      (hρ.cons dTop (dTop.ne_mem hW.good))
    refine ⟨ℓ, C, ?_, ?_⟩
    · simpa using d₁
    · have hs : ∀ {T : D∞}, (T ~ T ∈ₚ TopRel ∨ T = Dinf.ne) → ∀ y, Dinf.whenStar T y = y := by
        rintro T (⟨rfl, -⟩ | rfl) y <;> simp
      simpa [hs r.1, hs r.2, Dinf.seq_of_ne_bot hm₁, Dinf.seq_of_ne_bot hm₂] using x
  | .topβ hC hd => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, S, hS, x⟩ := hd.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    have dTop : ⊨[W] ⟦ Δ ∣ (⊤̶ : Tm k _) ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ (⊤̶ : Tm k _) ⟧ᵈ ρ₂ ∈[0] TopRel.mixNe := by
      simpa using Decode.top
    obtain ⟨hm, -⟩ := (hC.valid hΔ hlow hk hpre W hW).ne_bot hW.good
      (hρ.cons dTop (dTop.ne_mem hW.good))
    refine ⟨_, S, hS, ?_⟩
    simpa [Dinf.seq_of_ne_bot, Dinf.seq_of_ne_bot hm] using x
  | .topη ht => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, R, hR, -, r, -⟩ := (ht.valid hΔ hlow hk hpre W hW).diag hρ
    obtain ⟨-, rfl⟩ := DecodeAt.top_left (by simpa using hR : ⊨[W] Dinf.top ∼ Dinf.top ∈[_] R)
    exact ⟨_, _, hR, r.1, .inl ⟨rfl, rfl⟩⟩
  | .pi (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) hτ hυ => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨⟨A, dA⟩, ⟨_, dA₁⟩, ⟨_, dA₂⟩⟩ := (hτ.valid hΔ hlow hk hpre W hW).types hρ
    obtain rfl := Decode.left_eq dA dA₁
    obtain rfl := Decode.right_eq dA dA₂
    obtain ⟨_, d, -⟩ := Decode.pi_eval hW.good (dA.cumul (le_max_left ℓ₁ ℓ₂)) fun a₁ a₂ r =>
      ((hυ.valid hΔ hlow hk hpre W hW).types (hρ.cons dA₁ r)).1.imp fun _ d => d.cumul (le_max_right ℓ₁ ℓ₂)
    refine ⟨max ℓ₁ ℓ₂ + 1, Universe W (max ℓ₁ ℓ₂), ?_, Universe.rel_iff.mpr ⟨_, d⟩⟩
    simpa using Decode.univ (max ℓ₁ ℓ₂)
  | .lam (ℓ := ℓ) (ℓ' := ℓ') hυ hτ ht => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨-, ⟨A, dA⟩, -⟩ := (hτ.valid hΔ hlow hk hpre W hW).types hρ
    obtain ⟨F, d, hF⟩ := Decode.pi_eval hW.good (dA.cumul (le_max_left ℓ ℓ'))
      fun a₁ a₂ r =>
        ((hυ.valid hΔ hlow hk hpre W hW).types (hρ.cons dA r)).1.imp fun _ e => e.cumul (le_max_right ℓ ℓ')
    refine ⟨_, _, d, ?_⟩
    simp only [Tm.eval, ScottContinuousF.mk_lam_apply, Dinf.seq_of_ne_bot, ne_eq, not_false_eq_true,
      (ht.valid hΔ hlow hk hpre W hW).ne_bot hW.good (hρ.cons dA (dA.ne_mem hW.good))]
    refine fun a₁ a₂ r => ?_
    obtain ⟨_, R, hR, x⟩ := ht.valid hΔ hlow hk hpre W hW _ _ (hρ.cons dA r)
    rw [hF _ _ _ _ r hR]
    simpa using x
  | .app (m₁ := a) ht hm => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨ℓ, R, hR, r⟩ := ht.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    obtain ⟨_, A, hτ, m, m₁, -⟩ := (hm.valid hΔ hlow hk hpre W hW).diag hρ
    obtain ⟨_, F, dom, cod, rfl⟩ := Decode.strict_pi_inv hR
    obtain rfl := Decode.left_eq hτ dom
    refine ⟨ℓ, F (⟦ Δ ∣ a ⟧ᵈ ρ₁), ?_, ?_⟩
    · simpa using cod _ _ m₁
    · simpa [Dinf.seq_of_ne_bot, hτ.ne_bot hW.good m] using r _ _ m
  | .lamβ ht hm => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, A, hτ, m⟩ := hm.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    obtain ⟨ℓ, R, hR, x⟩ := ht.valid hΔ hlow hk hpre W hW _ _ (hρ.cons hτ m)
    have hb := (ht.valid hΔ hlow hk hpre W hW).ne_bot hW.good (hρ.cons hτ (hτ.ne_mem hW.good))
    refine ⟨ℓ, R, ?_, ?_⟩
    · simpa using hR
    · simpa [Dinf.seq_of_ne_bot, (hτ.ne_bot hW.good m).1, hb.1] using x
  | .lamη ht => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, R, hR, r⟩ := ht.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    obtain ⟨_, F, dom, cod, rfl⟩ := Decode.strict_pi_inv hR
    have hf := (cod _ _ (dom.ne_mem hW.good)).ne_bot hW.good (r _ _ (dom.ne_mem hW.good))
    refine ⟨_, _, hR, fun a₁ a₂ ra => ?_⟩
    simpa [Dinf.seq_of_ne_bot, (dom.ne_bot hW.good ra).2, hf.2] using r a₁ a₂ ra
  | .sigma (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) hτ hυ => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨⟨A, dA⟩, ⟨_, dA₁⟩, ⟨_, dA₂⟩⟩ := (hτ.valid hΔ hlow hk hpre W hW).types hρ
    obtain rfl := Decode.left_eq dA dA₁
    obtain rfl := Decode.right_eq dA dA₂
    obtain ⟨_, d, -⟩ := Decode.sigma_eval hW.good (dA.cumul (le_max_left ℓ₁ ℓ₂)) fun a₁ a₂ r =>
      ((hυ.valid hΔ hlow hk hpre W hW).types (hρ.cons dA₁ r)).1.imp fun _ d => d.cumul (le_max_right ℓ₁ ℓ₂)
    refine ⟨max ℓ₁ ℓ₂ + 1, Universe W (max ℓ₁ ℓ₂), ?_, Universe.rel_iff.mpr ⟨_, d⟩⟩
    simpa using Decode.univ (max ℓ₁ ℓ₂)
  | .pair (ℓ := ℓ) (ℓ' := ℓ') hτ hυ ha hb => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨-, ⟨A, dA⟩, -⟩ := (hτ.valid hΔ hlow hk hpre W hW).types hρ
    obtain ⟨F, d, hF⟩ := Decode.sigma_eval hW.good (dA.cumul (le_max_left ℓ ℓ'))
      fun a₁ a₂ r =>
        ((hυ.valid hΔ hlow hk hpre W hW).types (hρ.cons dA r)).1.imp fun _ e => e.cumul (le_max_right ℓ ℓ')
    obtain ⟨_, A', dA', x, x₁, -⟩ := (ha.valid hΔ hlow hk hpre W hW).diag hρ
    obtain rfl := Decode.left_eq dA dA'
    obtain ⟨_, B, dB, y⟩ := hb.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    obtain rfl := hF _ _ _ _ x₁ (by simpa using dB)
    refine ⟨_, _, d, ?_⟩
    simp only [Tm.eval, ScottContinuousF.mk_lam_apply, Dinf.seq_of_ne_bot, ne_eq, not_false_eq_true,
      dA.ne_bot hW.good x, dB.ne_bot hW.good y]
    constructor
    · simpa using x
    · simpa using y
  | .fst hp => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, R, hR, r⟩ := hp.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    obtain ⟨_, F, dom, -, rfl⟩ := Decode.strict_sigma_inv hR
    refine ⟨_, _, dom, ?_⟩
    simpa using r.1
  | .snd (p₁ := p) hp => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨ℓ, R, hR, r, r₁, -⟩ := (hp.valid hΔ hlow hk hpre W hW).diag hρ
    obtain ⟨_, F, -, cod, rfl⟩ := Decode.strict_sigma_inv hR
    refine ⟨ℓ, F (⟦ Δ ∣ pr₁ p ⟧ᵈ ρ₁), ?_, ?_⟩
    · simpa using cod _ _ r₁.1
    · simpa using r.2
  | .fstβ ha hb => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, R, hR, x⟩ := ha.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    obtain ⟨_, _, dB, y⟩ := hb.valid hΔ hlow hk hpre W hW ρ₁ ρ₁ hρ.refl_left
    refine ⟨_, R, hR, ?_⟩
    simpa [Dinf.seq_of_ne_bot, (hR.ne_bot hW.good x).1, (dB.ne_bot hW.good y).1] using x
  | .sndβ ha hb => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, _, dA, x⟩ := ha.valid hΔ hlow hk hpre W hW ρ₁ ρ₁ hρ.refl_left
    obtain ⟨_, R, hR, y⟩ := hb.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    refine ⟨_, R, hR, ?_⟩
    simpa [Dinf.seq_of_ne_bot, (dA.ne_bot hW.good x).1, (hR.ne_bot hW.good y).1] using y
  | .pairη hp => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, R, hR, r⟩ := hp.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    obtain ⟨_, F, dom, cod, rfl⟩ := Decode.strict_sigma_inv hR
    refine ⟨_, _, hR, ?_⟩
    simp only [Tm.eval, ScottContinuousF.mk_lam_apply, Dinf.seq_of_ne_bot, ne_eq, not_false_eq_true,
      (dom.ne_bot hW.good r.1).2, ((cod _ _ r.1).ne_bot hW.good r.2).2]
    constructor
    · simpa using r.1
    · simpa using r.2
  | .id (ℓ := ℓ) (a₁ := a₁) (b₂ := b₂) hτ ha hb => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨⟨T, dT⟩, ⟨_, dT₁⟩, ⟨_, dT₂⟩⟩ := (hτ.valid hΔ hlow hk hpre W hW).types hρ
    obtain rfl := Decode.left_eq dT dT₁
    obtain rfl := Decode.right_eq dT dT₂
    obtain ⟨_, _, d₁, x⟩ := ha.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    obtain rfl := Decode.left_eq dT₁ d₁
    obtain ⟨_, _, d₂, y⟩ := hb.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    obtain rfl := Decode.left_eq dT₁ d₂
    refine ⟨ℓ + 1, Universe W ℓ, ?_, Universe.rel_iff.mpr ⟨(IdRel T (⟦ Δ ∣ a₁ ⟧ᵈ ρ₁) (⟦ Δ ∣ b₂ ⟧ᵈ ρ₂)).addNe, ?_⟩⟩
    · simpa using Decode.univ ℓ
    · simp only [Tm.eval, ScottContinuousF.mk_lam_apply, Dinf.seq_of_ne_bot, ne_eq, not_false_eq_true,
        dT.left_ne_bot, dT.ne_bot hW.good x, dT.ne_bot hW.good y]
      exact Decode.id dT x y
  | .refl (a := a) (ℓ := ℓ) hτ ha => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨-, ⟨T, dT⟩, -⟩ := (hτ.valid hΔ hlow hk hpre W hW).types hρ
    obtain ⟨_, _, d, -, x₁, -⟩ := (ha.valid hΔ hlow hk hpre W hW).diag hρ
    obtain rfl := Decode.left_eq dT d
    refine ⟨ℓ, (IdRel T (⟦ Δ ∣ a ⟧ᵈ ρ₁) (⟦ Δ ∣ a ⟧ᵈ ρ₂)).addNe, ?_, .inl ⟨?_, ?_, x₁⟩⟩
    rotate_left
    · simp
    · simp
    simp only [Tm.eval, ScottContinuousF.mk_lam_apply, Dinf.seq_of_ne_bot, ne_eq, not_false_eq_true,
      dT.left_ne_bot, dT.ne_bot hW.good x₁]
    exact Decode.id dT x₁ x₁
  | .j (τ := τ) (a := a) (p₁ := p) (ℓ := ℓ) hC hd hp => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨ℓp, R, hR, r, r₁, -⟩ := (hp.valid hΔ hlow hk hpre W hW).diag hρ
    simp only [Tm.eval, ScottContinuousF.mk_lam_apply] at hR
    obtain ⟨_, _, _, T, e, dT, la, lb, rfl⟩ := Decode.id_left (Decode.unseq_right (Decode.unseq_right
      (Decode.unseq_right (Decode.unseq_left (Decode.unseq_left (Decode.unseq_left hR))))))
    obtain ⟨rfl, rfl, rfl⟩ := Dinf.id_inj.mp e
    have dId : ∀ y y', y ~ y' ∈ₚ T → ⊨[W] ⟦ Δ ∣ Id ⇡ τ ⇡ a # 0 ⟧ᵈ (ρ₁ ∷ y) ∼
        ⟦ Δ ∣ Id ⇡ τ ⇡ a # 0 ⟧ᵈ (ρ₂ ∷ y') ∈[ℓp] (IdRel T (⟦ Δ ∣ a ⟧ᵈ ρ₁) y').addNe := fun y y' ry => by
      simp only [Tm.eval, ScottContinuousF.mk_lam_apply, Tm.eval_weaken, Env.get_cons_zero,
        Dinf.seq_of_ne_bot, ne_eq, not_false_eq_true, dT.left_ne_bot, dT.ne_bot hW.good la,
        dT.ne_bot hW.good ry]
      exact Decode.id dT la ry
    obtain ⟨-, ⟨S', dS'⟩, -⟩ := (hC.valid hΔ hlow hk hpre W hW).types
      ((hρ.cons dT lb).cons (dId _ _ lb) r₁)
    have nd := (hd.valid hΔ hlow hk hpre W hW).ne_bot hW.good hρ
    obtain ⟨hm₁, hm₂⟩ := (hC.valid hΔ hlow hk hpre W hW).ne_bot hW.good
      ((hρ.cons dT (dT.ne_mem hW.good)).cons (dId _ _ (dT.ne_mem hW.good)) (.inr ⟨rfl, rfl⟩))
    rcases r with ⟨e₁, e₂, rab⟩ | ⟨e₁, e₂⟩
    · have hp₂ : ⟦ Δ ∣ p ⟧ᵈ ρ₂ = Dinf.refl := by
        rcases r₁ with ⟨-, h, -⟩ | ⟨e, -⟩
        · exact h
        · exact absurd (e₁.symm.trans e) Dinf.refl_ne_ne
      obtain ⟨-, ⟨S, dS⟩, -⟩ := (hC.valid hΔ hlow hk hpre W hW).types
        ((hρ.cons dT rab).cons (dId _ _ rab) (.inl ⟨rfl, hp₂, rab⟩))
      obtain ⟨_, Sa, dSa, z⟩ := hd.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
      obtain rfl := Decode.left_eq (by simpa using dSa) dS
      obtain rfl := Decode.right_eq dS dS'
      refine ⟨ℓ, Sa, ?_, ?_⟩
      · simpa using dS'
      · simpa [e₁, e₂, Dinf.seq_of_ne_bot, nd, hm₁, hm₂] using z
    · refine ⟨ℓ, S', ?_, ?_⟩
      · simpa using dS'
      · simpa [e₁, e₂, Dinf.seq_of_ne_bot, nd, hm₁, hm₂] using dS'.ne_mem hW.good
  | .jβ (τ := τ) (a := a) (ℓ := ℓ) hτ ha hC hd => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, R, hR, z⟩ := hd.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    obtain ⟨⟨T, dT⟩, -, -⟩ := (hτ.valid hΔ hlow hk hpre W hW).types hρ
    obtain ⟨_, Ta, dTa, la⟩ := ha.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    obtain rfl := Decode.left_eq dTa dT
    have nn := dT.ne_mem hW.good
    have dId : ⊨[W] ⟦ Δ ∣ Id ⇡ τ ⇡ a # 0 ⟧ᵈ (ρ₁ ∷ Dinf.ne) ∼
        ⟦ Δ ∣ Id ⇡ τ ⇡ a # 0 ⟧ᵈ (ρ₂ ∷ Dinf.ne) ∈[ℓ] (IdRel Ta (⟦ Δ ∣ a ⟧ᵈ ρ₁) Dinf.ne).addNe := by
      simp only [Tm.eval, ScottContinuousF.mk_lam_apply, Tm.eval_weaken, Env.get_cons_zero,
        Dinf.seq_of_ne_bot, ne_eq, not_false_eq_true, dT.left_ne_bot, dT.ne_bot hW.good la,
        dT.ne_bot hW.good nn]
      exact Decode.id dT la nn
    obtain ⟨hm, -⟩ := (hC.valid hΔ hlow hk hpre W hW).ne_bot hW.good
      ((hρ.cons dT nn).cons dId (.inr ⟨rfl, rfl⟩))
    refine ⟨_, R, hR, ?_⟩
    simpa [Dinf.seq_self, Dinf.seq_of_ne_bot hm] using z
  | .mu (c := c) (a₁ := a₁) ha => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, R, hR, x⟩ := ha.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    subst hpre
    have hc : (Fin.castLE hk c).val < k := c.isLt
    have dI := (hlow _ hc).index hΔ hW hc
    rw [Sig.eval_indexTy, Sig.eval_indexTy] at hR
    obtain rfl := Decode.left_eq hR dI
    refine ⟨(Δ.prefix hk)[c].level + 1, Universe W (Δ.prefix hk)[c].level, ?_, Universe.rel_iff.mpr
      ⟨Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) (⟦ Δ ∣ a₁ ⟧ᵈ ρ₁), ?_⟩⟩
    · simpa using Decode.univ _
    · simp only [Tm.eval, ScottContinuousF.mk_lam_apply, Dinf.seq_of_ne_bot, ne_eq, not_false_eq_true,
        dI.ne_bot hW.good x]
      exact Decode.mu (hW.fixed _ hc) le_rfl x
  | .ctor (c := c) (k := κ) (j := ix) hj ht => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, _, dI, -, ri, -⟩ := (hj.valid hΔ hlow hk hpre W hW).diag hρ
    obtain ⟨_, R, hR, x⟩ := ht.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    subst hpre
    have hc : (Fin.castLE hk c).val < k := c.isLt
    have dIdx := (hlow _ hc).index hΔ hW hc
    rw [Sig.eval_indexTy, Sig.eval_indexTy] at dI
    obtain rfl := Decode.left_eq dI dIdx
    rw [Sig.eval_argTy, Sig.eval_argTy] at hR
    refine ⟨Δ[Fin.castLE hk c].level,
      Sig.fix Δ (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) (⟦ Δ ∣ ix ⟧ᵈ ρ₁), ?_, ?_⟩
    · simp only [Tm.eval, ScottContinuousF.mk_lam_apply]
      exact DecodeAt.seq_both (dI.ne_bot hW.good ri) (Decode.mu (hW.fixed _ hc) le_rfl ri)
    · simpa [Dinf.seq_of_ne_bot, hR.ne_bot hW.good x] using
        Sig.fix_intro hΔ (hlow _ hc) hW hc κ ri hR x
  | .elim (c := c) (P₁ := P₁) (P₂ := P₂) (e₁ := e₁) (e₂ := e₂) (ℓ := ℓ) hP he hj ht =>
    fun W hW ρ₁ ρ₂ hρ => by
    have vP := hP.valid hΔ hlow hk hpre W hW
    have ve := fun κ => (he κ).valid hΔ hlow hk hpre W hW
    obtain ⟨_, _, dI, ri, ri₁, -⟩ := (hj.valid hΔ hlow hk hpre W hW).diag hρ
    obtain ⟨_, R, hR, x, x₁, -⟩ := (ht.valid hΔ hlow hk hpre W hW).diag hρ
    subst hpre
    have hc : (Fin.castLE hk c).val < k := c.isLt
    have dIdx := (hlow _ hc).index hΔ hW hc
    rw [Sig.eval_indexTy, Sig.eval_indexTy] at dI
    obtain rfl := Decode.left_eq dI dIdx
    obtain rfl := Decode.left_eq hR (by
      simp only [Tm.eval, ScottContinuousF.mk_lam_apply]
      exact DecodeAt.seq_both (dI.ne_bot hW.good ri₁) (Decode.mu (hW.fixed _ hc) le_rfl ri₁))
    have D := Sig.ElimData.ofPair hΔ (hlow _ hc) hW hρ (vP.trans vP.symm) ve
    obtain ⟨RT, dT⟩ := D.motive_dec false true ri₁ x₁
    obtain ⟨_, Da⟩ := D.motive_dec false true ri x
    have z := D.induction ri x false true
    rw [Decode.per_left Da dT, Decode.per_eq dT] at z
    have m₁ : Sig.methodsVal Δ hk c P₁ e₁ ρ₁ ≠ ⊥ := D.methods_def false
    have m₂ : Sig.methodsVal Δ hk c P₁ e₂ ρ₂ ≠ ⊥ := D.methods_def true
    obtain ⟨t₁, t₂⟩ := vP.ne_bot hW.good (D.models_ne true true)
    have eM : Sig.methodsVal Δ hk c P₂ e₂ ρ₂ = Sig.methodsVal Δ hk c P₁ e₂ ρ₂ := by
      simp only [Sig.methodsVal]; exact Dinf.methodsTest_motive t₂ t₁
    have eR : Sig.recVal Δ hk c P₂ e₂ ρ₂ = Sig.recVal Δ hk c P₁ e₂ ρ₂ := by
      simp only [Sig.recVal]; exact Dinf.elimFix_motive t₂ t₁
    refine ⟨ℓ, RT, ?_, ?_⟩
    · simpa using dT
    · rw [Sig.eval_elim, Sig.eval_elim, eM, eR, Dinf.seq_of_ne_bot m₁, Dinf.seq_of_ne_bot m₂,
        Dinf.seq_of_ne_bot (dI.ne_bot hW.good ri).1, Dinf.seq_of_ne_bot (dI.ne_bot hW.good ri).2]
      exact z
  | .ctorβ (c := c) (k := κ) (P := P) (e := e) (ℓ := ℓ) hP he hj hu =>
    fun W hW ρ₁ ρ₂ hρ => by
    have vP := hP.valid hΔ hlow hk hpre W hW
    have ve := fun κ => (he κ).valid hΔ hlow hk hpre W hW
    obtain ⟨_, _, dI, ri⟩ := hj.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    obtain ⟨_, R, hR, x⟩ := hu.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    subst hpre
    have hc : (Fin.castLE hk c).val < k := c.isLt
    have dIdx := (hlow _ hc).index hΔ hW hc
    rw [Sig.eval_indexTy, Sig.eval_indexTy] at dI
    obtain rfl := Decode.left_eq dI dIdx
    rw [Sig.eval_argTy, Sig.eval_argTy] at hR
    have D := Sig.ElimData.ofPair hΔ (hlow _ hc) hW hρ vP ve
    have tx := Sig.fix_intro hΔ (hlow _ hc) hW hc κ ri hR x
    obtain ⟨RT, dT⟩ := D.motive_dec false true ri tx
    have z := D.induction ri tx false true
    rw [Decode.per_eq dT] at z
    have m₁ : Sig.methodsVal Δ hk c P e ρ₁ ≠ ⊥ := D.methods_def false
    refine ⟨ℓ, RT, ?_, ?_⟩
    · simpa [Dinf.seq_of_ne_bot, hR.ne_bot hW.good x] using dT
    · rw [Tm.eval_subst2, Sig.eval_up, ← Sig.recVal_fix, Sig.eval_elim, Dinf.seq_of_ne_bot m₁,
        Dinf.seq_of_ne_bot (dI.ne_bot hW.good ri).1]
      simpa [Dinf.seq_of_ne_bot, (hR.ne_bot hW.good x).1] using z
  | .elimη (c := c) ht => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, R, hR, x⟩ := ht.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    subst hpre
    have hc : (Fin.castLE hk c).val < k := c.isLt
    have hR' := hR
    simp only [Tm.eval, ScottContinuousF.mk_lam_apply] at hR'
    obtain ⟨_, _, _, _, entry, level, index, e, rfl⟩ :=
      DecodeAt.mu_left (Decode.unseq_right (Decode.unseq_left hR'))
    obtain rfl : _ = _ := by simpa using e
    cases (hW.fixed _ hc).symm.trans entry
    have good : GoodFam (Δ.etaFam hk c hW fun a => cond a ρ₂ ρ₁) :=
      Sig.recFam_good hW.good (Sig.fix_good _ _ _) fun a _ => by
        cases a with
        | none => rfl
        | some b => exact Sig.recVal_ne ..
    have hM : Sig.methodsVal Δ hk c (μ c # 1) (fun κ => Tm.ctor c κ ((Δ.prefix hk)[c].down κ # 1 # 0)) ρ₁ ≠ ⊥ :=
      Sig.etaMethods_def hΔ (hlow _ hc) hW ρ₁
    refine ⟨_, _, hR, ?_⟩
    rw [Sig.eval_elim, Dinf.seq_of_ne_bot hM,
      Dinf.seq_of_ne_bot (Dinf.seq_ne_bot hR'.left_ne_bot.1).1,
      ← Decode.per_eq (Decode.mu entry level index)]
    exact (show _ ∧ _ from x _ ⟨good, Sig.eta_closed hΔ (hlow _ hc) hW _⟩).2
      (some false) none _ _ (PER.refl_left _ index) index

namespace Normalization

open Normalization

theorem Sig.sound_step {Δ : Sig s} (hΔ : ⊢ Δ)
    (hlow : ∀ c : Fin s, c.val < k → Δ.Sound c (le_of_lt c.isLt)) (hk : k ≤ s) :
    Δ.Sound k hk :=
  fun _ _ _ _ _ h => DefEq.valid hΔ hlow hk rfl h

theorem Sig.sound_below {Δ : Sig s} (hΔ : ⊢ Δ) :
    ∀ k, k ≤ s → ∀ c : Fin s, c.val < k → Δ.Sound c (le_of_lt c.isLt)
  | 0, _ => fun _ hc => absurd hc (Nat.not_lt_zero _)
  | k + 1, hk => fun c hc => by
    by_cases h : c.val < k
    · exact Sig.sound_below hΔ k (by omega) c h
    · exact Sig.sound_step hΔ (fun c' hc' => Sig.sound_below hΔ k (by omega) c' (by omega)) _

public theorem Sig.sound {Δ : Sig s} (hΔ : ⊢ Δ) : Δ.Sound s le_rfl :=
  Sig.sound_step hΔ (Sig.sound_below hΔ s le_rfl) le_rfl

public theorem Sig.admissible (Δ : Sig s) : ∃ W, Δ.Admissible s W :=
  ⟨_, Sig.recompute_admissible Δ s (fun _ _ h => by simp at h)
    ⟨0, fun _ _ => rfl⟩ (fun _ _ _ _ h => by simp at h)⟩

public theorem DefEq.sound {Δ : Sig s} (hΔ : ⊢ Δ) (h : Δ ∣ Γ ⊢ t ≡ t' ∶ τ)
    (hW : Δ.Admissible s W) (hρ : Δ ⊨[W] ρ₁ ≡ ρ₂ ∶ Γ) :
    ∃ k R, (⊨[W] ⟦ Δ ∣ τ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ τ ⟧ᵈ ρ₂ ∈[k] R) ∧ ⟦ Δ ∣ t ⟧ᵈ ρ₁ ~ ⟦ Δ ∣ t' ⟧ᵈ ρ₂ ∈ₚ R :=
  Sig.sound hΔ _ _ _ _ _ h W hW _ _ hρ

@[expose]
public noncomputable def neEnv : (n : Nat) → ValEnv n
  | 0 => ∅
  | n + 1 => neEnv n ∷ Dinf.ne

@[simp]
public theorem neEnv_get (n : Nat) (i : Fin n) : (neEnv n).get i = Dinf.ne := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    induction i using Fin.cases with
    | zero => simp [neEnv]
    | succ i => simpa [neEnv] using ih i

public theorem Models.neEnv {Δ : Sig s} {Γ : Ctx s n} (hΔ : ⊢ Δ) (hW : Δ.Admissible s W)
    (hΓ : Δ ⊢ Γ) :
    Δ ⊨[W] neEnv n ≡ neEnv n ∶ Γ := by
  induction hΓ with
  | nil => exact Models.nil _ _ _ _
  | cons _ hτ ih =>
    obtain ⟨_, R, hR, r⟩ := hτ.sound hΔ hW ih
    obtain rfl := Decode.univ_eq (by simpa using hR)
    obtain ⟨_, d⟩ := Universe.rel_iff.mp r
    exact ih.cons d (d.ne_mem hW.good)

public theorem DefEq.total {Δ : Sig s} {Γ : Ctx s n} (hΔ : ⊢ Δ) (hΓ : Δ ⊢ Γ)
    (h : Δ ∣ Γ ⊢ t ∶ τ) : ⟦ Δ ∣ t ⟧ᵈ (neEnv n) ≠ ⊥ := by
  obtain ⟨W, hW⟩ := Sig.admissible Δ
  obtain ⟨_, R, d, r⟩ := h.sound hΔ hW (Models.neEnv hΔ hW hΓ)
  exact (d.ne_bot hW.good r).1


end Normalization
