module

public import PositiveTT.Model.Realizability.Valid
import PositiveTT.Model.Realizability.Elim
import PositiveTT.Syntax.SyntaxProperties

namespace Realizability

open Realizability

end Realizability

open Realizability in
private theorem DefEq.valid {Δ : Sig s} (hΔ : ⊢ Δ)
    (hlow : ∀ c : Fin s, c.val < k → Δ.Sound c (le_of_lt c.isLt)) (hk : k ≤ s)
    (hpre : Δ.prefix hk = Δ') (h : Δ' ∣ Γ ⊢ t ≡ t' ∶ τ) : Δ ∣ Γ ⊨ t ≡ t' ∶ τ :=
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
    obtain rfl := Decode.univ_eq hR
    exact ⟨_, _, by simpa using Decode.univ ℓ', Universe.cumul r hle⟩
  | .var hl => fun _ _ _ _ hρ => by
    obtain ⟨k, R, hR, r⟩ := hρ _ _ hl
    exact ⟨k, R, hR, by simpa using r⟩
  | .u (ℓ := ℓ) => fun W _ _ _ _ => by
    have m : Dinf.univ ℓ ~ Dinf.univ ℓ ∈ₚ Universe W (ℓ + 1) := univRel_iff.mpr ⟨_, Decode.univ ℓ⟩
    exact ⟨_, _, by simpa using Decode.univ (ℓ + 1), by simpa using m⟩
  | .top => fun W _ _ _ _ => by
    have m : Dinf.top ~ Dinf.top ∈ₚ Universe W 0 := univRel_iff.mpr ⟨_, DecodeAt.top⟩
    exact ⟨_, _, by simpa using Decode.univ 0, by simpa using m⟩
  | .star => fun _ _ _ _ _ => ⟨0, TopRel, by simpa using Decode.top, ⟨by simp, by simp⟩⟩
  | .topElim _ hd ht => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, R, hR, r₀, r, -⟩ := (ht.valid hΔ hlow hk hpre W hW).diag hρ
    obtain ⟨-, rfl⟩ := DecodeAt.top_left (by simpa using hR : ⊨[W] Dinf.top ∼ Dinf.top ∈[_] R)
    obtain ⟨e₁, e₂⟩ := r
    obtain ⟨-, e₃⟩ := r₀
    obtain ⟨_, S, hS, s⟩ := hd.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    simp at hS s ⊢
    rw [e₁, e₂, e₃]
    simpa using ⟨_, S, hS, s⟩
  | .topβ _ hd => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, S, hS, s⟩ := hd.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    exact ⟨_, S, hS, by simpa using s⟩
  | .topη ht => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, R, hR, -, r, -⟩ := (ht.valid hΔ hlow hk hpre W hW).diag hρ
    obtain ⟨-, rfl⟩ := DecodeAt.top_left (by simpa using hR : ⊨[W] Dinf.top ∼ Dinf.top ∈[_] R)
    exact ⟨_, _, hR, r.1, by simp⟩
  | .pi (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) hτ hυ => fun W hW ρ₁ ρ₂ hρ => by
    have iυ := hυ.valid hΔ hlow hk hpre W hW
    obtain ⟨⟨A, dA⟩, ⟨_, dA₁⟩, ⟨_, dA₂⟩⟩ := (hτ.valid hΔ hlow hk hpre W hW).types hρ
    obtain rfl := Decode.left_eq dA dA₁
    obtain rfl := Decode.right_eq dA dA₂
    have cod := fun a₁ a₂ (r : a₁ ~ a₂ ∈ₚ A) => iυ.types (hρ.cons dA₁ r)
    obtain ⟨_, d, -⟩ := Decode.pi_eval (dA.cumul (le_max_left ℓ₁ ℓ₂)) fun a₁ a₂ r =>
      (cod a₁ a₂ r).1.imp fun _ d => d.cumul (le_max_right ℓ₁ ℓ₂)
    exact ⟨_, _, by simpa using Decode.univ (max ℓ₁ ℓ₂), univRel_iff.mpr ⟨_, d⟩⟩
  | .lam (ℓ := ℓ) (ℓ' := ℓ') hυ hτ ht =>
    fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨-, ⟨A, dA⟩, -⟩ := (hτ.valid hΔ hlow hk hpre W hW).types hρ
    have it := ht.valid hΔ hlow hk hpre W hW
    have iυ := hυ.valid hΔ hlow hk hpre W hW
    obtain ⟨F, d, hF⟩ := Decode.pi_eval (dA.cumul (le_max_left ℓ ℓ'))
      fun a₁ a₂ r =>
        have ⟨_, ⟨R, e⟩, _⟩ := iυ.types (hρ.cons dA r)
        ⟨R, e.cumul (le_max_right ℓ ℓ')⟩
    refine ⟨_, _, d, fun a₁ a₂ r => ?_⟩
    obtain ⟨_, R, hR, x⟩ := it _ _ (hρ.cons dA r)
    rw [hF _ _ _ _ r hR]
    simpa using x
  | .app ht hm => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, R, hR, r⟩ := ht.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    obtain ⟨_, A, hτ, m, m₁, -⟩ := (hm.valid hΔ hlow hk hpre W hW).diag hρ
    obtain ⟨_, F, dom, cod, rfl⟩ :=
      Decode.pi_inv (by simpa using hR : ⊨[W] Dinf.pi _ _ ∼ Dinf.pi _ _ ∈[_] R)
    obtain rfl := Decode.left_eq hτ dom
    exact ⟨_, F (⟦ Δ ∣ _ ⟧ᵈ ρ₁), by simpa using cod _ _ m₁, by simpa using r _ _ m⟩
  | .lamβ ht hm => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, A, hτ, m⟩ := hm.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    obtain ⟨_, R, hR, x⟩ := ht.valid hΔ hlow hk hpre W hW _ _ (hρ.cons hτ m)
    exact ⟨_, R, by simpa using hR, by simpa using x⟩
  | .lamη ht => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, R, hR, r⟩ := ht.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    obtain ⟨_, F, -, -, rfl⟩ :=
      Decode.pi_inv (by simpa using hR : ⊨[W] Dinf.pi _ _ ∼ Dinf.pi _ _ ∈[_] R)
    exact ⟨_, _, hR, fun a₁ a₂ ra => by simpa using r a₁ a₂ ra⟩
  | .sigma (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) hτ hυ => fun W hW ρ₁ ρ₂ hρ => by
    have iυ := hυ.valid hΔ hlow hk hpre W hW
    obtain ⟨⟨A, dA⟩, ⟨_, dA₁⟩, ⟨_, dA₂⟩⟩ := (hτ.valid hΔ hlow hk hpre W hW).types hρ
    obtain rfl := Decode.left_eq dA dA₁
    obtain rfl := Decode.right_eq dA dA₂
    have cod := fun a₁ a₂ (r : a₁ ~ a₂ ∈ₚ A) => iυ.types (hρ.cons dA₁ r)
    obtain ⟨_, d, -⟩ := Decode.sigma_eval (dA.cumul (le_max_left ℓ₁ ℓ₂)) fun a₁ a₂ r =>
      (cod a₁ a₂ r).1.imp fun _ d => d.cumul (le_max_right ℓ₁ ℓ₂)
    exact ⟨_, _, by simpa using Decode.univ (max ℓ₁ ℓ₂), univRel_iff.mpr ⟨_, d⟩⟩
  | .pair (ℓ := ℓ) (ℓ' := ℓ') hτ hυ ha hb => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨-, ⟨A, dA⟩, -⟩ := (hτ.valid hΔ hlow hk hpre W hW).types hρ
    have iυ := hυ.valid hΔ hlow hk hpre W hW
    obtain ⟨F, d, hF⟩ := Decode.sigma_eval (dA.cumul (le_max_left ℓ ℓ'))
      fun a₁ a₂ r =>
        have ⟨_, ⟨R, e⟩, _⟩ := iυ.types (hρ.cons dA r)
        ⟨R, e.cumul (le_max_right ℓ ℓ')⟩
    obtain ⟨_, A', dA', x, x₁, -⟩ := (ha.valid hΔ hlow hk hpre W hW).diag hρ
    obtain rfl := Decode.left_eq dA dA'
    obtain ⟨_, B, dB, y⟩ := hb.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    obtain rfl := hF _ _ _ _ x₁ (by simpa using dB)
    exact ⟨_, _, d, by simpa using x, by simpa using y⟩
  | .fst hp => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, R, hR, r⟩ := hp.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    obtain ⟨_, F, dom, -, rfl⟩ :=
      Decode.sigma_inv (by simpa using hR : ⊨[W] Dinf.sigma _ _ ∼ Dinf.sigma _ _ ∈[_] R)
    exact ⟨_, _, dom, by simpa using r.1⟩
  | .snd hp => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, R, hR, r, r₁, -⟩ := (hp.valid hΔ hlow hk hpre W hW).diag hρ
    obtain ⟨_, F, -, cod, rfl⟩ :=
      Decode.sigma_inv (by simpa using hR : ⊨[W] Dinf.sigma _ _ ∼ Dinf.sigma _ _ ∈[_] R)
    exact ⟨_, _, by simpa using cod _ _ r₁.1, by simpa using r.2⟩
  | .fstβ _ ha _ => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, R, hR, x⟩ := ha.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    exact ⟨_, R, hR, by simpa using x⟩
  | .sndβ _ _ hb => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, R, hR, y⟩ := hb.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    exact ⟨_, R, hR, by simpa using y⟩
  | .pairη hp => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, R, hR, r⟩ := hp.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    obtain ⟨_, F, -, -, rfl⟩ :=
      Decode.sigma_inv (by simpa using hR : ⊨[W] Dinf.sigma _ _ ∼ Dinf.sigma _ _ ∈[_] R)
    exact ⟨_, _, hR, by simpa using r.1, by simpa using r.2⟩
  | .id (ℓ := ℓ) hτ ha hb => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨⟨T, dT⟩, ⟨_, dT₁⟩, ⟨_, dT₂⟩⟩ := (hτ.valid hΔ hlow hk hpre W hW).types hρ
    obtain rfl := Decode.left_eq dT dT₁
    obtain rfl := Decode.right_eq dT dT₂
    obtain ⟨_, _, d₁, x⟩ := ha.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    obtain rfl := Decode.left_eq dT₁ d₁
    obtain ⟨_, _, d₂, y⟩ := hb.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    obtain rfl := Decode.left_eq dT₁ d₂
    have m : ∀ (τ τ' : Tm k _) a a' b b', (⊨[W] ⟦ Δ ∣ τ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ τ' ⟧ᵈ ρ₂ ∈[ℓ] T) →
        (⟦ Δ ∣ a ⟧ᵈ ρ₁ ~ ⟦ Δ ∣ a' ⟧ᵈ ρ₂ ∈ₚ T) → (⟦ Δ ∣ b ⟧ᵈ ρ₁ ~ ⟦ Δ ∣ b' ⟧ᵈ ρ₂ ∈ₚ T) →
        ⟦ Δ ∣ Id τ a b ⟧ᵈ ρ₁ ~ ⟦ Δ ∣ Id τ' a' b' ⟧ᵈ ρ₂ ∈ₚ Universe W ℓ := fun _ _ _ _ _ _ d ra rb =>
      univRel_iff.mpr ⟨_, by simpa using Decode.id d ra rb⟩
    exact ⟨_, _, by simpa using Decode.univ ℓ, m _ _ _ _ _ _ dT x y⟩
  | .refl hτ ha => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨-, ⟨T, dT⟩, -⟩ := (hτ.valid hΔ hlow hk hpre W hW).types hρ
    obtain ⟨_, _, d, -, x₁, -⟩ := (ha.valid hΔ hlow hk hpre W hW).diag hρ
    obtain rfl := Decode.left_eq dT d
    refine ⟨_, _, by simpa using Decode.id dT x₁ x₁, ?_⟩
    exact ⟨rfl, rfl, x₁⟩
  | .j (τ := τ) (a := a) (b := b) (p₁ := p) hC hd hp => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, R, hR, r, r₁, -⟩ := (hp.valid hΔ hlow hk hpre W hW).diag hρ
    obtain ⟨_, _, _, T, e, dT, la, lb, rfl⟩ :=
      Decode.id_left (by simpa using hR : ⊨[W] Dinf.id _ _ _ ∼ _ ∈[_] R)
    obtain ⟨rfl, rfl, rfl⟩ := Dinf.id_inj.mp e
    have iC := hC.valid hΔ hlow hk hpre W hW
    have mAB : Δ ⊨[W] ρ₁ ∷ ⟦ Δ ∣ a ⟧ᵈ ρ₁ ∷ Dinf.refl
        ≡ ρ₂ ∷ ⟦ Δ ∣ b ⟧ᵈ ρ₂ ∷ ⟦ Δ ∣ p ⟧ᵈ ρ₂ ∶ Γ ∷ τ ∷ Id ⇡ τ ⇡ a # 0 :=
      (hρ.cons dT r.2.2).cons (R := IdRel T _ _) (by simpa using Decode.id dT la r.2.2)
        ⟨rfl, r₁.2.1, r.2.2⟩
    have mBB : Δ ⊨[W] ρ₁ ∷ ⟦ Δ ∣ b ⟧ᵈ ρ₁ ∷ ⟦ Δ ∣ p ⟧ᵈ ρ₁
        ≡ ρ₂ ∷ ⟦ Δ ∣ b ⟧ᵈ ρ₂ ∷ ⟦ Δ ∣ p ⟧ᵈ ρ₂ ∶ Γ ∷ τ ∷ Id ⇡ τ ⇡ a # 0 :=
      (hρ.cons dT lb).cons (R := IdRel T _ _) (by simpa using Decode.id dT la lb)
        ⟨r₁.1, r₁.2.1, r.2.2⟩
    obtain ⟨-, ⟨S, dS⟩, -⟩ := iC.types mAB
    obtain ⟨-, ⟨S', dS'⟩, -⟩ := iC.types mBB
    obtain ⟨_, Sa, dSa, z⟩ := hd.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    obtain rfl := Decode.left_eq (by simpa using dSa) dS
    obtain rfl := Decode.right_eq dS dS'
    exact ⟨_, Sa, by simpa using dS', by simpa [r.1, r.2.1] using z⟩
  | .jβ _ _ _ hd => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, R, hR, z⟩ := hd.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    exact ⟨_, R, hR, by simpa using z⟩
  | .mu (c := c) ha => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, R, hR, x⟩ := ha.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    subst hpre
    have hc : (Fin.castLE hk c).val < k := c.isLt
    have dI := (hlow _ hc).index hΔ hW hc
    rw [Sig.eval_indexTy, Sig.eval_indexTy] at hR
    obtain rfl := Decode.left_eq hR dI
    have m : ∀ a a', a ~ a' ∈ₚ Δ.idx _ (Δ.stage _ W) →
        Dinf.mu c a ~ Dinf.mu c a' ∈ₚ Universe W (Δ.prefix hk)[c].level := fun _ _ r =>
      univRel_iff.mpr ⟨_, DecodeAt.mu (hW.fixed _ hc) le_rfl r⟩
    exact ⟨_, _, by simpa using Decode.univ _, by simpa using m _ _ x⟩
  | .ctor (c := c) (k := κ) hj ht => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, _, dI, -, ri, -⟩ := (hj.valid hΔ hlow hk hpre W hW).diag hρ
    obtain ⟨_, R, hR, x⟩ := ht.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    subst hpre
    have hc : (Fin.castLE hk c).val < k := c.isLt
    have dIdx := (hlow _ hc).index hΔ hW hc
    rw [Sig.eval_indexTy, Sig.eval_indexTy] at dI
    obtain rfl := Decode.left_eq dI dIdx
    rw [Sig.eval_argTy, Sig.eval_argTy] at hR
    have fi := fun u u' (x : u ~ u' ∈ₚ R) => Sig.fix_intro hΔ (hlow _ hc) hW hc κ ri hR x
    exact ⟨_, _, by simpa using Decode.mu (hW.fixed _ hc) le_rfl ri, by simpa using fi _ _ x⟩
  | .elim (c := c) hP he hj ht => fun W hW ρ₁ ρ₂ hρ => by
    have vP := hP.valid hΔ hlow hk hpre W hW
    have ve := fun κ => (he κ).valid hΔ hlow hk hpre W hW
    obtain ⟨_, _, dI, ri, ri₁, -⟩ := (hj.valid hΔ hlow hk hpre W hW).diag hρ
    obtain ⟨_, R, hR, x, x₁, -⟩ := (ht.valid hΔ hlow hk hpre W hW).diag hρ
    subst hpre
    have hc : (Fin.castLE hk c).val < k := c.isLt
    have dIdx := (hlow _ hc).index hΔ hW hc
    rw [Sig.eval_indexTy, Sig.eval_indexTy] at dI
    obtain rfl := Decode.left_eq dI dIdx
    obtain rfl := Decode.left_eq hR (by simpa using Decode.mu (hW.fixed _ hc) le_rfl ri₁)
    have D := Sig.ElimData.ofPair hΔ (hlow _ hc) hW hρ (vP.trans vP.symm) ve
    obtain ⟨RT, dT⟩ := D.motive_dec false true ri₁ x₁
    obtain ⟨_, Da⟩ := D.motive_dec false true ri x
    have z := D.induction ri x false true
    rw [Decode.per_left Da dT, Decode.per_eq dT] at z
    exact ⟨_, RT, by simpa [Tm.eval_subst2] using dT, by simpa [Sig.recVal] using z⟩
  | .ctorβ (c := c) (k := κ) (P := P) (e := e) (j := ix) (u := arg) hP he hj hu =>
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
    have eq : ∀ ρ, ⟦ Δ ∣ e κ [/ ix , (Δ.prefix hk)[c].up κ P e ix arg ] ⟧ᵈ ρ =
        ⟦ Δ ∣ Tm.elim c (Δ.prefix hk)[c].arity P e ix (Tm.ctor c κ ix arg) ⟧ᵈ ρ := fun ρ => by
      rw [Tm.eval_subst2, Sig.eval_up Δ hk c κ, Sig.eval_elim]
      exact (Sig.recVal_fix Δ hk c e ρ κ _ _).symm
    refine ⟨_, RT, by simpa [Tm.eval_subst2] using dT, ?_⟩
    rw [eq]
    simpa [Sig.recVal] using z
  | .elimη (c := c) ht => fun W hW ρ₁ ρ₂ hρ => by
    obtain ⟨_, R, hR, x⟩ := ht.valid hΔ hlow hk hpre W hW ρ₁ ρ₂ hρ
    subst hpre
    have hc : (Fin.castLE hk c).val < k := c.isLt
    obtain ⟨_, _, _, _, entry, level, index, e, rfl⟩ :=
      DecodeAt.mu_left (by simpa using hR : ⊨[W] Dinf.mu c _ ∼ _ ∈[_] R)
    obtain rfl : _ = _ := by simpa using e
    have dmu := Decode.mu entry level index
    cases (hW.fixed _ hc).symm.trans entry
    have η := (x _ (Sig.eta_closed hΔ (hlow _ hc) hW (fun a => cond a ρ₂ ρ₁))).2
    have l := η (some false) none _ _ (PER.refl_left _ index) index
    rw [Decode.per_eq dmu] at l
    exact ⟨_, _, hR, by simpa [Sig.recVal] using l⟩

namespace Realizability

open Realizability

theorem Sig.sound_step {Δ : Sig s} (hΔ : ⊢ Δ)
    (hlow : ∀ c : Fin s, c.val < k → Δ.Sound c (le_of_lt c.isLt)) (hk : k ≤ s) : Δ.Sound k hk :=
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
  ⟨_, Δ.recompute_admissible s (fun _ _ h => by simp at h)
    ⟨0, fun _ _ => rfl⟩⟩

public theorem DefEq.sound {Δ : Sig s} (hΔ : ⊢ Δ) (h : Δ ∣ Γ ⊢ t ≡ t' ∶ τ) (hW : Δ.Admissible s W)
    (hρ : Δ ⊨[W] ρ₁ ≡ ρ₂ ∶ Γ) :
    ∃ k R, (⊨[W] ⟦ Δ ∣ τ ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ τ ⟧ᵈ ρ₂ ∈[k] R) ∧ ⟦ Δ ∣ t ⟧ᵈ ρ₁ ~ ⟦ Δ ∣ t' ⟧ᵈ ρ₂ ∈ₚ R :=
  Sig.sound hΔ _ _ _ _ _ h W hW _ _ hρ

public theorem consistency (hΔ : ⊢ Δ) : ¬ ∃ t, Δ ∣ ∅ ⊢ t ∶ Id (𝓤 1) (𝓤 0) (Π̶ (𝓤 0) (𝓤 0)) := by
  rintro ⟨t, ht⟩
  obtain ⟨W, hW⟩ := Δ.admissible
  obtain ⟨_, _, hR, hr⟩ := ht.sound hΔ hW (Models.nil _ W ∅ ∅)
  obtain ⟨_, _, _, _, e, dT, -, -, rfl⟩ :=
    Decode.id_left (by simpa using hR : ⊨[W] Dinf.id _ _ _ ∼ _ ∈[_] _)
  obtain ⟨_, -, rfl⟩ := DecodeAt.univ_left dT
  obtain ⟨-, -, hu⟩ := hr
  obtain ⟨-, -, rfl⟩ : _ ∧ _ ∧ _ := by simpa using e
  obtain ⟨_, d⟩ := univRel_iff.mp hu
  obtain ⟨_, e', -⟩ := DecodeAt.univ_left d
  simpa using congrArg Dinf.tagOf e'

public theorem consistency_empty {Δ : Sig s} (hΔ : ⊢ Δ) (c : Fin s) (h₀ : Δ[c].arity = 0) :
    ¬ ∃ t j, Δ ∣ ∅ ⊢ t ∶ μ c j := by
  rintro ⟨t, j, ht⟩
  obtain ⟨W, hW⟩ := Δ.admissible
  obtain ⟨_, R, hR, x⟩ := ht.sound hΔ hW (Models.nil _ W ∅ ∅)
  obtain ⟨_, _, _, _, entry, -, -, -, rfl⟩ :=
    DecodeAt.mu_left (by simpa using hR : ⊨[W] Dinf.mu c _ ∼ _ ∈[_] R)
  cases (hW.fixed c c.isLt).symm.trans entry
  exact x ⟨fun _ => ⟨fun _ _ => False, ⟨fun _ _ h => h⟩, ⟨fun _ _ _ h _ => h⟩⟩,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    fun _ _ _ ⟨_, κ, _⟩ => absurd κ.isLt (by simp [Sig.decl] at h₀; omega)

end Realizability
