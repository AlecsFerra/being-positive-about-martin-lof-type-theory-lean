module

public import PositiveTT.Typing.Typing
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties

public inductive LookupCtx.Inv (Γ : Ctx s n) (τ : Tm s n) (i : Fin (n + 1))
    (υ : Tm s (n + 1)) : Prop where
| here (hi : i = 0) (hυ : υ = τ.weaken)
| there (j : Fin n) (τ' : Tm s n) (hi : i = j.succ) (hυ : υ = τ'.weaken) (hj : Γ ∋ j ∶ τ')

public theorem LookupCtx.inv (h : Γ₀ ∋ i ∶ υ) (hΓ : Γ₀ = Γ ∷ τ) : LookupCtx.Inv Γ τ i υ := by
  cases h with
  | here =>
    obtain ⟨rfl, rfl⟩ := Env.cons_inj hΓ
    exact .here rfl rfl
  | there hj =>
    obtain ⟨rfl, rfl⟩ := Env.cons_inj hΓ
    exact .there _ _ rfl rfl hj

public theorem DefEq.wf_left (h : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ) : Δ ∣ Γ ⊢ t₁ ∶ τ :=
  h.trans h.symm

public theorem DefEq.wf_right (h : Δ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ) : Δ ∣ Γ ⊢ t₂ ∶ τ :=
  h.symm.trans h

public structure Entry.Wf (Δ : Sig s) (E : Entry s) : Prop where
  index    : ∃ ℓI ≤ E.level, Δ ∣ ∅ ⊢ E.index ∶ 𝓤 ℓI
  body     : ∀ k, ∃ ℓ₀ ≤ E.level,
    Δ ∣ ∅ ∷ Π̶ E.index (𝓤 E.level) ∷ ⇡ E.index ⊢ E.body k ∶ 𝓤 ℓ₀
  positive : ∀ k, (E.body k).VarPositive 1

public theorem WfSig.entry_wf : ∀ {s : Nat} {Δ : Sig s}, ⊢ Δ → ∀ (c : Fin s),
    (Δ c).Wf (Δ.prefix (le_of_lt c.isLt))
  | _, _, .empty, c => c.elim0
  | _, _, .decl hΔ₀ hleI hI hB hle hpos, c => by
    induction c using Fin.lastCases with
    | last =>
      rw [Env.cons_last, Sig.prefix_cons_last]
      exact ⟨⟨_, hleI, hI⟩, fun k => ⟨_, hle k, hB k⟩, hpos⟩
    | cast c' =>
      rw [Env.cons_castSucc, Sig.prefix_cons_castSucc]
      exact WfSig.entry_wf hΔ₀ c'

public theorem Sig.body_varPositive {Δ : Sig s} (hΔ : ⊢ Δ) (c : Fin s) (k : Fin (Δ c).arity) :
    ((Δ c).body k).VarPositive 1 :=
  (WfSig.entry_wf hΔ c).positive k

public theorem Sig.body_typed {Δ : Sig s} (hΔ : ⊢ Δ) (c : Fin s) (k : Fin (Δ c).arity) :
    ∃ ℓ₀ ≤ (Δ c).level, Δ.prefix (le_of_lt c.isLt) ∣ ∅ ∷ Π̶ (Δ c).index (𝓤 (Δ c).level) ∷
      ⇡ (Δ c).index ⊢ (Δ c).body k ∶ 𝓤 ℓ₀ :=
  (WfSig.entry_wf hΔ c).body k
