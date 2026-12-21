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
