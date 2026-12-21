module

public import PositiveTT.Syntax.Polarity

theorem Polarity.flip_le_iff : Polarity.flip p ≤ q ↔ p ≤ Polarity.flip q := by
  revert p q; decide

@[simp]
theorem Polarity.mixed_le_iff : ± ≤ p ↔ p = ± := by
  revert p; decide

public theorem Polarity.rigid_le_iff (hq : q ≠ ±) : Polarity.rigid p ≤ q ↔ p ≤ ⊥ := by
  revert p q; decide

public theorem Tm.varPolarity_var_le (hp : p ≠ ±) :
    (# x : Tm s n).varPolarity i ≤ p ↔ i ≠ x := by
  by_cases h : i = x <;> simp [h, hp]

public theorem Tm.varPolarity_pi_le :
    (Π̶ τ υ).varPolarity i ≤ p ↔ τ.varPolarity i ≤ p.flip ∧ υ.varPolarity i.succ ≤ p :=
  sup_le_iff.trans (and_congr_left' Polarity.flip_le_iff)

public theorem Tm.varPolarity_sigma_le :
    (Σ̶ τ υ).varPolarity i ≤ p ↔ τ.varPolarity i ≤ p ∧ υ.varPolarity i.succ ≤ p :=
  sup_le_iff

public theorem Tm.varPolarity_lam_le (hp : p ≠ ±) :
    (ƛ τ t).varPolarity i ≤ p ↔ τ.VarAbsent i ∧ t.varPolarity i.succ ≤ p := by
  simp [Polarity.rigid_le_iff hp, Tm.VarAbsent]

public theorem Tm.varPolarity_pair_le (hp : p ≠ ±) :
    (⸨ a , b ⸩[ υ ]).varPolarity i ≤ p ↔
      υ.VarAbsent i.succ ∧ a.varPolarity i ≤ p ∧ b.varPolarity i ≤ p := by
  simp [Polarity.rigid_le_iff hp, Tm.VarAbsent, and_assoc]

public theorem Tm.varPolarity_refl_le (hp : p ≠ ±) :
    (refl τ a).varPolarity i ≤ p ↔ τ.VarAbsent i ∧ a.VarAbsent i := by
  simp [Polarity.rigid_le_iff hp, Tm.VarAbsent]

public theorem Tm.varPolarity_id_le (hp : p ≠ ±) :
    (Id τ a b).varPolarity i ≤ p ↔ τ.VarAbsent i ∧ a.VarAbsent i ∧ b.VarAbsent i := by
  simp [Polarity.rigid_le_iff hp, Tm.VarAbsent, and_assoc]

public theorem Tm.varPolarity_j_le (hp : p ≠ ±) :
    (J C d q).varPolarity i ≤ p ↔ C.VarAbsent i.succ.succ ∧ d.VarAbsent i ∧ q.VarAbsent i := by
  simp [Polarity.rigid_le_iff hp, Tm.VarAbsent, and_assoc]

public theorem Tm.varPolarity_fst_le (hp : p ≠ ±) :
    (pr₁ t).varPolarity i ≤ p ↔ t.VarAbsent i :=
  Polarity.rigid_le_iff hp

public theorem Tm.varPolarity_snd_le (hp : p ≠ ±) :
    (pr₂ t).varPolarity i ≤ p ↔ t.VarAbsent i :=
  Polarity.rigid_le_iff hp

public theorem Tm.varPolarity_topElim_le (hp : p ≠ ±) :
    (Tm.topElim C d t).varPolarity i ≤ p ↔ C.VarAbsent i.succ ∧ d.VarAbsent i ∧ t.VarAbsent i := by
  simp [Polarity.rigid_le_iff hp, Tm.VarAbsent, and_assoc]

public theorem Tm.varPolarity_elim_le (hp : p ≠ ±) :
    (Tm.elim c k P e ix t).varPolarity i ≤ p ↔
      P.VarAbsent i.succ.succ ∧ (∀ k, (e k).VarAbsent i.succ.succ) ∧ ix.VarAbsent i ∧
        t.VarAbsent i := by
  simp [Polarity.rigid_le_iff hp, Tm.VarAbsent, and_assoc]

public theorem Tm.varPolarity_ctor_le (hp : p ≠ ±) :
    (Tm.ctor c k ix t).varPolarity i ≤ p ↔ ix.VarAbsent i ∧ t.VarAbsent i := by
  simp [Polarity.rigid_le_iff hp, Tm.VarAbsent]

public theorem Tm.varPolarity_app_le (hp : p ≠ ±) :
    (f a).varPolarity i ≤ p ↔
      (f = # i ∧ a.VarAbsent i ∧ ⁺ ≤ p) ∨ (f.VarAbsent i ∧ a.VarAbsent i) := by
  cases f with
  | var x =>
    by_cases hx : x = i
    · subst hx
      by_cases ha : a.varPolarity x = ⊥
      · simp [ha, Tm.VarAbsent]
      · simp [ha, hp, Tm.VarAbsent]
    · simp [hx, Ne.symm hx, Polarity.rigid_le_iff hp, Tm.VarAbsent]
  | _ => simp [Polarity.rigid_le_iff hp, Tm.VarAbsent]

public theorem Tm.varAbsent_of_rigid {t : Tm s n} {p : Polarity} (he : t.varPolarity i = p.rigid)
    (h : t.VarPolar i) : t.VarAbsent i := by
  rw [Tm.VarPolar, Tm.VarPositive, Tm.VarNegative, he] at h
  rw [Tm.VarAbsent, he]
  revert h; cases p <;> decide

public theorem Tm.varAbsent_of_var (h : (# x : Tm s n).VarPolar i) :
    (# x : Tm s n).VarAbsent i := by
  apply (Tm.varPolarity_var_le (by decide)).mpr
  rcases h with h | h <;> exact (Tm.varPolarity_var_le (by decide)).mp h

public theorem Tm.pi_varPolar (h : (Π̶ τ υ).VarPolar i) : τ.VarPolar i ∧ υ.VarPolar i.succ :=
  h.elim (fun h => ⟨.inr (Tm.varPolarity_pi_le.mp h).1, .inl (Tm.varPolarity_pi_le.mp h).2⟩)
    fun h => ⟨.inl (Tm.varPolarity_pi_le.mp h).1, .inr (Tm.varPolarity_pi_le.mp h).2⟩

public theorem Tm.sigma_varPolar (h : (Σ̶ τ υ).VarPolar i) :
    τ.VarPolar i ∧ υ.VarPolar i.succ :=
  h.elim (fun h => ⟨.inl (Tm.varPolarity_sigma_le.mp h).1, .inl (Tm.varPolarity_sigma_le.mp h).2⟩)
    fun h => ⟨.inr (Tm.varPolarity_sigma_le.mp h).1, .inr (Tm.varPolarity_sigma_le.mp h).2⟩

public theorem Tm.app_varPolar {f a : Tm s n} (h : (f a).VarPolar i) :
    (f = # i ∧ a.VarAbsent i ∧ ¬ (f a).VarNegative i) ∨ (f a).VarAbsent i := by
  have key : ∀ p, p ≠ ± → (f a).varPolarity i ≤ p →
      (f = # i ∧ a.VarAbsent i) ∨ (f a).VarAbsent i := fun p hp h =>
    ((Tm.varPolarity_app_le hp).mp h).imp (fun h => ⟨h.1, h.2.1⟩)
      fun h => (Tm.varPolarity_app_le (by decide)).mpr (.inr h)
  rcases h.elim (key ⁺ (by decide)) (key ⁻ (by decide)) with ⟨rfl, ha⟩ | h
  · refine .inl ⟨rfl, ha, fun hn => ?_⟩
    rcases (Tm.varPolarity_app_le (by decide)).mp hn with ⟨-, -, hp⟩ | ⟨hf, -⟩
    · exact absurd hp (by decide)
    · exact (Tm.varPolarity_var_le (by decide)).mp hf rfl
  · exact .inr h

