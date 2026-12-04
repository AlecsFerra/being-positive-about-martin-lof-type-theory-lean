module

public import PositiveTT.Structure.PER
public import PositiveTT.Domains.Dinf
public import PositiveTT.Syntax.Signature
import PositiveTT.Syntax.SignatureProperties

open Classical

public structure World.Entry where
  level : Nat
  idx   : PER D∞
  fam   : idx →ₚ PER D∞

@[expose]
public def World := Nat → Option World.Entry

@[expose]
public def World.upTo (k : Nat) (W : World) : World := fun n => (W n).filter (·.level ≤ k)

@[expose]
public def World.Agree (k : Nat) (W W' : World) : Prop := W.upTo k = W'.upTo k

public noncomputable instance : SemilatticeInf World where
  le  W₁ W₂   := ∀ n e, W₁ n = some e → W₂ n = some e
  inf W₁ W₂ n := if W₁ n = W₂ n then W₁ n else none
  le_antisymm W₁ W₂ h₁ h₂ := by
    funext n
    cases _ : W₁ n <;> cases _ : W₂ n
    all_goals grind
  le_refl      := by grind
  le_trans     := by grind
  inf_le_left  := by grind
  inf_le_right := by grind
  le_inf       := by grind

public theorem World.inf_apply (W₁ W₂ : World) (n : Nat) :
    (W₁ ⊓ W₂) n = if W₁ n = W₂ n then W₁ n else none := rfl

public theorem World.upTo_le (W : World) : W.upTo k ≤ W := by
  intro n e h
  cases hw : W n <;> grind [World.upTo, Option.filter]

public theorem World.upTo_upTo (W : World) (h : ℓ ≤ k) : (W.upTo k).upTo ℓ = W.upTo ℓ := by
  funext n
  unfold World.upTo
  cases W n <;> simp [Option.filter]
  split_ifs <;> simp_all
  omega

public theorem World.upTo_inf (W₁ W₂ : World) : (W₁ ⊓ W₂).upTo k = W₁.upTo k ⊓ W₂.upTo k := by
  funext n
  cases h₁ : W₁ n <;> cases h₂ : W₂ n <;> grind [World.upTo, Option.filter, World.inf_apply]

public theorem World.Agree.mono (h : World.Agree k W W') (hle : ℓ ≤ k) : World.Agree ℓ W W' :=
  (W.upTo_upTo hle).symm.trans ((congrArg (World.upTo ℓ) h).trans (W'.upTo_upTo hle))

public theorem World.Agree.symm (h : World.Agree k W W') : World.Agree k W' W := Eq.symm h

public theorem World.Agree.inf (h : World.Agree k W₁ W₂) : World.Agree k (W₁ ⊓ W₂) W₂ := by
  unfold World.Agree
  rw [World.upTo_inf, show W₁.upTo k = W₂.upTo k from h, inf_idem]

@[expose]
public def World.set (W : World) (c l : Nat) (A : PER D∞) (F : A →ₚ PER D∞) : World := fun n =>
  if n = c then some ⟨l, A, F⟩ else W n

@[expose]
public def Sig.Prec (Δ : Sig s) (m c : Fin s) : Prop :=
  Δ[m].level < Δ[c].level ∨ (Δ[m].level = Δ[c].level ∧ m.val < c.val)

public instance (Δ : Sig s) (m c : Fin s) : Decidable (Δ.Prec m c) :=
  inferInstanceAs (Decidable (_ ∨ _))

@[expose]
public def Sig.stage (Δ : Sig s) (c : Fin s) (W : World) : World := fun n =>
  if h : n < s then (if Δ.Prec ⟨n, h⟩ c then W n else none)
  else (W n).filter (·.level < Δ[c].level)

@[expose]
public def Sig.Levels (Δ : Sig s) (W : World) : Prop :=
  ∀ c : Fin s, ∀ e, W c = some e → e.level = Δ[c].level

@[expose]
public def World.Finite (W : World) : Prop := ∃ N, ∀ n, N ≤ n → W n = none

public structure Sig.StageLike (Δ : Sig s) (c : Fin s) (W V : World) : Prop where
  code  : ∀ m, m < s → m ≠ c.val → V m = Δ.stage c W m
  fresh : ∀ m, s ≤ m → (V m).filter (·.level < Δ[c].level) = Δ.stage c W m

@[expose]
public def World.Fresh (W : World) (c : Fin s) (a : Nat) : Prop :=
  a = c.val ∨ (s ≤ a ∧ W a = none)

public theorem Sig.Prec.trans {Δ : Sig s} (h : Δ.Prec a b) (h' : Δ.Prec b c) : Δ.Prec a c := by
  grind [Sig.Prec]

public theorem Sig.Prec.level_le {Δ : Sig s} (h : Δ.Prec a b) : Δ[a].level ≤ Δ[b].level := by
  grind [Sig.Prec]

public theorem Sig.Prec.ne {Δ : Sig s} (h : Δ.Prec a b) : a ≠ b := by
  grind [Sig.Prec]

public theorem Sig.stage_le (Δ : Sig s) (c : Fin s) (W : World) : Δ.stage c W ≤ W := by
  intro n e h
  by_cases hs : n < s
  · by_cases hp : Δ.Prec ⟨n, hs⟩ c <;> simp_all [Sig.stage]
  · simp [Sig.stage, hs] at h
    cases hw : W n <;> simp_all

public theorem Sig.stage_agree {Δ : Sig s} (hlev : Δ.Levels W) (c : Fin s) :
    ∀ ℓ < Δ[c].level, World.Agree ℓ (Δ.stage c W) W := by
  intro ℓ hℓ
  unfold World.Agree
  funext n
  unfold World.upTo
  by_cases hs : n < s
  · by_cases hp : Δ.Prec ⟨n, hs⟩ c
    · simp [Sig.stage, hs, hp]
    · cases h : W n with
      | none => simp [Sig.stage, hs, hp]
      | some e =>
        have he := hlev ⟨n, hs⟩ e h
        have hlt : ℓ < e.level := by grind [Sig.Prec]
        simp [Sig.stage, hs, hp, Option.filter]
        omega
  · cases h : W n with
    | none => simp [Sig.stage, hs, h]
    | some e =>
      by_cases he : e.level ≤ ℓ
      · simp [Sig.stage, hs, h, Option.filter, he, lt_of_le_of_lt he hℓ]
      · simp [Sig.stage, hs, h, Option.filter, he]
        split_ifs <;> simp [he]

public theorem Sig.stageLike_stage (Δ : Sig s) (c : Fin s) (W : World) :
    Δ.StageLike c W (Δ.stage c W) := by
  refine ⟨fun _ _ _ => rfl, fun m hm => ?_⟩
  cases h : W m <;> simp [Sig.stage, show ¬ m < s by omega, h, Option.filter]
  split_ifs <;> simp_all

public theorem Sig.stage_levels {Δ : Sig s} (hlev : Δ.Levels W) (c : Fin s) :
    Δ.Levels (Δ.stage c W) :=
  fun m e h => hlev m e (Δ.stage_le c W m e h)

public theorem World.Finite.stage (hfin : W.Finite) (Δ : Sig s) (c : Fin s) :
    (Δ.stage c W).Finite := by
  obtain ⟨N, hN⟩ := hfin
  refine ⟨N, fun n hn => ?_⟩
  cases h : Δ.stage c W n with
  | none => rfl
  | some e => simpa [hN n hn] using Δ.stage_le c W n e h

public theorem Sig.stage_self (Δ : Sig s) (c : Fin s) (W : World) : Δ.stage c W c = none := by
  simp [Sig.stage, Sig.Prec]

public theorem Sig.StageLike.le {Δ : Sig s} {c : Fin s} (hV : Δ.StageLike c W V) :
    Δ.stage c W ≤ V := by
  intro m e h
  by_cases hs : m < s
  · by_cases hm : m = c.val
    · subst hm
      simp [Δ.stage_self c W] at h
    · rw [hV.code m hs hm]
      exact h
  · rw [← hV.fresh m (by omega)] at h
    cases hv : V m <;> simp_all [Option.filter]

public theorem Sig.StageLike.agree {Δ : Sig s} {c : Fin s} (hV : Δ.StageLike c W V)
    (hlev : Δ.Levels V) : ∀ ℓ < Δ[c].level, World.Agree ℓ (Δ.stage c W) V := by
  intro ℓ hℓ
  unfold World.Agree
  funext m
  unfold World.upTo
  by_cases hs : m < s
  · by_cases hm : m = c.val
    · subst hm
      rw [Δ.stage_self c W]
      cases h : V c with
      | none => rfl
      | some e =>
        have he := hlev c e h
        simp [Option.filter]
        omega
    · rw [hV.code m hs hm]
  · rw [← hV.fresh m (by omega)]
    cases h : V m with
    | none => rfl
    | some e =>
      by_cases he : e.level ≤ ℓ
      · simp [Option.filter, he, lt_of_le_of_lt he hℓ]
      · simp [Option.filter, he]
        split_ifs <;> simp [he]

public theorem World.set_apply (W : World) (c l n : Nat) (A : PER D∞) (F : A →ₚ PER D∞) :
    W.set c l A F n = if n = c then some ⟨l, A, F⟩ else W n := by
  rfl

public theorem World.le_set {W : World} (ha : W a = none) (A : PER D∞) (F : A →ₚ PER D∞) :
    W ≤ W.set a l A F := by
  intro n e h
  grind [World.set_apply]

public theorem World.upTo_set {W : World} (ha : W a = none) (h : ℓ < l) (A : PER D∞)
    (F : A →ₚ PER D∞) :
    (W.set a l A F).upTo ℓ = W.upTo ℓ := by
  funext n
  grind [World.upTo, World.set_apply, Option.filter]

public theorem World.Finite.fresh {W : World} (hfin : W.Finite)
    (s : Nat) : ∃ a, s ≤ a ∧ W a = none := by
  obtain ⟨N, hN⟩ := hfin
  exact ⟨max N s, le_max_right _ _, hN _ (le_max_left _ _)⟩

public theorem Sig.stage_none {Δ : Sig s} (ha : W.Fresh c a) : Δ.stage c W a = none := by
  rcases ha with rfl | ⟨hs, hw⟩
  · exact Δ.stage_self c W
  · simp [Sig.stage, show ¬ a < s by omega, hw]

public theorem Sig.stageLike_set {Δ : Sig s} (hlev : Δ.Levels W) (ha : W.Fresh c a) (A : PER D∞)
    (F : A →ₚ PER D∞) : Δ.StageLike c W ((Δ.stage c W).set a Δ[c].level A F) ∧
      Δ.Levels ((Δ.stage c W).set a Δ[c].level A F) := by
  refine ⟨⟨fun m hm hmc => ?_, fun m hm => ?_⟩, fun m e h => ?_⟩
  · have : m ≠ a := by rcases ha with rfl | ⟨hs, -⟩ <;> omega
    simp [World.set_apply, this]
  · by_cases e : m = a
    · subst e
      simp [World.set_apply, Option.filter, Δ.stage_none ha]
    · simp [World.set_apply, e, Sig.stage, show ¬ m < s by omega, Option.filter]
      cases W m <;> simp
      split_ifs <;> simp_all
  · rw [World.set_apply] at h
    split_ifs at h with e'
    · rcases ha with rfl | ⟨hs, -⟩
      · obtain rfl : m = c := Fin.ext e'
        cases h
        rfl
      · omega
    · exact Δ.stage_levels hlev c m e h

public theorem World.Finite.set {W : World} (hfin : W.Finite) (a l : Nat) (A : PER D∞)
    (F : A →ₚ PER D∞) :
    (W.set a l A F).Finite := by
  obtain ⟨N, hN⟩ := hfin
  refine ⟨max N (a + 1), fun n hn => ?_⟩
  grind [World.set_apply]

public theorem World.inf_set {S : World} (hc : S c = none) (hc' : S c' = none) (hne : c ≠ c')
    (A A' : PER D∞) (F : A →ₚ PER D∞) (F' : A' →ₚ PER D∞) :
    S.set c l A F ⊓ S.set c' l A' F' = S := by
  funext n
  grind [World.set_apply, World.inf_apply]

public theorem World.set_comm (W : World) (h : a ≠ b) (A : PER D∞) (F : A →ₚ PER D∞) (A' : PER D∞)
    (F' : A' →ₚ PER D∞) : (W.set a l A F).set b l' A' F' = (W.set b l' A' F').set a l A F := by
  funext n
  grind [World.set_apply]

public theorem World.bddAbove_set {S : World} (hc : S c = none) (hc' : S c' = none) (hne : c ≠ c')
    (A A' : PER D∞) (F : A →ₚ PER D∞) (F' : A' →ₚ PER D∞) :
    BddAbove ({S.set c l A F, S.set c' l A' F'} : Set World) := by
  refine ⟨(S.set c l A F).set c' l A' F', ?_⟩
  rintro V (rfl | rfl)
  · apply World.le_set
    simp [World.set_apply, hne.symm, hc']
  · rw [World.set_comm S hne]
    apply World.le_set
    simp [World.set_apply, hne, hc]
