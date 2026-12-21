module

public import PositiveTT.Structure.PER
public import PositiveTT.Domains.Dinf
public import PositiveTT.Syntax.Signature
import PositiveTT.Syntax.SignatureProperties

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

public instance : PartialOrder World where
  le W₁ W₂ := ∀ n e, W₁ n = some e → W₂ n = some e
  le_antisymm W₁ W₂ h₁ h₂ := by
    funext n
    cases _ : W₁ n <;> cases _ : W₂ n
    all_goals grind
  le_refl  := by grind
  le_trans := by grind

public theorem World.upTo_le (W : World) : W.upTo k ≤ W := by
  intro n e h
  cases hw : W n <;> grind [World.upTo, Option.filter]

public theorem World.upTo_upTo (W : World) (h : ℓ ≤ k) : (W.upTo k).upTo ℓ = W.upTo ℓ := by
  funext n
  unfold World.upTo
  cases W n <;> simp [Option.filter]
  split_ifs <;> simp_all
  omega

public theorem World.Agree.mono (h : World.Agree k W W') (hle : ℓ ≤ k) : World.Agree ℓ W W' :=
  (W.upTo_upTo hle).symm.trans ((congrArg (World.upTo ℓ) h).trans (W'.upTo_upTo hle))

public theorem World.Agree.symm (h : World.Agree k W W') : World.Agree k W' W := Eq.symm h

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

public theorem Sig.stage_levels {Δ : Sig s} (hlev : Δ.Levels W) (c : Fin s) :
    Δ.Levels (Δ.stage c W) :=
  fun m e h => hlev m e (Δ.stage_le c W m e h)

public theorem Sig.stage_self (Δ : Sig s) (c : Fin s) (W : World) : Δ.stage c W c = none := by
  simp [Sig.stage, Sig.Prec]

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

public structure Sig.StageSpec (Δ : Sig s) where
  idx : (c : Fin s) → World → PER D∞
  fix : (c : Fin s) → (S : World) → idx c S →ₚ PER D∞

@[expose]
public def Sig.StageSpec.entry {Δ : Sig s} (spec : Δ.StageSpec) (c : Fin s) (W : World) :
    World.Entry :=
  ⟨Δ[c].level, spec.idx c (Δ.stage c W), spec.fix c (Δ.stage c W)⟩

public theorem Sig.StageSpec.entry_congr {Δ : Sig s} (spec : Δ.StageSpec)
    (h : Δ.stage c W = Δ.stage c W') : spec.entry c W = spec.entry c W' := by
  rw [Sig.StageSpec.entry, Sig.StageSpec.entry, h]

@[expose]
public def Sig.StageSpec.recEntry {Δ : Sig s} (spec : Δ.StageSpec) (k : Nat) (V : World)
    (c : Fin s) : World.Entry :=
  spec.entry c fun m => if h : m < s ∧ m < k then
      (if _hp : Δ.Prec ⟨m, h.1⟩ c then some (spec.recEntry k V ⟨m, h.1⟩) else none)
    else V m
termination_by (Δ[c].level, c.val)
decreasing_by exact Prod.lex_def.mpr _hp

@[expose]
public def Sig.StageSpec.recompute {Δ : Sig s} (spec : Δ.StageSpec) (k : Nat) (V : World) :
    World := fun m =>
  if h : m < s ∧ m < k then some (spec.recEntry k V ⟨m, h.1⟩) else V m

theorem Sig.StageSpec.recEntry_level {Δ : Sig s} (spec : Δ.StageSpec) (k : Nat) (V : World)
    (m : Fin s) : (spec.recEntry k V m).level = Δ[m].level := by
  rw [Sig.StageSpec.recEntry]
  rfl

public theorem Sig.StageSpec.recompute_fixed {Δ : Sig s} (spec : Δ.StageSpec) (k : Nat)
    (V : World) (c : Fin s) (hc : c.val < k) :
    spec.recompute k V c = some (spec.entry c (spec.recompute k V)) := by
  have e : spec.recompute k V c = some (spec.recEntry k V c) := by
    simp [Sig.StageSpec.recompute, hc]
  rw [e, Sig.StageSpec.recEntry]
  refine congrArg some (spec.entry_congr (funext fun m => ?_)).symm
  by_cases hm : m < s
  · by_cases hp : Δ.Prec ⟨m, hm⟩ c
    · by_cases hk : m < k <;> simp [Sig.stage, Sig.StageSpec.recompute, hm, hp, hk]
    · simp [Sig.stage, hm, hp]
  · simp [Sig.stage, Sig.StageSpec.recompute, hm]

public theorem Sig.StageSpec.recompute_levels {Δ : Sig s} (spec : Δ.StageSpec) (k : Nat)
    (hlev : Δ.Levels V) : Δ.Levels (spec.recompute k V) := by
  intro c e he
  by_cases hc : c.val < k
  · simp [Sig.StageSpec.recompute, hc] at he
    rw [← he]
    exact spec.recEntry_level k V c
  · exact hlev c e (by simpa [Sig.StageSpec.recompute, hc] using he)

public theorem Sig.StageSpec.recompute_entries {Δ : Sig s} (spec : Δ.StageSpec) (k : Nat)
    {P : World.Entry → Prop}
    (hspec : ∀ c S, P ⟨Δ[c].level, spec.idx c S, spec.fix c S⟩)
    (hV : ∀ n e, V n = some e → P e) :
    ∀ n e, spec.recompute k V n = some e → P e := by
  intro n e he
  by_cases h : n < s ∧ n < k
  · simp only [Sig.StageSpec.recompute, h, and_self, dite_true, Option.some.injEq] at he
    rw [Sig.StageSpec.recEntry] at he
    rw [← he]
    exact hspec ⟨n, h.1⟩ _
  · simp only [Sig.StageSpec.recompute, h, dite_false] at he
    exact hV n e he

theorem Sig.StageSpec.recEntry_eq {Δ : Sig s} (spec : Δ.StageSpec) {W : World} {c : Fin s}
    (hfixed : ∀ m : Fin s, m.val < c.val → W m = some (spec.entry m W))
    (m : Fin s) (hm : Δ.Prec m c) :
    spec.recEntry c (Δ.stage c W) m = spec.entry m W := by
  rw [Sig.StageSpec.recEntry]
  refine spec.entry_congr (funext fun m' => ?_)
  by_cases hs : m' < s
  · by_cases hp : Δ.Prec ⟨m', hs⟩ m
    · have hpc := hp.trans hm
      by_cases hlt : m' < c.val
      · simp [Sig.stage, hs, hp, hlt, hfixed ⟨m', hs⟩ hlt,
          spec.recEntry_eq hfixed ⟨m', hs⟩ hpc]
      · simp [Sig.stage, hs, hp, hlt, hpc]
    · simp [Sig.stage, hs, hp]
  · have hle := hm.level_le
    simp only [Sig.stage, hs, ↓reduceDIte, false_and]
    cases hw : W m' with
    | none => rfl
    | some e =>
      simp only [Option.filter]
      split_ifs <;> simp_all
      omega
termination_by (Δ[m].level, m.val)
decreasing_by exact Prod.lex_def.mpr hp

public theorem Sig.StageSpec.recompute_agree {Δ : Sig s} (spec : Δ.StageSpec) {W : World}
    {c : Fin s} (hfixed : ∀ m : Fin s, m.val < c.val → W m = some (spec.entry m W)) :
    World.Agree Δ[c].level (spec.recompute c (Δ.stage c W)) (Δ.stage c W) := by
  unfold World.Agree
  funext n
  unfold World.upTo
  by_cases h : n < s ∧ n < c.val
  · have hn : spec.recompute c (Δ.stage c W) n =
        some (spec.recEntry c (Δ.stage c W) ⟨n, h.1⟩) := by
      simp [Sig.StageSpec.recompute, h]
    rw [hn]
    by_cases hp : Δ.Prec ⟨n, h.1⟩ c
    · rw [spec.recEntry_eq hfixed _ hp, ← hfixed ⟨n, h.1⟩ h.2]
      simp [Sig.stage, h.1, hp]
    · have hl := spec.recEntry_level c (Δ.stage c W) ⟨n, h.1⟩
      have hgt : Δ[c].level < Δ[(⟨n, h.1⟩ : Fin s)].level := by grind [Sig.Prec]
      simp [Sig.stage, h.1, hp, Option.filter, hl]
      omega
  · simp [Sig.StageSpec.recompute, h]

public theorem Sig.StageSpec.fix_world {Δ : Sig s} (spec : Δ.StageSpec) {W : World} {c : Fin s}
    (hc : W c = some (spec.entry c W)) (hlev : Δ.Levels W) :
    (Δ.stage c W).set c Δ[c].level _ (spec.fix c (Δ.stage c W)) ≤ W ∧
      ∀ ℓ < Δ[c].level,
        World.Agree ℓ ((Δ.stage c W).set c Δ[c].level _ (spec.fix c (Δ.stage c W))) W := by
  refine ⟨fun n e h => ?_, fun ℓ hℓ =>
    (World.upTo_set (Δ.stage_self c W) hℓ _ _).trans (Δ.stage_agree hlev c ℓ hℓ)⟩
  rw [World.set_apply] at h
  split_ifs at h with e'
  · subst e'
    rw [hc, ← h]
    rfl
  · exact Δ.stage_le c W n e h
