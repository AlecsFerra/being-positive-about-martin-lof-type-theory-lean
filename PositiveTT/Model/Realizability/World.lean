module

public import PositiveTT.Model.Realizability.Decode
public import PositiveTT.Model.Realizability.Eval

namespace Realizability

open Realizability

@[expose]
public noncomputable def Sig.indexVal (Δ : Sig s) (c : Fin s) : D∞ := ⟦ Δ ∣ (Δ c).index ⟧ᵈ ∅

@[expose]
public noncomputable def Sig.bodyVal (Δ : Sig s) (c : Fin s) (j : Fin (Δ c).arity)
    (X i : D∞) : D∞ :=
  ⟦ Δ ∣ (Δ c).body j ⟧ᵈ (∅ ∷ X ∷ i)

@[expose]
public noncomputable def Sig.idx (Δ : Sig s) (c : Fin s) (S : World) : PER D∞ :=
  Decode.per S (Δ.indexVal c) (Δ.indexVal c)

@[expose]
public noncomputable def Sig.read (Δ : Sig s) (c : Fin s) (S : World) (X : Δ.idx c S →ₚ PER D∞)
    (i x y : D∞) : Prop :=
  ∃ i', ∃ j : Fin (Δ c).arity, ∃ u u', (i ~ i' ∈ₚ Δ.idx c S) ∧ x = Dinf.inj j u ∧
    y = Dinf.inj j u' ∧ u ~ u' ∈ₚ Decode.per (S.set c Δ[c].level _ X)
      (Δ.bodyVal c j (Dinf.fam c) i) (Δ.bodyVal c j (Dinf.fam c) i')

@[expose]
public def Sig.Closed (Δ : Sig s) (c : Fin s) (S : World) (X : Δ.idx c S →ₚ PER D∞) : Prop :=
  ∀ i x y, Δ.read c S X i x y → x ~ y ∈ₚ X i

@[expose]
public noncomputable def Sig.fix (Δ : Sig s) (c : Fin s) (S : World) : Δ.idx c S →ₚ PER D∞ :=
  sInf {X | Δ.Closed c S X}

@[expose]
public noncomputable def Sig.entry (Δ : Sig s) (c : Fin s) (W : World) :
    World.Entry :=
  ⟨Δ[c].level, Δ.idx c (Δ.stage c W), Δ.fix c (Δ.stage c W)⟩

public structure Sig.Admissible (Δ : Sig s) (k : Nat) (W : World) : Prop where
  fixed  : ∀ c : Fin s, c.val < k → W c = some (Δ.entry c W)
  levels : Δ.Levels W

@[expose]
public noncomputable def Sig.recEntry (Δ : Sig s) (k : Nat) (V : World) (c : Fin s) :
    World.Entry :=
  Δ.entry c fun m => if h : m < s ∧ m < k then
      (if _hp : Δ.Prec ⟨m, h.1⟩ c then some (Sig.recEntry Δ k V ⟨m, h.1⟩) else none)
    else V m
termination_by (Δ[c].level, c.val)
decreasing_by exact Prod.lex_def.mpr _hp

@[expose]
public noncomputable def Sig.recompute (Δ : Sig s) (k : Nat) (V : World) : World := fun m =>
  if h : m < s ∧ m < k then some (Sig.recEntry Δ k V ⟨m, h.1⟩) else V m

theorem Sig.entry_congr (Δ : Sig s) (h : Δ.stage c W = Δ.stage c W') :
    Δ.entry c W = Δ.entry c W' := by
  rw [Sig.entry, Sig.entry, h]

theorem Sig.recEntry_level (Δ : Sig s) (k : Nat) (V : World) (m : Fin s) :
    (Δ.recEntry k V m).level = Δ[m].level := by
  rw [Sig.recEntry]
  rfl

public theorem Sig.recompute_admissible (Δ : Sig s) (k : Nat) (hlev : Δ.Levels V) :
    Δ.Admissible k (Δ.recompute k V) := by
  refine ⟨fun c hc => ?_, fun c e he => ?_⟩
  · have e : Δ.recompute k V c = some (Δ.recEntry k V c) := by simp [Sig.recompute, hc]
    rw [e, Sig.recEntry]
    refine congrArg some (Δ.entry_congr (funext fun m => ?_)).symm
    by_cases hm : m < s
    · by_cases hp : Δ.Prec ⟨m, hm⟩ c
      · by_cases hk : m < k <;> simp [Sig.stage, Sig.recompute, hm, hp, hk]
      · simp [Sig.stage, hm, hp]
    · simp [Sig.stage, Sig.recompute, hm]
  · by_cases hc : c.val < k
    · simp [Sig.recompute, hc] at he
      rw [← he]
      exact Δ.recEntry_level k V c
    · exact hlev c e (by simpa [Sig.recompute, hc] using he)

theorem Sig.recEntry_eq {Δ : Sig s} (hW : Δ.Admissible k W) (hc : c.val < k)
    (m : Fin s) (hm : Δ.Prec m c) :
    Δ.recEntry c (Δ.stage c W) m = Δ.entry m W := by
  rw [Sig.recEntry]
  refine Δ.entry_congr (funext fun m' => ?_)
  by_cases hs : m' < s
  · by_cases hp : Δ.Prec ⟨m', hs⟩ m
    · have hpc := hp.trans hm
      by_cases hlt : m' < c.val
      · simp [Sig.stage, hs, hp, hlt, hW.fixed ⟨m', hs⟩ (hlt.trans hc),
          Sig.recEntry_eq hW hc ⟨m', hs⟩ hpc]
      · simp [Sig.stage, hs, hp, hlt, hpc]
    · simp [Sig.stage, hs, hp]
  · have hle := hm.level_le
    simp only [Sig.stage, hs, ↓reduceDIte]
    cases hw : W m' with
    | none => simp
    | some e =>
      simp only [Option.filter]
      split_ifs <;> simp_all <;> omega
termination_by (Δ[m].level, m.val)
decreasing_by exact Prod.lex_def.mpr hp

public theorem Sig.recompute_agree {Δ : Sig s} {c : Fin s} (hW : Δ.Admissible k W) (hc : c.val < k) :
    World.Agree Δ[c].level (Δ.recompute c (Δ.stage c W)) (Δ.stage c W) := by
  unfold World.Agree
  funext n
  unfold World.upTo
  by_cases h : n < s ∧ n < c.val
  · have hn : Δ.recompute c (Δ.stage c W) n = some (Δ.recEntry c (Δ.stage c W) ⟨n, h.1⟩) := by
      simp [Sig.recompute, h]
    rw [hn]
    by_cases hp : Δ.Prec ⟨n, h.1⟩ c
    · rw [Sig.recEntry_eq hW hc _ hp, ← hW.fixed ⟨n, h.1⟩ (h.2.trans hc)]
      simp [Sig.stage, h.1, hp]
    · have hl := Δ.recEntry_level c (Δ.stage c W) ⟨n, h.1⟩
      have hgt : Δ[c].level < Δ[(⟨n, h.1⟩ : Fin s)].level := by grind [Sig.Prec]
      simp [Sig.stage, h.1, hp, Option.filter, hl]
      omega
  · simp [Sig.recompute, h]

public theorem Sig.fix_world {Δ : Sig s} {c : Fin s} (hW : Δ.Admissible k W) (hc : c.val < k) :
    (Δ.stage c W).set c Δ[c].level _ (Δ.fix c (Δ.stage c W)) ≤ W ∧
      ∀ ℓ < Δ[c].level,
        World.Agree ℓ ((Δ.stage c W).set c Δ[c].level _ (Δ.fix c (Δ.stage c W))) W := by
  refine ⟨fun n e h => ?_, fun ℓ hℓ =>
    (World.upTo_set (Δ.stage_self c W) hℓ _ _).trans (Δ.stage_agree hW.levels c ℓ hℓ)⟩
  rw [World.set_apply] at h
  split_ifs at h with e'
  · subst e'
    rw [hW.fixed c hc, ← h]
    rfl
  · exact Δ.stage_le c W n e h

public theorem Sig.fix_le (Δ : Sig s) {c : Fin s} {S : World} {X : Δ.idx c S →ₚ PER D∞}
    (hX : Δ.Closed c S X) : Δ.fix c S ≤ X :=
  sInf_le hX

end Realizability
