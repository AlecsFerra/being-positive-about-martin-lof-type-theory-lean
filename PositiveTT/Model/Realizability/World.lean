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

public noncomputable abbrev Sig.stageSpec (Δ : Sig s) : Δ.StageSpec where
  idx := Δ.idx
  fix := Δ.fix

@[expose]
public noncomputable def Sig.entry (Δ : Sig s) (c : Fin s) (W : World) : World.Entry :=
  Δ.stageSpec.entry c W

public structure Sig.Admissible (Δ : Sig s) (k : Nat) (W : World) : Prop where
  fixed  : ∀ c : Fin s, c.val < k → W c = some (Δ.entry c W)
  levels : Δ.Levels W

@[expose]
public noncomputable def Sig.recompute (Δ : Sig s) (k : Nat) (V : World) : World :=
  Δ.stageSpec.recompute k V

public theorem Sig.recompute_admissible (Δ : Sig s) (k : Nat) (hlev : Δ.Levels V) :
    Δ.Admissible k (Δ.recompute k V) :=
  ⟨Δ.stageSpec.recompute_fixed k V, Δ.stageSpec.recompute_levels k hlev⟩

public theorem Sig.recompute_agree {Δ : Sig s} {c : Fin s} (hW : Δ.Admissible k W) (hc : c.val < k) :
    World.Agree Δ[c].level (Δ.recompute c (Δ.stage c W)) (Δ.stage c W) :=
  Δ.stageSpec.recompute_agree fun m hm => hW.fixed m (hm.trans hc)

public theorem Sig.fix_world {Δ : Sig s} {c : Fin s} (hW : Δ.Admissible k W) (hc : c.val < k) :
    (Δ.stage c W).set c Δ[c].level _ (Δ.fix c (Δ.stage c W)) ≤ W ∧
      ∀ ℓ < Δ[c].level,
        World.Agree ℓ ((Δ.stage c W).set c Δ[c].level _ (Δ.fix c (Δ.stage c W))) W :=
  Δ.stageSpec.fix_world (hW.fixed c hc) hW.levels

public theorem Sig.fix_le (Δ : Sig s) {c : Fin s} {S : World} {X : Δ.idx c S →ₚ PER D∞}
    (hX : Δ.Closed c S X) : Δ.fix c S ≤ X :=
  sInf_le hX

end Realizability
