module

public import PositiveTT.Model.Normalization.Eval
public import PositiveTT.Model.Normalization.Decode

namespace Normalization

open Normalization

@[expose]
public noncomputable def Sig.indexVal (Δ : Sig s) (c : Fin s) : D∞ := ⟦ Δ ∣ (Δ c).index ⟧ᵈ ∅

@[expose]
public noncomputable def Sig.bodyVal (Δ : Sig s) (c : Fin s) (k : Fin (Δ c).arity) (X i : D∞) :
    D∞ :=
  ⟦ Δ ∣ (Δ c).body k ⟧ᵈ (∅ ∷ X ∷ i)

@[expose]
public noncomputable def Sig.idx (Δ : Sig s) (c : Fin s) (S : World) : PER D∞ :=
  Decode.per S (Sig.indexVal Δ c) (Sig.indexVal Δ c)

@[expose]
public noncomputable def Sig.read (Δ : Sig s) (c : Fin s) (S : World) (X : Sig.idx Δ c S →ₚ PER D∞)
    (i x y : D∞) : Prop :=
  ∃ i', ∃ k : Fin (Δ c).arity, ∃ u u', (i ~ i' ∈ₚ Sig.idx Δ c S) ∧ x = Dinf.inj c k u ∧
    y = Dinf.inj c k u' ∧ u ~ u' ∈ₚ Decode.per (S.set c Δ[c].level _ X)
      (Sig.bodyVal Δ c k (Dinf.strictFam c) i) (Sig.bodyVal Δ c k (Dinf.strictFam c) i')

@[expose]
public def GoodFam (X : A →ₚ PER D∞) : Prop := ∀ i, i ~ i ∈ₚ A → (X i).Good

@[expose]
public def Sig.Closed (Δ : Sig s) (c : Fin s) (S : World) (X : Sig.idx Δ c S →ₚ PER D∞) : Prop :=
  ∀ i x y, Sig.read Δ c S X i x y → x ~ y ∈ₚ X i

@[expose]
public noncomputable def Sig.fix (Δ : Sig s) (c : Fin s) (S : World) : Sig.idx Δ c S →ₚ PER D∞ :=
  sInf {X | GoodFam X ∧ Sig.Closed Δ c S X}

public noncomputable abbrev Sig.stageSpec (Δ : Sig s) : Δ.StageSpec := ⟨Sig.idx Δ, Sig.fix Δ⟩

@[expose]
public noncomputable def Sig.entry (Δ : Sig s) (c : Fin s) (W : World) : World.Entry :=
  (Sig.stageSpec Δ).entry c W

public structure Sig.Admissible (Δ : Sig s) (k : Nat) (W : World) : Prop where
  fixed  : ∀ c : Fin s, c.val < k → W c = some (Sig.entry Δ c W)
  levels : Δ.Levels W
  good   : W.Good

@[expose]
public noncomputable def Sig.recompute (Δ : Sig s) (k : Nat) (V : World) : World :=
  (Sig.stageSpec Δ).recompute k V

@[expose]
public def nonBot : PER D∞ where
  rel x y := x ≠ ⊥ ∧ y ≠ ⊥
  sym := ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
  tra := ⟨fun _ _ _ h h' => ⟨h.1, h'.2⟩⟩

public theorem Sig.nonBot_closed (Δ : Sig s) (c : Fin s) (S : World) :
    Sig.Closed Δ c S (PERRespND.const _ nonBot) := by
  rintro _ _ _ ⟨_, k, u, u', -, rfl, rfl, -⟩
  exact ⟨by simp, by simp⟩

public theorem Sig.fix_good (Δ : Sig s) (c : Fin s) (S : World) : GoodFam (Sig.fix Δ c S) := by
  intro i hi
  have top : GoodFam (PERRespND.const (Sig.idx Δ c S) nonBot) := fun _ _ =>
    ⟨⟨by simp, by simp⟩, fun _ _ h => h.1⟩
  refine ⟨fun X hX => (hX.1 i hi).1, fun x y r => ?_⟩
  exact (show ∀ F ∈ {X | GoodFam X ∧ Sig.Closed Δ c S X}, x ~ y ∈ₚ F i from r) _
    ⟨top, Sig.nonBot_closed Δ c S⟩ |>.1

public theorem Sig.fix_le (Δ : Sig s) (c : Fin s) (S : World) {X : Sig.idx Δ c S →ₚ PER D∞}
    (hX : GoodFam X) (hc : Sig.Closed Δ c S X) : Sig.fix Δ c S ≤ X :=
  sInf_le ⟨hX, hc⟩

public theorem Sig.fix_cases {Δ : Sig s} {c : Fin s} {S : World} (h : x ~ y ∈ₚ (Sig.fix Δ c S) i) :
    (x = Dinf.ne ∧ y = Dinf.ne) ∨
      ∃ (k : Nat) (u u' : D∞), x = Dinf.inj c k u ∧ y = Dinf.inj c k u' := by
  have tag : ∀ {k k' : Nat} {u u'}, Dinf.inj c k u = Dinf.inj c k' u' → k = k' := fun e => by
    simpa using congrArg Dinf.tagOf e
  let T : PER D∞ :=
    { rel x y := (x = Dinf.ne ∧ y = Dinf.ne) ∨
        ∃ (k : Nat) (u u' : D∞), x = Dinf.inj c k u ∧ y = Dinf.inj c k u'
      sym := ⟨fun _ _ h => h.imp (fun ⟨a, b⟩ => ⟨b, a⟩) fun ⟨k, u, u', a, b⟩ => ⟨k, u', u, b, a⟩⟩
      tra := by
        constructor
        rintro _ _ _ (⟨rfl, rfl⟩ | ⟨k, u, u', rfl, rfl⟩) (⟨h₁, rfl⟩ | ⟨k', v, v', h₁, rfl⟩)
        · exact .inl ⟨rfl, rfl⟩
        · exact absurd (congrArg Dinf.tagOf h₁) (by simp)
        · exact absurd (congrArg Dinf.tagOf h₁) (by simp)
        · obtain rfl := tag h₁
          exact .inr ⟨k, u, v', rfl, rfl⟩ }
  have good : GoodFam (PERRespND.const (Sig.idx Δ c S) T) := fun _ _ =>
    ⟨.inl ⟨rfl, rfl⟩, fun x _ h => by rcases h with ⟨rfl, -⟩ | ⟨_, _, _, rfl, -⟩ <;> simp⟩
  have closed : Sig.Closed Δ c S (PERRespND.const _ T) := by
    rintro _ _ _ ⟨_, k, u, u', -, rfl, rfl, -⟩
    exact .inr ⟨k, u, u', rfl, rfl⟩
  exact h _ ⟨good, closed⟩

public theorem Sig.recompute_admissible (Δ : Sig s) (k : Nat) (hlev : Δ.Levels V)
    (hgood : V.Good) : Δ.Admissible k (Sig.recompute Δ k V) :=
  ⟨(Sig.stageSpec Δ).recompute_fixed k V, (Sig.stageSpec Δ).recompute_levels k hlev,
    fun c l A F => (Sig.stageSpec Δ).recompute_entries k (P := fun e => GoodFam e.fam)
      (Sig.fix_good Δ) (fun n e => hgood n e.level e.idx e.fam) c ⟨l, A, F⟩⟩

public theorem Sig.recompute_agree {Δ : Sig s} {c : Fin s} (hW : Δ.Admissible k W)
    (hc : c.val < k) : World.Agree Δ[c].level (Sig.recompute Δ c (Δ.stage c W)) (Δ.stage c W) :=
  (Sig.stageSpec Δ).recompute_agree fun m hm => hW.fixed m (hm.trans hc)

public theorem Sig.fix_world {Δ : Sig s} {c : Fin s} (hW : Δ.Admissible k W) (hc : c.val < k) :
    (Δ.stage c W).set c Δ[c].level _ (Sig.fix Δ c (Δ.stage c W)) ≤ W ∧
      ∀ ℓ < Δ[c].level,
        World.Agree ℓ ((Δ.stage c W).set c Δ[c].level _ (Sig.fix Δ c (Δ.stage c W))) W :=
  (Sig.stageSpec Δ).fix_world (hW.fixed c hc) hW.levels

public theorem World.Good.stage (hW : W.Good) (Δ : Sig s) (c : Fin s) : (Δ.stage c W).Good :=
  fun m l A F h => hW m l A F (Δ.stage_le c W m _ h)

public theorem World.Good.set {W : World} {A : PER D∞} {X : A →ₚ PER D∞} (hW : W.Good)
    (hX : GoodFam X) (a l : Nat) : (W.set a l A X).Good := by
  intro m l' A' F h
  rw [World.set_apply] at h
  split_ifs at h
  · cases h
    exact hX
  · exact hW m l' A' F h

end Normalization
