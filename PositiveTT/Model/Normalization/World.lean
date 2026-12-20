module

public import PositiveTT.Model.Normalization.Eval
public import PositiveTT.Model.Normalization.Decode

namespace Normalization

open Normalization

@[expose]
public noncomputable def Sig.indexVal (Δ : Sig s) (c : Fin s) : D∞ := ⟦ Δ ∣ (Δ c).index ⟧ᵈ ∅

@[expose]
public noncomputable def Sig.bodyVal (Δ : Sig s) (c : Fin s) (k : Fin (Δ c).arity) (X i : D∞) : D∞ :=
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

@[expose]
public noncomputable def Sig.entry (Δ : Sig s) (c : Fin s) (W : World) : World.Entry :=
  ⟨Δ[c].level, Sig.idx Δ c (Δ.stage c W), Sig.fix Δ c (Δ.stage c W)⟩

public structure Sig.Admissible (Δ : Sig s) (k : Nat) (W : World) : Prop where
  fixed  : ∀ c : Fin s, c.val < k → W c = some (Sig.entry Δ c W)
  levels : Δ.Levels W
  finite : W.Finite
  good   : W.Good

@[expose]
public noncomputable def Sig.recEntry (Δ : Sig s) (k : Nat) (V : World) (c : Fin s) : World.Entry :=
  Sig.entry Δ c fun m => if h : m < s ∧ m < k then
      (if _hp : Δ.Prec ⟨m, h.1⟩ c then some (Sig.recEntry Δ k V ⟨m, h.1⟩) else none)
    else V m
termination_by (Δ[c].level, c.val)
decreasing_by exact Prod.lex_def.mpr _hp

@[expose]
public noncomputable def Sig.recompute (Δ : Sig s) (k : Nat) (V : World) : World := fun m =>
  if h : m < s ∧ m < k then some (Sig.recEntry Δ k V ⟨m, h.1⟩) else V m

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
    (x = Dinf.ne ∧ y = Dinf.ne) ∨ ∃ (k : Nat) (u u' : D∞), x = Dinf.inj c k u ∧ y = Dinf.inj c k u' := by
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

theorem Sig.entry_congr (Δ : Sig s) (h : Δ.stage c W = Δ.stage c W') : Sig.entry Δ c W = Sig.entry Δ c W' := by
  rw [Sig.entry, Sig.entry, h]

theorem Sig.recEntry_level (Δ : Sig s) (k : Nat) (V : World) (m : Fin s) :
    (Sig.recEntry Δ k V m).level = Δ[m].level := by
  rw [Sig.recEntry]
  rfl

public theorem Sig.recompute_admissible (Δ : Sig s) (k : Nat) (hlev : Δ.Levels V)
    (hfin : V.Finite) (hgood : V.Good) : Δ.Admissible k (Sig.recompute Δ k V) := by
  refine ⟨fun c hc => ?_, fun c e he => ?_, ?_, fun c l A F he => ?_⟩
  · have e : Sig.recompute Δ k V c = some (Sig.recEntry Δ k V c) := by simp [Sig.recompute, hc]
    rw [e, Sig.recEntry]
    refine congrArg some (Sig.entry_congr Δ (funext fun m => ?_)).symm
    by_cases hm : m < s
    · by_cases hp : Δ.Prec ⟨m, hm⟩ c
      · by_cases hk : m < k <;> simp [Sig.stage, Sig.recompute, hm, hp, hk]
      · simp [Sig.stage, hm, hp]
    · simp [Sig.stage, Sig.recompute, hm]
  · by_cases hc : c.val < k
    · simp [Sig.recompute, hc] at he
      rw [← he]
      exact Sig.recEntry_level Δ k V c
    · exact hlev c e (by simpa [Sig.recompute, hc] using he)
  · obtain ⟨N, hN⟩ := hfin
    refine ⟨max N s, fun n hn => ?_⟩
    have h : ¬ (n < s ∧ n < k) := by omega
    simp [Sig.recompute, h, hN n (le_of_max_le_left hn)]
  · by_cases h : c < s ∧ c < k
    · simp only [Sig.recompute, h, and_self, dite_true, Option.some.injEq] at he
      rw [Sig.recEntry] at he
      cases he
      exact Sig.fix_good Δ _ _
    · simp only [Sig.recompute, h, dite_false] at he
      exact hgood c l A F he

theorem Sig.recEntry_eq {Δ : Sig s} (hW : Δ.Admissible k W) (hc : c.val < k)
    (hV : Δ.StageLike c W V) (m : Fin s) (hm : Δ.Prec m c) : Sig.recEntry Δ c V m = Sig.entry Δ m W := by
  rw [Sig.recEntry]
  refine Sig.entry_congr Δ (funext fun m' => ?_)
  by_cases hs : m' < s
  · by_cases hp : Δ.Prec ⟨m', hs⟩ m
    · have hpc := hp.trans hm
      by_cases hlt : m' < c.val
      · simp [Sig.stage, hs, hp, hlt, hW.fixed ⟨m', hs⟩ (hlt.trans hc),
          Sig.recEntry_eq hW hc hV ⟨m', hs⟩ hpc]
      · have hne : m' ≠ c.val := fun h => hpc.ne (Fin.ext h)
        simp [Sig.stage, hs, hp, hlt, hV.code m' hs hne, hpc]
    · simp [Sig.stage, hs, hp]
  · have hle := hm.level_le
    have e := hV.fresh m' (by omega)
    simp [Sig.stage, hs] at e ⊢
    cases hv : V m' <;> cases hw : W m' <;> simp_all [Option.filter]
    · exact hle.trans e
    · exact hle.trans e
    · split_ifs at e ⊢ <;> simp_all <;> omega
termination_by (Δ[m].level, m.val)
decreasing_by exact Prod.lex_def.mpr hp

public theorem Sig.recompute_agree {Δ : Sig s} (hW : Δ.Admissible k W) (hc : c.val < k)
    (hV : Δ.StageLike c W V) : World.Agree Δ[c].level (Sig.recompute Δ c V) V := by
  unfold World.Agree
  funext n
  unfold World.upTo
  by_cases h : n < s ∧ n < c.val
  · have hn : Sig.recompute Δ c V n = some (Sig.recEntry Δ c V ⟨n, h.1⟩) := by simp [Sig.recompute, h]
    rw [hn, hV.code n h.1 (Nat.ne_of_lt h.2)]
    by_cases hp : Δ.Prec ⟨n, h.1⟩ c
    · rw [Sig.recEntry_eq hW hc hV _ hp, ← hW.fixed ⟨n, h.1⟩ (h.2.trans hc)]
      simp [Sig.stage, h.1, hp]
    · have hl := Sig.recEntry_level Δ c V ⟨n, h.1⟩
      have hgt : Δ[c].level < Δ[(⟨n, h.1⟩ : Fin s)].level := by grind [Sig.Prec]
      simp [Sig.stage, h.1, hp, Option.filter, hl]
      omega
  · simp [Sig.recompute, h]

public theorem Sig.fix_world {Δ : Sig s} {c : Fin s} (hW : Δ.Admissible k W) (hc : c.val < k) :
    (Δ.stage c W).set c Δ[c].level _ (Sig.fix Δ c (Δ.stage c W)) ≤ W ∧
      ∀ ℓ < Δ[c].level,
        World.Agree ℓ ((Δ.stage c W).set c Δ[c].level _ (Sig.fix Δ c (Δ.stage c W))) W := by
  refine ⟨fun n e h => ?_, fun ℓ hℓ =>
    (World.upTo_set (Δ.stage_self c W) hℓ _ _).trans (Δ.stage_agree hW.levels c ℓ hℓ)⟩
  rw [World.set_apply] at h
  split_ifs at h with e'
  · subst e'
    rw [hW.fixed c hc, ← h]
    rfl
  · exact Δ.stage_le c W n e h

public theorem World.Good.stage (hW : W.Good) (Δ : Sig s) (c : Fin s) : (Δ.stage c W).Good :=
  fun m l A F h => hW m l A F (Δ.stage_le c W m _ h)

public theorem World.Good.set {W : World} {A : PER D∞} {X : A →ₚ PER D∞} (hW : W.Good) (hX : GoodFam X)
    (a l : Nat) : (W.set a l A X).Good := by
  intro m l' A' F h
  rw [World.set_apply] at h
  split_ifs at h
  · cases h
    exact hX
  · exact hW m l' A' F h

namespace Decode

public theorem set (ha : W a = none) (hk : k ≤ l) (A : PER D∞) (F : A →ₚ PER D∞)
    (d : ⊨[W] u ∼ v ∈[k] R) : ⊨[W.set a l A F] u ∼ v ∈[k] R :=
  Decode.extend (World.le_set ha A F)
    (fun _ hℓ => (World.upTo_set ha (lt_of_lt_of_le hℓ hk) A F).symm) d

public theorem set_left {S : World} (hb : S b = none) (hab : a ≠ b)
    (d : ⊨[S.set a l I X] t₁ ∼ t₂ ∈[l] τ) : ⊨[(S.set a l I X).set b l I Y] t₁ ∼ t₂ ∈[l] τ :=
  Decode.set (by simp [World.set_apply, Ne.symm hab, hb]) le_rfl I Y d

public theorem set_right {S : World} (ha : S a = none) (hab : a ≠ b)
    (d : ⊨[S.set b l I Y] t₁ ∼ t₂ ∈[l] τ) : ⊨[(S.set a l I X).set b l I Y] t₁ ∼ t₂ ∈[l] τ := by
  rw [World.set_comm S hab I X I Y]
  exact Decode.set (by simp [World.set_apply, hab, ha]) le_rfl I X d

end Decode


end Normalization
