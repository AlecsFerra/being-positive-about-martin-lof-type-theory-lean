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
