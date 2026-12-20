module

public import PositiveTT.Domains.ScottContinuous
public import Mathlib.Data.Vector.Defs
import Mathlib.Data.Vector.Basic

public inductive ApproxZero : Type υ | bot

public instance : CompletePartialOrder ApproxZero where
  le x y      := True
  le_refl     := by intros; trivial
  le_trans    := by intros; trivial
  le_antisymm := by intros; trivial
  bot         := .bot
  bot_le      := by intros; trivial
  sSup s      := .bot
  lubOfDirected := by
    intro c p; constructor
    all_goals intro x y; cases x; simp

public inductive Tag : Type where
| univ (ℓ : Nat) | pi              | lam  | sigma
| pair           | id              | refl | ne
| mu   (c : Nat) | inj (c k : Nat) | top  | star
deriving Repr, DecidableEq

@[expose]
public def Tag.arity : Tag → Nat × Nat
| univ _ => (0, 0)  | pi   => (1, 1) | lam  => (0, 1) | sigma => (1, 1)
| pair   => (2, 0)  | id   => (3, 0) | refl => (0, 0) | mu _  => (1, 0)
| inj _ _ => (1, 0) | top  => (0, 0) | star => (0, 0) | ne    => (0, 0)

public inductive Approx (ρ : Type υ) [ρo : Preorder ρ] where
| bot : Approx ρ
| op (t : Tag) (_ : List.Vector ρ t.arity.1) (_ : List.Vector (ρ →ₛ ρ) t.arity.2) : Approx ρ

public instance [Preorder ρ] : LE (Approx ρ) where
  le x y := match x, y with
  | .bot, _                    => True
  | .op t₁ v₁ w₁, .op t₂ v₂ w₂ => ∃ h : t₁ = t₂,
      (∀ i,   v₁.get i   ≤ v₂.get (h ▸ i))
    ∧ (∀ j x, w₁.get j x ≤ w₂.get (h ▸ j) x)
  | _, _ => False

@[simp]
public theorem Approx.bot_le [Preorder ρ] (x : Approx ρ) : .bot ≤ x := by
  cases x <;> simp [LE.le]

@[expose]
public def Approx.tag [Preorder ρ] : Approx ρ → Option Tag
  | .bot => none
  | .op t _ _ => some t

public instance [Preorder ρ] : OrderBot (Approx ρ) where
  bot := .bot
  bot_le := by simp

@[simp]
public theorem Approx.tag_bot [Preorder ρ] : (⊥ : Approx ρ).tag = none := rfl

@[simp]
public theorem Approx.tag_bot' [Preorder ρ] : (Approx.bot : Approx ρ).tag = none := rfl

@[simp]
public theorem Approx.tag_op [Preorder ρ] {v : List.Vector ρ t.arity.1} {w} :
    (Approx.op t v w : Approx ρ).tag = some t := rfl

public instance [Preorder ρ] : Preorder (Approx ρ) where
  le_refl := by
    intro x
    cases x <;> simp_all [LE.le]
  le_trans := by
    intro x y z hxy hyz
    cases x <;> cases y <;> cases z
    all_goals simp_all [LE.le]
    obtain ⟨exy, axy, fxy⟩ := hxy
    obtain ⟨eyz, ayz, fyz⟩ := hyz
    subst exy eyz
    refine ⟨rfl, fun i => le_trans (axy i) ?_, fun i x => le_trans (fxy i x) ?_⟩
    · exact ayz i
    · exact fyz i x

public instance [PartialOrder ρ] : PartialOrder (Approx ρ) where
  le_antisymm := by
    intro x y hxy hyx
    cases x <;> cases y
    all_goals simp_all [LE.le]
    obtain ⟨exy, axy, fxy⟩ := hxy
    obtain ⟨eyx, ayx, fyx⟩ := hyx
    refine ⟨exy, ?_, ?_⟩
    all_goals cases exy; cases eyx; apply heq_of_eq; ext i
    · exact le_antisymm (axy i) (ayx i)
    · exact le_antisymm (fxy i _) (fyx i _)

noncomputable section

public theorem Approx.op_le_op [Preorder ρ] (ht : t₁ = t₂) {w₁ w₂}
    (hv : ∀ i, v₁.get i ≤ v₂.get (ht ▸ i)) (hw : ∀ j x, w₁.get j x ≤ w₂.get (ht ▸ j) x) :
    (.op t₁ v₁ w₁ : Approx ρ) ≤ .op t₂ v₂ w₂ := by
  cases ht
  exact ⟨rfl, hv, hw⟩

public theorem Approx.isLUB_op [CompletePartialOrder ρ]
    {V : α → _} {W : α → List.Vector (ρ →ₛ ρ) t.arity.2}
    {v} {w} (hne : s.Nonempty)
    (hv : ∀ i, IsLUB ((fun a => (V a).get i) '' s) (v.get i))
    (hw : ∀ j y, IsLUB ((fun a => (W a).get j y) '' s) (w.get j y)) :
    IsLUB ((fun a => Approx.op t (V a) (W a)) '' s) (Approx.op t v w) := by
  constructor
  · rintro _ ⟨a, ha, rfl⟩
    apply Approx.op_le_op rfl
    · intro i
      exact (hv i).1 ⟨a, ha, rfl⟩
    · intro j y
      exact (hw j y).1 ⟨a, ha, rfl⟩
  · obtain ⟨a₀, ha₀⟩ := hne
    intro u hu
    cases u with
    | bot => exact (hu ⟨a₀, ha₀, rfl⟩).elim
    | op t' v' w' =>
      obtain ⟨rfl, _, _⟩ := hu ⟨a₀, ha₀, rfl⟩
      apply Approx.op_le_op rfl
      · intro i
        apply (hv i).2
        rintro _ ⟨a, ha, rfl⟩
        obtain ⟨_, hva, _⟩ := hu ⟨a, ha, rfl⟩
        exact hva i
      · intro j y
        apply (hw j y).2
        rintro _ ⟨a, ha, rfl⟩
        obtain ⟨_, _, hwa⟩ := hu ⟨a, ha, rfl⟩
        exact hwa j y

theorem Approx.tag_eq_of_mem_directed [Preorder ρ] {s : Set (Approx ρ)}
    (hd : DirectedOn (· ≤ ·) s) {w₁ w₂}
    (h₁ : Approx.op t₁ v₁ w₁ ∈ s) (h₂ : Approx.op t₂ v₂ w₂ ∈ s) : t₁ = t₂ := by
  obtain ⟨z, _, le₁, le₂⟩ := hd _ h₁ _ h₂
  cases z with
  | bot => exact le₁.elim
  | op =>
    obtain ⟨e₁, -⟩ := le₁
    obtain ⟨e₂, -⟩ := le₂
    exact e₁.trans e₂.symm

public theorem Approx.directedOn_proj_v [Preorder ρ] {s : Set (Approx ρ)}
    (hd : DirectedOn (· ≤ ·) s) (t : Tag) (i : Fin t.arity.1) :
    DirectedOn (· ≤ ·) {x : ρ | ∃ v w, Approx.op t v w ∈ s ∧ x = v.get i} := by
  rintro _ ⟨v₁, w₁, hm₁, rfl⟩ _ ⟨v₂, w₂, hm₂, rfl⟩
  obtain ⟨z, hz, le₁, le₂⟩ := hd _ hm₁ _ hm₂
  cases z with
  | bot => exact le₁.elim
  | op t₃ v₃ w₃ =>
    obtain ⟨rfl, hv₁, -⟩ := le₁
    obtain ⟨_, hv₂, -⟩ := le₂
    exact ⟨v₃.get i, ⟨_, _, hz, rfl⟩, hv₁ i, hv₂ i⟩

public theorem Approx.directedOn_proj_w [Preorder ρ] {s : Set (Approx ρ)}
    (hd : DirectedOn (· ≤ ·) s) (t : Tag) (j : Fin t.arity.2) (x : ρ) :
    DirectedOn (· ≤ ·) {y : ρ | ∃ v w, Approx.op t v w ∈ s ∧ y = (w.get j) x} := by
  rintro _ ⟨v₁, w₁, hm₁, rfl⟩ _ ⟨v₂, w₂, hm₂, rfl⟩
  obtain ⟨z, hz, le₁, le₂⟩ := hd _ hm₁ _ hm₂
  cases z with
  | bot => exact le₁.elim
  | op t₃ v₃ w₃ =>
    obtain ⟨rfl, -, hw₁⟩ := le₁
    obtain ⟨_, -, hw₂⟩ := le₂
    exact ⟨(w₃.get j) x, ⟨_, _, hz, rfl⟩, hw₁ j x, hw₂ j x⟩

public theorem Approx.scottContinuous_sSup_w [CompletePartialOrder ρ] {s : Set (Approx ρ)}
    (hd : DirectedOn (· ≤ ·) s) (j : Fin t.arity.2) :
    ScottContinuous (fun x => sSup {y : ρ | ∃ v w, Approx.op t v w ∈ s ∧ y = w.get j x}) := by
  intro d hne hdir a ha
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    refine (directedOn_proj_w hd t j x).sSup_le ?_
    rintro _ ⟨v, w, hm, rfl⟩
    exact le_trans ((w.get j).monotone (ha.1 hx))
                   ((directedOn_proj_w hd t j a).le_sSup ⟨v, w, hm, rfl⟩)
  · intro u hu
    refine (directedOn_proj_w hd t j a).sSup_le ?_
    rintro _ ⟨v, w, hm, rfl⟩
    have hc := (w.get j).scottContinuous hne hdir ha
    refine hc.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact le_trans ((directedOn_proj_w hd t j x).le_sSup ⟨v, w, hm, rfl⟩)
                   (hu (Set.mem_image_of_mem _ hx))

open Classical in
public noncomputable instance [CompletePartialOrder ρ] : CompletePartialOrder (Approx ρ) where
  sSup s := if hs : DirectedOn (· ≤ ·) s ∧ ∃ t v w, Approx.op t v w ∈ s then by
    let t := hs.2.choose
    refine .op t
      (.ofFn fun i ↦ sSup {x | ∃ v w, .op t v w ∈ s ∧ x = v.get i})
      (.ofFn fun j ↦ ƛₛ[?_] x ↦ sSup {y | ∃ v w, .op t v w ∈ s ∧ y = w.get j x})
    exact Approx.scottContinuous_sSup_w hs.1 j
  else
    ⊥

  lubOfDirected s hs := by
    split_ifs with h
    case neg =>
      refine ⟨fun x hx => ?_, fun x _ => ?_⟩
      · cases x with
        | bot => simp [LE.le]
        | op t v w => exact absurd ⟨hs, t, v, w, hx⟩ h
      · cases x <;> simp [LE.le]
    case pos =>
      let    t            := h.2.choose
      obtain ⟨v, w, hmem⟩ := h.2.choose_spec
      constructor
      · intro e he
        cases e with
        | bot => simp
        | op t' v' w' =>
          obtain rfl := Approx.tag_eq_of_mem_directed hs he hmem
          apply Approx.op_le_op rfl
          all_goals simp [List.Vector.get_ofFn, -exists_and_right]
          · intro i
            apply (Approx.directedOn_proj_v h.1 t i).le_sSup ⟨v', w', he, rfl⟩
          · intro i x
            apply (Approx.directedOn_proj_w h.1 t i x).le_sSup ⟨v', w', he, rfl⟩
      · intro u hu
        cases u with
        | bot => exact (hu hmem).elim
        | op =>
          obtain ⟨rfl, -, -⟩ := hu hmem
          apply Approx.op_le_op
          all_goals simp [List.Vector.get_ofFn, -exists_and_right]
          · intro i
            refine (Approx.directedOn_proj_v hs t i).sSup_le ?_
            rintro _ ⟨v, w, hm, rfl⟩
            obtain ⟨_, hv, _⟩ := hu hm
            exact hv i
          · intro j x
            refine (Approx.directedOn_proj_w hs t j x).sSup_le ?_
            rintro _ ⟨v, w, hm, rfl⟩
            obtain ⟨_, _, hw⟩ := hu hm
            exact hw j x

public theorem Approx.exists_op_of_isLUB [Preorder ρ] {d} {w : List.Vector (ρ →ₛ ρ) _}
    (ha : IsLUB d (Approx.op t v w)) : ∃ v' w', Approx.op t v' w' ∈ d := by
  by_contra hno
  refine ha.2 (?_ : ⊥ ∈ upperBounds d)
  intro e he
  cases e with
  | bot => simp
  | op =>
    obtain ⟨rfl, _, _⟩ := ha.1 he
    exact absurd ⟨_, _, he⟩ hno

public theorem Approx.isLUB_proj_v [Preorder ρ] {d} {w}
    (ha : IsLUB d (Approx.op t v w)) (i : Fin t.arity.1) :
    IsLUB {x : ρ | ∃ v' w', Approx.op t v' w' ∈ d ∧ x = v'.get i} (v.get i) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨v', w', hm, rfl⟩
    obtain ⟨_, hv, _⟩ := ha.1 hm
    exact hv i
  · intro b hb
    have hub : Approx.op t (v.set i b) w ∈ upperBounds d := by
      intro e he
      cases e with
      | bot => simp
      | op =>
        obtain ⟨rfl, hv', hw'⟩ := ha.1 he
        apply Approx.op_le_op rfl ?_ hw'
        intro k
        rw [List.Vector.get_set_eq_if]
        split_ifs with hik
        · subst hik
          exact hb ⟨_, _, he, rfl⟩
        · exact hv' k
    obtain ⟨_, hv, _⟩ := ha.2 hub
    have hvi := hv i
    rwa [List.Vector.get_set_same] at hvi

public theorem Approx.isLUB_proj_w [CompletePartialOrder ρ] {d}
    (hd : DirectedOn (· ≤ ·) d) {v} {w}
    (ha : IsLUB d (Approx.op t v w)) (j : Fin t.arity.2) (y : ρ) :
    IsLUB {z : ρ | ∃ v' w', Approx.op t v' w' ∈ d ∧ z = w'.get j y} ((w.get j) y) := by
  constructor
  · rintro _ ⟨v', w', hm, rfl⟩
    obtain ⟨_, _, hw⟩ := ha.1 hm
    exact hw j y
  · intro b hb
    set s : ρ →ₛ ρ := ƛₛ[ Approx.scottContinuous_sSup_w hd j ] x ↦
      sSup {z | ∃ v' w', Approx.op t v' w' ∈ d ∧ z = (w'.get j) x} with hs
    have hub : Approx.op t v (w.set j s) ∈ upperBounds d := by
      intro e he
      cases e with
      | bot => simp
      | op t' v' w' =>
        obtain ⟨e, hv', hw'⟩ := ha.1 he
        subst t'
        apply Approx.op_le_op rfl hv'
        intro k x
        rw [List.Vector.get_set_eq_if]
        split_ifs with hjk
        · subst hjk
          exact (Approx.directedOn_proj_w hd t j x).le_sSup ⟨_, _, he, rfl⟩
        · exact hw' k x
    refine le_trans ?_ ((Approx.directedOn_proj_w hd t j y).sSup_le hb)
    have q := (ha.2 hub).2.2 j y
    rwa [List.Vector.get_set_same] at q

@[reducible, expose]
public def ApproxChain : Nat → Σ ρ : Type 0, CompletePartialOrder ρ
| 0     => ⟨ApproxZero, inferInstance⟩
| n + 1 => ⟨
    Approx (ApproxChain n).fst (ρo := (ApproxChain n).snd.toPreorder),
    inferInstance
  ⟩
public instance : CompletePartialOrder (ApproxChain n).fst := (ApproxChain n).snd
@[reducible, expose]
public def D (n : Nat) := (ApproxChain n).fst
public instance : CompletePartialOrder (D n) := (ApproxChain n).snd
