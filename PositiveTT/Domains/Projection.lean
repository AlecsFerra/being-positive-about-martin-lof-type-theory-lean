module

public import PositiveTT.Domains.Approximation
import Mathlib.Data.Vector.Basic

@[expose]
public def Approx.imap [CompletePartialOrder ρ] [CompletePartialOrder σ]
    (fwd : ρ →ₛ σ) (bwd : σ →ₛ ρ) : Approx ρ →ₛ Approx σ where
  to_fun
  | .bot      => .bot
  | .op t v w => .op t (v.map fwd) (w.map fun b => ƛₛ x ↦ fwd $ b $ bwd x)
  scott_continuous := by
    intro d hne hdir a ha
    cases a with
    | bot =>
      refine ⟨?_, fun u _ => Approx.bot_le u⟩
      rintro _ ⟨y, hy, rfl⟩
      cases y with
      | bot => exact le_rfl
      | op => exact (ha.1 hy).elim
    | op t v w =>
      refine ⟨?_, fun u hu => ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        cases y with
        | bot => exact Approx.bot_le _
        | op t' v' w' =>
          obtain ⟨rfl, hv, hw⟩ := ha.1 hy
          refine Approx.op_le_op rfl (fun i => ?_) (fun j x => ?_)
          · simpa using fwd.monotone (hv i)
          · simpa using fwd.monotone (hw j (bwd x))
      obtain ⟨v₀, w₀, hmem₀⟩ := Approx.exists_op_of_isLUB ha
      cases u with
      | bot => exact (hu ⟨_, hmem₀, rfl⟩).elim
      | op t' v' w' =>
        obtain ⟨rfl, -, -⟩ := hu ⟨_, hmem₀, rfl⟩
        refine Approx.op_le_op rfl (fun i => ?_) (fun j x => ?_)
        · have hlub := fwd.scottContinuous (by exact ⟨_, v₀, w₀, hmem₀, rfl⟩)
            (Approx.directedOn_proj_v hdir t i) (Approx.isLUB_proj_v ha i)
          rw [List.Vector.get_map]
          refine hlub.2 ?_
          rintro _ ⟨_, ⟨v₁, w₁, hm₁, rfl⟩, rfl⟩
          simpa using (hu ⟨_, hm₁, rfl⟩).2.1 i
        · have hlub := fwd.scottContinuous (by exact ⟨_, v₀, w₀, hmem₀, rfl⟩)
            (Approx.directedOn_proj_w hdir t j (bwd x)) (Approx.isLUB_proj_w hdir ha j (bwd x))
          rw [List.Vector.get_map]
          refine hlub.2 ?_
          rintro _ ⟨_, ⟨v₁, w₁, hm₁, rfl⟩, rfl⟩
          simpa using (hu ⟨_, hm₁, rfl⟩).2.2 j x

@[simp]
public theorem Approx.imap_bot [CompletePartialOrder ρ] [CompletePartialOrder σ] (fwd : ρ →ₛ σ)
    (bwd : σ →ₛ ρ) : Approx.imap fwd bwd .bot = .bot :=
  rfl

@[simp]
public theorem Approx.imap_op [CompletePartialOrder ρ] [CompletePartialOrder σ] (fwd : ρ →ₛ σ)
    (bwd : σ →ₛ ρ) (t : Tag) (v : List.Vector ρ t.arity.1) (w : List.Vector (ρ →ₛ ρ) t.arity.2) :
    Approx.imap fwd bwd (.op t v w) = .op t (v.map fwd) (w.map fun b => ƛₛ x ↦ fwd (b (bwd x))) :=
  rfl

noncomputable section

@[expose]
public def D.shift : (n m : Nat) → (D n →ₛ D m)
  | _,     0     => ƛₛ _ ↦ ⊥
  | 0,     _ + 1 => ƛₛ _ ↦ ⊥
  | n + 1, m + 1 => Approx.imap (D.shift n m) (D.shift m n)
termination_by n m => min n m

public abbrev D.up : D n →ₛ D (n + 1) := D.shift n (n + 1)

public abbrev D.down : D (n + 1) →ₛ D n := D.shift (n + 1) n

@[simp]
public theorem D.shift_zero : D.shift n n = ƛₛ x ↦ x := match n with
  | 0     => by simp [D.shift]
  | n + 1 => by
    ext x
    rw [D.shift]
    cases x with
    | bot => rfl
    | op t v w =>
      show Approx.op t (v.map (D.shift n n))
        (w.map fun b => ƛₛ x ↦ D.shift n n (b (D.shift n n x))) = Approx.op t v w
      refine congrArg₂ (Approx.op t) ?_ ?_ <;> ext <;> simp [D.shift_zero]

@[simp]
public theorem D.shift_bot : D.shift n m ⊥ = ⊥ := match n, m with
  | _,     0     => by rw [D.shift]
  | 0,     _ + 1 => by rw [D.shift]; rfl
  | _ + 1, _ + 1 => by rw [D.shift]; rfl

public theorem D.shift_comp (h : min n k ≤ m)
  : D.shift m k (D.shift n m x) = D.shift n k x := match n, m, k, h, x with
  | _,     _,     0,     _, _ => by simp [D.shift]
  | _ + 1, 0,     _ + 1, h, _ => by omega
  | 0,     m,     _ + 1, _, x => by cases x; grind [D.shift_bot]
  | n + 1, m + 1, k + 1, h, x => by
    have hnk : min n k ≤ m := by omega
    have hkn : min k n ≤ m := by omega
    cases x
    case bot =>
      show D.shift _ _ (D.shift _ _ ⊥) = D.shift _ _ ⊥
      grind [D.shift_bot]
    case op t v w =>
      rw [D.shift, D.shift, D.shift]
      show Approx.op t ((v.map (D.shift n m)).map (D.shift m k))
          ((w.map fun b => ƛₛ x ↦ D.shift n m (b (D.shift m n x))).map
            fun b => ƛₛ x ↦ D.shift m k (b (D.shift k m x)))
        = Approx.op t (v.map (D.shift n k)) (w.map fun b => ƛₛ x ↦ D.shift n k (b (D.shift k n x)))
      refine congrArg₂ (Approx.op t) ?_ ?_
      · ext; simp [List.Vector.get_map, D.shift_comp hnk]
      · ext; simp [List.Vector.get_map, D.shift_comp hnk, D.shift_comp hkn]
termination_by n + m + k

@[expose]
public def D.embedding : Embedding (D n) (D (n + 1)) where
  inj := D.up
  ret := D.down
  ret_inj x := by
    show D.shift (n + 1) n (D.shift n (n + 1) x) = x
    rw [D.shift_comp (by omega)]; simp
  inj_ret := by
    induction n with
    | zero => intro x; show D.shift 0 1 _ ≤ x; rw [D.shift]; exact bot_le
    | succ n ih =>
      intro x; cases x
      case bot => show D.shift _ _ (D.shift _ _ ⊥) ≤ ⊥; rw [D.shift_bot, D.shift_bot]
      case op t v w =>
        show D.shift (n + 1) (n + 2) (D.shift (n + 2) (n + 1) (Approx.op t v w)) ≤ _
        rw [D.shift, D.shift]
        refine Approx.op_le_op rfl (fun i => ?_) (fun j x => ?_)
        · simpa using ih (v.get i)
        · simp [List.Vector.get_map]
          exact le_trans (ih _) ((w.get j).monotone (ih x))

public theorem D.shift_up_down_le (h : n ≤ m) (y : D m) :
    D.shift n m (D.shift m n y) ≤ y := by
  induction m with
  | zero => obtain rfl : n = 0 := Nat.le_zero.mp h; simp
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with hn | hn
    · have hnm : n ≤ m := Nat.lt_succ_iff.mp hn
      have e₁ : D.shift (m+1) n y = D.shift m n (D.down y) :=
        (D.shift_comp (by omega)).symm
      have e₂ : D.up (D.shift n m (D.shift m n (D.down y)))
              = D.shift n (m+1) (D.shift m n (D.down y)) :=
        D.shift_comp (by omega)
      rw [e₁, ← e₂]
      exact le_trans ((D.shift m (m+1)).monotone (ih hnm _))
                     (D.embedding.inj_ret y)
    · obtain rfl : n = m + 1 := Nat.le_antisymm h hn
      simp

public theorem D.shift_shift_le (hpq : p ≤ q) (k : Nat) (y : D q) :
    D.shift p k (D.shift q p y) ≤ D.shift q k y := by
  rcases Nat.le_total k p with hk | hk
  · rw [D.shift_comp (by omega)]
  · rcases Nat.le_total k q with hkq | hkq
    · rw [← D.shift_comp (n := q) (m := k) (by omega)]
      exact D.shift_up_down_le hk _
    · rw [← D.shift_comp (m := q) (by omega)]
      exact (D.shift q k).monotone (D.shift_up_down_le hpq _)
