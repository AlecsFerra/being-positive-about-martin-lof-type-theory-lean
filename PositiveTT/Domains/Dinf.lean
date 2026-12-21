module

public import PositiveTT.Domains.Projection
public import Mathlib.Data.Vector.Basic

public structure Dinf where
  approx : ∀ n, D n
  coh : ∀ n, (approx (n + 1)).down = approx n
notation "D∞" => Dinf

@[simp]
public theorem D.down_bot : (D.down (⊥ : D (n + 1)) : D n) = ⊥ :=
  D.shift_bot

@[ext]
public theorem Dinf.ext {x y : D∞} (h : ∀ n, x.approx n = y.approx n) : x = y := by
  cases x; cases y; simpa using funext h

noncomputable section

public instance : PartialOrder D∞ where
  le x y      := ∀ n, x.approx n ≤ y.approx n
  le_refl     := fun _ _ => le_refl _
  le_trans    := fun x y z hxy hyz n => le_trans (hxy n) (hyz n)
  le_antisymm := by intro x y hxy hyx; ext n; exact le_antisymm (hxy n) (hyx n)

public instance : OrderBot D∞ where
  bot    := ⟨fun _ => ⊥, fun _ => D.down_bot⟩
  bot_le := fun _ _ => bot_le

public theorem Dinf.directedOn_approx {s : Set D∞} (hs : DirectedOn (· ≤ ·) s) (n : Nat) :
    DirectedOn (· ≤ ·) ((·.approx n) '' s) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  obtain ⟨c, hc, hac, hbc⟩ := hs a ha b hb
  exact ⟨c.approx n, ⟨c, hc, rfl⟩, hac n, hbc n⟩

public theorem Dinf.pointwiseSup_coh {s : Set D∞} (hs : DirectedOn (· ≤ ·) s) (hne : s.Nonempty) :
  D.down (sSup ((·.approx (n + 1)) '' s)) = sSup ((·.approx n) '' s) := by
  let dapp := Dinf.directedOn_approx hs (n + 1)
  apply ((D.down.scottContinuous) (hne.image _) dapp dapp.isLUB_sSup).unique
  have himg : (·.down) '' (·.approx (n + 1)) '' s = (·.approx n) '' s := by
    simp [Set.image_image]
    apply Set.image_congr
    intro x hx; exact x.coh _
  simpa [himg] using (Dinf.directedOn_approx hs n).isLUB_sSup

open Classical in
@[expose]
public def Dinf.pointwiseSup (s : Set D∞) : D∞ :=
  if hs : DirectedOn (· ≤ ·) s ∧ s.Nonempty then
    ⟨fun n => sSup ((·.approx n) '' s), fun _ => Dinf.pointwiseSup_coh hs.1 hs.2⟩
  else ⊥

public instance : SupSet D∞ where
  sSup := Dinf.pointwiseSup

theorem sSup_approx {s : Set D∞} (hs : DirectedOn (· ≤ ·) s) (hne : s.Nonempty) :
    (sSup s).approx n = sSup ((·.approx n) '' s) := by
  have hc : DirectedOn (· ≤ ·) s ∧ s.Nonempty := ⟨hs, hne⟩
  show (Dinf.pointwiseSup s).approx n = _
  simp [Dinf.pointwiseSup, dite_eq_left hc]

public instance : CompletePartialOrder D∞ where
  lubOfDirected s hs := by
    rcases s.eq_empty_or_nonempty with rfl | hne
    · refine ⟨fun a ha => ha.elim, ?_⟩
      intro u _
      have hbot : (sSup (∅ : Set D∞)) = ⊥ := dite_eq_right (by simp)
      simp [hbot]
    · constructor
      · intro x hx n
        simpa [sSup_approx hs hne]
        using (Dinf.directedOn_approx hs n).le_sSup ⟨x, hx, rfl⟩
      · intro u hu n
        simp [sSup_approx hs hne]
        refine (Dinf.directedOn_approx hs n).sSup_le ?_
        rintro _ ⟨x, hx, rfl⟩
        exact hu hx n

@[fun_prop]
public theorem Dinf.scottContinuous_approx (n : Nat) :
    ScottContinuous (Dinf.approx · n) := by
  apply CompletePartialOrder.scottContinuous.mpr
  intro d hne hdir
  simpa [sSup_approx hdir hne] using (Dinf.directedOn_approx hdir n).isLUB_sSup

@[expose]
public def Dinf.emb : D n →ₛ D∞ := by
  refine ƛₛ[?_] x ↦ ⟨fun m => D.shift n m x, ?_⟩
  · intro n; exact D.shift_comp (by grind)
  · intro d hne hdir a ha
    constructor
    · rintro _ ⟨x, hx, rfl⟩ m
      exact (D.shift n m).monotone (ha.1 hx)
    · intro u hu m
      refine ((D.shift n m).scottContinuous hne hdir ha).2 ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hu (Set.mem_image_of_mem _ hx) m

@[simp]
theorem Dinf.emb_bot : Dinf.emb (⊥ : D n) = ⊥ := Dinf.ext fun _ => D.shift_bot

@[simp]
theorem Dinf.emb_up (x : D m) : Dinf.emb (D.up x) = Dinf.emb x := by
  apply Dinf.ext; intro k
  show D.shift (m + 1) k (D.up x) = D.shift m k x
  exact D.shift_comp (by omega)

@[expose]
public def Dinf.op (t : Tag) (v : List.Vector D∞ t.arity.1)
    (w : List.Vector (D∞ →ₛ D∞) t.arity.2) : D∞ where
  approx n := match n with
    | 0 => ⊥
    | n + 1 => .op t (v.map (·.approx n)) (w.map fun b => ƛₛ a ↦ (b (.emb a)).approx n)
  coh := by
    intro n
    cases n with
    | zero => show D.shift 1 0 _ = _; rw [D.shift]
    | succ n =>
      show D.shift (n + 2) (n + 1) (Approx.op t _ _) = Approx.op t _ _
      rw [D.shift, Approx.imap_op]
      refine congrArg₂ (Approx.op t) ?_ ?_ <;> ext <;> simp [List.Vector.get_map]
      · exact (v.get _).coh _
      · rw [Dinf.emb_up]
        exact ((w.get _) (Dinf.emb _)).coh _

public theorem Dinf.isLUB_of_approx {d : Set D∞} {a : D∞}
    (h : ∀ m, IsLUB ((·.approx m) '' d) (a.approx m)) : IsLUB d a := by
  constructor
  · intro z hz m
    exact (h m).1 ⟨z, hz, rfl⟩
  · intro u hu m
    apply (h m).2
    rintro _ ⟨z, hz, rfl⟩
    exact hu hz m

@[fun_prop]
public theorem Dinf.op_scottContinuous [Preorder E]
    {v : E → List.Vector D∞ t.arity.1}
    {w : E → List.Vector (D∞ →ₛ D∞) t.arity.2}
    (hv : ∀ i, ScottContinuous fun a => (v a).get i)
    (hw : ∀ j x, ScottContinuous fun a => (w a).get j x) :
    ScottContinuous fun a => Dinf.op t (v a) (w a) := by
  intro d hne hd c hc
  apply Dinf.isLUB_of_approx
  intro m; cases m
  · exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  · simp [Set.image_image]
    apply Approx.isLUB_op hne
    · intro i
      simpa [Function.comp, List.Vector.get_map]
        using ((hv i).comp (Dinf.scottContinuous_approx _)) hne hd hc
    · intro j y
      simpa [Function.comp, List.Vector.get_map]
        using ((hw j (Dinf.emb y)).comp (Dinf.scottContinuous_approx _)) hne hd hc

macro "op_cont" : tactic => `(tactic| (
  repeat (apply ScottContinuousF.of_apply₂; intro _; simp)
  apply Dinf.op_scottContinuous <;>
    simp [Tag.arity, Fin.forall_fin_succ, List.Vector.get] <;> (try and_intros) <;> fun_prop))

@[expose]
public def Dinf.univ (ℓ : Nat) : D∞ :=
  Dinf.op (.univ ℓ) ⟨[], by rfl⟩ ⟨[], by rfl⟩

@[simp]
public theorem List.Vector.get_mk {l : List α} (h : l.length = n) (i : Fin n) :
    List.Vector.get (⟨l, h⟩ : List.Vector α n) i = l.get (i.cast h.symm) := rfl

@[expose]
public def Dinf.pi : D∞ →ₛ (D∞ →ₛ D∞) →ₛ D∞ :=
  ƛₛ[by op_cont] τ ↦ ƛₛ[by op_cont] υ ↦ Dinf.op .pi ⟨[τ], by rfl⟩ ⟨[υ], by rfl⟩

@[expose]
public def Dinf.sigma : D∞ →ₛ (D∞ →ₛ D∞) →ₛ D∞ :=
  ƛₛ[by op_cont] τ ↦ ƛₛ[by op_cont] υ ↦ Dinf.op .sigma ⟨[τ], by rfl⟩ ⟨[υ], by rfl⟩

@[expose]
public def Dinf.lam : (D∞ →ₛ D∞) →ₛ D∞ :=
  ƛₛ[by op_cont] b ↦ Dinf.op .lam ⟨[], by rfl⟩ ⟨[b], by rfl⟩

@[expose]
public def Dinf.pair : D∞ →ₛ D∞ →ₛ D∞ :=
  ƛₛ[by op_cont] a ↦ ƛₛ[by op_cont] b ↦ Dinf.op .pair ⟨[a, b], by rfl⟩ ⟨[], by rfl⟩

@[expose]
public def Dinf.id : D∞ →ₛ D∞ →ₛ D∞ →ₛ D∞ :=
  ƛₛ[by op_cont] τ ↦ ƛₛ[by op_cont] a ↦ ƛₛ[by op_cont] b ↦
    Dinf.op .id ⟨[τ, a, b], by rfl⟩ ⟨[], by rfl⟩

@[expose]
public def Dinf.refl : D∞ := Dinf.op .refl ⟨[], by rfl⟩ ⟨[], by rfl⟩

@[expose]
public def Dinf.inj (c k : Nat) : D∞ →ₛ D∞ :=
  ƛₛ[by op_cont] d ↦ Dinf.op (.inj c k) ⟨[d], by rfl⟩ ⟨[], by rfl⟩

@[expose]
public def Dinf.mu (c : Nat) : D∞ →ₛ D∞ :=
  ƛₛ[by op_cont] d ↦ Dinf.op (.mu c) ⟨[d], by rfl⟩ ⟨[], by rfl⟩

@[expose]
public def Dinf.top : D∞ := Dinf.op .top ⟨[], by rfl⟩ ⟨[], by rfl⟩

@[expose]
public def Dinf.star : D∞ := Dinf.op .star ⟨[], by rfl⟩ ⟨[], by rfl⟩

@[expose]
public def Dinf.ne : D∞ := Dinf.op .ne ⟨[], by rfl⟩ ⟨[], by rfl⟩

@[expose]
public def Dinf.tagOf (x : D∞) : Option Tag := Approx.tag (x.approx 1)

@[simp]
public theorem Dinf.tagOf_op {v : List.Vector D∞ t.arity.1} {w}
  : (Dinf.op t v w).tagOf = some t := rfl

@[simp]
public theorem Dinf.tagOf_bot : (⊥ : D∞).tagOf = none := rfl

meta partial def Dinf.fillHole (r : Lean.Syntax) : Lean.Syntax → Lean.Syntax
  | stx@(.ident _ _ v _) => if v == `x then r else stx
  | .node i k as => .node i k (as.map (Dinf.fillHole r))
  | stx => stx

syntax "ctor_lemmas " ident (ppSpace bracketedBinder)* " : " term " ↦ " term : command

macro_rules
  | `(ctor_lemmas $n:ident $bs:bracketedBinder* : $e ↦ $t) => do
    let tag := Lean.mkIdent (`Dinf ++ Lean.Name.mkSimple ("tagOf_" ++ n.getId.toString))
    let nb := Lean.mkIdent (`Dinf ++ Lean.Name.mkSimple (n.getId.toString ++ "_ne_bot"))
    `(@[simp] public theorem $tag:ident $bs:bracketedBinder* : Dinf.tagOf $e = some $t := rfl
      @[simp] public theorem $nb:ident $bs:bracketedBinder* : $e ≠ ⊥ := fun h => by simpa using congrArg Dinf.tagOf h)

syntax "strict_lemmas " ident (ppSpace bracketedBinder)* " : " term : command

macro_rules
  | `(strict_lemmas $n:ident $bs:bracketedBinder* : $t) => do
    let place (r : Lean.Syntax) : Lean.Term := ⟨Dinf.fillHole r t.raw⟩
    let bot ← `((⊥ : D∞))
    let ne ← `(Dinf.ne)
    let nb := Lean.mkIdent (`Dinf ++ Lean.Name.mkSimple (n.getId.toString ++ "_bot"))
    let nn := Lean.mkIdent (`Dinf ++ Lean.Name.mkSimple (n.getId.toString ++ "_ne"))
    let d := Lean.mkIdent (`Dinf ++ n.getId)
    `(@[simp] public theorem $nb:ident $bs:bracketedBinder* : $(place bot) = ⊥ := by simp [$d:ident]
      @[simp] public theorem $nn:ident $bs:bracketedBinder* : $(place ne) = Dinf.ne := by simp [$d:ident])

ctor_lemmas univ (ℓ : Nat) : Dinf.univ ℓ ↦ .univ ℓ
ctor_lemmas pi (A : D∞) (B : D∞ →ₛ D∞) : Dinf.pi A B ↦ .pi
ctor_lemmas sigma (A : D∞) (B : D∞ →ₛ D∞) : Dinf.sigma A B ↦ .sigma
ctor_lemmas lam (b : D∞ →ₛ D∞) : Dinf.lam b ↦ .lam
ctor_lemmas pair (a b : D∞) : Dinf.pair a b ↦ .pair
ctor_lemmas id (A a b : D∞) : Dinf.id A a b ↦ .id
ctor_lemmas mu (c : Nat) (d : D∞) : Dinf.mu c d ↦ (.mu c)
ctor_lemmas refl : Dinf.refl ↦ .refl
ctor_lemmas top : Dinf.top ↦ .top
ctor_lemmas star : Dinf.star ↦ .star
ctor_lemmas ne : Dinf.ne ↦ .ne
ctor_lemmas inj (c k : Nat) (v : D∞) : Dinf.inj c k v ↦ (.inj c k)

public theorem Dinf.tagOf_of_approx {x : D∞} (h : x.approx (n + 1) = .op t v w) : x.tagOf = some t := by
  induction n with
  | zero => simp [Dinf.tagOf, h]
  | succ n ih =>
    have hc := x.coh (n + 1)
    rw [h] at hc
    simp [D.down, D.shift, Approx.imap] at hc
    exact ih hc.symm

public theorem Dinf.eq_bot_iff_tagOf {x : D∞} : x = ⊥ ↔ x.tagOf = none := by
  refine ⟨fun h => h ▸ rfl, fun h => Dinf.ext fun n => ?_⟩
  cases n with
  | zero => cases x.approx 0; rfl
  | succ n =>
    rcases e : x.approx (n + 1) with _ | ⟨t, v, w⟩
    · rfl
    · simp [Dinf.tagOf_of_approx e] at h

public theorem Dinf.tagOf_mono {x y : D∞} (hxy : x ≤ y) (hx : x.tagOf = some t) :
    y.tagOf = some t := by
  have h := hxy 1
  rcases ex : x.approx 1 with _ | ⟨t', v, w⟩
  · simp [Dinf.tagOf, ex] at hx
  · rcases ey : y.approx 1 with _ | ⟨t'', v', w'⟩
    · rw [ex, ey] at h
      exact h.elim
    · rw [ex, ey] at h
      obtain ⟨rfl, -, -⟩ := h
      simpa [Dinf.tagOf, ex, ey] using hx

public theorem Dinf.tagOf_of_isLUB {d : Set D∞} (hne : d.Nonempty) (hd : DirectedOn (· ≤ ·) d)
    (ha : IsLUB d a) (h : a.tagOf = some t) : ∃ x ∈ d, x.tagOf = some t := by
  have hl : IsLUB _ (a.approx 1) := Dinf.scottContinuous_approx 1 hne hd ha
  rw [Dinf.tagOf] at h
  cases e : a.approx 1 with
  | bot => simp [e] at h
  | op t' v w =>
    simp [e] at h
    subst h
    rw [e] at hl
    obtain ⟨_, _, x, hx, ex⟩ := Approx.exists_op_of_isLUB hl
    exact ⟨x, hx, by simp [Dinf.tagOf, ex]⟩

@[expose]
public def Dinf.case : (Tag → D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞ := by
  refine ƛₛ[?_] G ↦ ƛₛ[?_] x ↦ x.tagOf.elim ⊥ fun t => G t x
  · intro d hne hd a ha
    refine ⟨?_, fun u hu => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      cases ht : x.tagOf with
      | none => simp [ht]
      | some t => simpa [ht, Dinf.tagOf_mono (ha.1 hx) ht] using (G t).monotone (ha.1 hx)
    · cases ht : a.tagOf with
      | none => simp [ht]
      | some t =>
        obtain ⟨x₀, hx₀, h₀⟩ := Dinf.tagOf_of_isLUB hne hd ha ht
        simp [ht]
        refine ((G t).scottContinuous hne hd ha).2 ?_
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨z, hz, hyz, hx₀z⟩ := hd y hy x₀ hx₀
        exact ((G t).monotone hyz).trans
          (by simpa [Dinf.tagOf_mono hx₀z h₀] using hu ⟨z, hz, rfl⟩)
  · apply ScottContinuousF.of_apply₂
    intro x
    show ScottContinuous fun G : Tag → D∞ →ₛ D∞ => x.tagOf.elim ⊥ fun t => G t x
    cases x.tagOf with
    | none => exact ScottContinuous.const_fun ⊥
    | some t => simp; fun_prop

@[simp]
public theorem Dinf.case_apply (G : Tag → D∞ →ₛ D∞) (x : D∞) :
    Dinf.case G x = x.tagOf.elim ⊥ fun t => G t x := rfl

public theorem Dinf.refl_ne_ne : Dinf.refl ≠ Dinf.ne :=
  fun h => Tag.noConfusion (Option.some.inj (congrArg Dinf.tagOf h))

public theorem Dinf.star_ne_ne : Dinf.star ≠ Dinf.ne :=
  fun h => Tag.noConfusion (Option.some.inj (congrArg Dinf.tagOf h))

@[expose]
public def Dinf.seq : D∞ →ₛ D∞ →ₛ D∞ := ƛₛ x y ↦ Dinf.case (fun _ => ƛₛ _ ↦ y) x

infixr:65 " ⨾ " => Dinf.seq

@[simp] public theorem Dinf.seq_bot (y : D∞) : ⊥ ⨾ y = ⊥ := rfl

@[simp]
public theorem Dinf.seq_of_ne_bot (h : x ≠ ⊥) (y : D∞) : x ⨾ y = y := by
  cases ht : x.tagOf <;> simp_all [Dinf.seq, Dinf.eq_bot_iff_tagOf]

@[simp]
public theorem Dinf.seq_bot_right (x : D∞) : x ⨾ ⊥ = ⊥ := by
  by_cases h : x = ⊥ <;> simp [h]

public theorem Dinf.seq_ne_bot (h : x ⨾ y ≠ ⊥) : x ≠ ⊥ ∧ y ≠ ⊥ := by
  by_cases hx : x = ⊥
  · simp [hx] at h
  · simp_all

public theorem Dinf.seq_le (x y : D∞) : x ⨾ y ≤ y := by
  by_cases hx : x = ⊥
  · simp [hx]
  · rw [Dinf.seq_of_ne_bot hx]

public theorem Dinf.tagOf_seq (x y : D∞) :
    (x ⨾ y).tagOf = if x.tagOf = none then none else y.tagOf := by
  by_cases hx : x = ⊥
  · simp [hx]
  · rw [Dinf.seq_of_ne_bot hx]
    simp_all [Dinf.eq_bot_iff_tagOf]

open Classical in
public theorem Dinf.seq_eq_ite (x y : D∞) : x ⨾ y = if x = ⊥ then ⊥ else y := by
  split_ifs with h <;> simp [h]

public theorem Dinf.seq_strict {f : D∞ → D∞} (hf : f ⊥ = ⊥) (a z : D∞) : f (a ⨾ z) = a ⨾ f z := by
  by_cases h : a = ⊥ <;> simp [h, hf]

@[expose]
public def Dinf.seqFin : (n : Nat) → (Fin n → D∞) →ₛ D∞ →ₛ D∞
  | 0 => ƛₛ _ y ↦ y
  | n + 1 => ƛₛ f y ↦ f 0 ⨾ Dinf.seqFin n (fun i => f i.succ) y

@[simp]
public theorem Dinf.seqFin_zero (f : Fin 0 → D∞) (y : D∞) : Dinf.seqFin 0 f y = y := rfl

public theorem Dinf.seqFin_of_ne_bot {f : Fin n → D∞} (h : ∀ i, f i ≠ ⊥) (y : D∞) :
    Dinf.seqFin n f y = y := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Dinf.seqFin, h 0, ih fun i => h i.succ]

public theorem Dinf.seqFin_ne_bot {f : Fin n → D∞} (h : Dinf.seqFin n f y ≠ ⊥) :
    (∀ i, f i ≠ ⊥) ∧ y ≠ ⊥ := by
  induction n with
  | zero => exact ⟨fun i => i.elim0, h⟩
  | succ n ih =>
    obtain ⟨h₀, hs⟩ := Dinf.seq_ne_bot h
    obtain ⟨hf, hy⟩ := ih hs
    exact ⟨fun i => Fin.cases h₀ hf i, hy⟩

open Classical in
@[expose]
public def Dinf.guard : D∞ →ₛ D∞ →ₛ D∞ :=
  ƛₛ x y ↦ Dinf.case (fun t => ƛₛ _ ↦ if t = .ne then Dinf.ne else y) x

strict_lemmas guard (y : D∞) : Dinf.guard x y

public theorem Dinf.guard_of_tagOf (h : x.tagOf = some t) (ht : t ≠ .ne) (y : D∞) :
    Dinf.guard x y = y := by
  simp [Dinf.guard, h, ht]

@[expose]
public def Dinf.whenRefl : D∞ →ₛ D∞ →ₛ D∞ :=
  ƛₛ x y ↦ Dinf.case (fun t => ƛₛ _ ↦ if t = .refl then y else if t = .ne then Dinf.ne else ⊥) x

strict_lemmas whenRefl (y : D∞) : Dinf.whenRefl x y

@[simp]
public theorem Dinf.whenRefl_refl (y : D∞) : Dinf.whenRefl Dinf.refl y = y := by
  simp [Dinf.whenRefl]

@[expose]
public def Dinf.whenStar : D∞ →ₛ D∞ →ₛ D∞ :=
  ƛₛ x y ↦ Dinf.case (fun t => ƛₛ _ ↦ if t = .star ∨ t = .ne then y else ⊥) x

@[simp]
public theorem Dinf.whenStar_bot (y : D∞) : Dinf.whenStar ⊥ y = ⊥ := by
  simp [Dinf.whenStar]

@[simp]
public theorem Dinf.whenStar_star (y : D∞) : Dinf.whenStar Dinf.star y = y := by
  simp [Dinf.whenStar]

@[simp]
public theorem Dinf.whenStar_ne (y : D∞) : Dinf.whenStar Dinf.ne y = y := by
  simp [Dinf.whenStar]

public theorem Dinf.whenStar_ne_bot (h : Dinf.whenStar x y ≠ ⊥) :
    x ≠ ⊥ ∧ Dinf.whenStar x y = y := by
  cases ht : x.tagOf with
  | none => simp [Dinf.whenStar, ht] at h
  | some t =>
    refine ⟨fun e => by simp [e] at ht, ?_⟩
    by_cases hs : t = .star ∨ t = .ne
    · simp [Dinf.whenStar, ht, hs]
    · simp [Dinf.whenStar, ht, hs] at h

@[expose]
public def Approx.get' [CompletePartialOrder ρ] (t : Tag)
    (sel : List.Vector ρ t.arity.1 → List.Vector (ρ →ₛ ρ) t.arity.2 → ρ) : Approx ρ → ρ
  | .bot => ⊥
  | .op t' v w => if h : t' = t then sel (h ▸ v) (h ▸ w) else ⊥

@[simp]
theorem Approx.get'_bot [CompletePartialOrder ρ] {sel} :
    (Approx.bot : Approx ρ).get' t sel = ⊥ := rfl

@[simp]
public theorem Approx.get'_op [CompletePartialOrder ρ] {sel} {v : List.Vector ρ t.arity.1} {w} :
    (Approx.op t v w).get' t sel = sel v w := by simp [Approx.get']

public theorem Approx.get'_op_of_ne [CompletePartialOrder ρ] {sel} (h : t' ≠ t)
    {v : List.Vector ρ t'.arity.1} {w} : (Approx.op t' v w).get' t sel = ⊥ := by
  simp [Approx.get', h]

theorem Approx.get'_mono [CompletePartialOrder ρ] {sel} {x y : Approx ρ}
    (hsel : ∀ {v₁ w₁ v₂ w₂}, (∀ i, List.Vector.get v₁ i ≤ List.Vector.get v₂ i) →
      (∀ j a, (List.Vector.get w₁ j) a ≤ (List.Vector.get w₂ j) a) → sel v₁ w₁ ≤ sel v₂ w₂)
    (h : x ≤ y) : x.get' t sel ≤ y.get' t sel := by
  cases x with
  | bot => simp
  | op t' v w =>
    cases y with
    | bot => exact h.elim
    | op _ v' w' =>
      obtain ⟨rfl, hv, hw⟩ := h
      by_cases ht : t' = t
      · subst ht
        simpa using hsel hv hw
      · simp [Approx.get'_op_of_ne ht]

theorem Approx.get'_scottContinuous [CompletePartialOrder ρ] {sel}
    (hsel : ∀ {v₁ w₁ v₂ w₂}, (∀ i, List.Vector.get v₁ i ≤ List.Vector.get v₂ i) →
      (∀ j a, (List.Vector.get w₁ j) a ≤ (List.Vector.get w₂ j) a) → sel v₁ w₁ ≤ sel v₂ w₂)
    (hlub : ∀ {d : Set (Approx ρ)} {v w}, DirectedOn (· ≤ ·) d → IsLUB d (.op t v w) →
      ∀ u, (∀ v' w', Approx.op t v' w' ∈ d → sel v' w' ≤ u) → sel v w ≤ u) :
    ScottContinuous (Approx.get' t sel) := by
  intro d hne hd a ha
  refine ⟨fun _ ⟨x, hx, e⟩ => e ▸ Approx.get'_mono hsel (ha.1 hx), fun u hu => ?_⟩
  cases a with
  | bot => simp
  | op t' v w =>
    by_cases ht : t' = t
    · subst ht
      simpa using hlub hd ha u fun v' w' hm => by simpa using hu ⟨_, hm, rfl⟩
    · simp [Approx.get'_op_of_ne ht]

public abbrev Approx.getV [CompletePartialOrder ρ] (t : Tag) (i : Fin t.arity.1)
    (x : Approx ρ) : ρ :=
  x.get' t fun v _ => v.get i

public abbrev Approx.getW [CompletePartialOrder ρ] (t : Tag) (j : Fin t.arity.2)
    (x : Approx ρ) (a : ρ) : ρ :=
  x.get' t fun _ w => (w.get j) a

theorem Approx.getW_mono [CompletePartialOrder ρ] {x y : Approx ρ} (h : x ≤ y) (a : ρ) :
    x.getW t j a ≤ y.getW t j a :=
  Approx.get'_mono (fun _ hw => hw _ _) h

theorem Approx.getW_scottContinuous_arg [CompletePartialOrder ρ] (x : Approx ρ) :
    ScottContinuous (fun a : ρ => x.getW t j a) := by
  cases x with
  | bot => simp [Approx.getW]
  | op t' v w =>
    by_cases ht : t' = t
    · subst ht
      simpa [Approx.getW] using (w.get j).scottContinuous
    · simp [Approx.getW, Approx.get'_op_of_ne ht]

theorem Approx.getW_mono_arg [CompletePartialOrder ρ] (x : Approx ρ) {a b : ρ} (h : a ≤ b) :
    x.getW t j a ≤ x.getW t j b :=
  (Approx.getW_scottContinuous_arg x).monotone h

theorem Approx.get'_imap [CompletePartialOrder ρ] [CompletePartialOrder σ]
    (fwd : ρ →ₛ σ) (bwd : σ →ₛ ρ) (hb : fwd ⊥ = ⊥) {sel sel'}
    (hsel : ∀ v w, sel' (v.map fwd) (w.map fun b => ƛₛ x ↦ fwd (b (bwd x))) = fwd (sel v w))
    (x : Approx ρ) : (Approx.imap fwd bwd x).get' t sel' = fwd (x.get' t sel) := by
  cases x with
  | bot => simpa using hb.symm
  | op t' v w =>
    by_cases h : t' = t
    · subst h
      simp [Approx.imap_op, hsel]
    · simp [Approx.imap_op, Approx.get'_op_of_ne h, hb]

public theorem Approx.getV_imap [CompletePartialOrder ρ] [CompletePartialOrder σ]
    (fwd : ρ →ₛ σ) (bwd : σ →ₛ ρ) (hb : fwd ⊥ = ⊥) (x : Approx ρ) :
    (Approx.imap fwd bwd x).getV t i = fwd (x.getV t i) :=
  Approx.get'_imap fwd bwd hb (fun _ _ => by simp [List.Vector.get_map]) x

theorem Approx.getW_imap [CompletePartialOrder ρ] [CompletePartialOrder σ]
    (fwd : ρ →ₛ σ) (bwd : σ →ₛ ρ) (hb : fwd ⊥ = ⊥) (x : Approx ρ) (a : σ) :
    (Approx.imap fwd bwd x).getW t j a = fwd (x.getW t j (bwd a)) :=
  Approx.get'_imap fwd bwd hb (fun _ _ => by simp [List.Vector.get_map]) x

public theorem Approx.getV_scottContinuous [CompletePartialOrder ρ] :
    ScottContinuous (Approx.getV t i : Approx ρ → ρ) :=
  Approx.get'_scottContinuous (fun hv _ => hv i) fun _ ha _ hu =>
    (Approx.isLUB_proj_v ha i).2 fun _ ⟨v', w', hm, e⟩ => e ▸ hu v' w' hm

@[expose]
public def Dinf.projV (t : Tag) (i : Fin t.arity.1) : D∞ →ₛ D∞ := by
  refine ƛₛ[?_] x ↦ ⟨fun n => (x.approx (n + 1)).getV t i, fun n => ?_⟩
  · rw [← x.coh (n + 1)]
    conv_rhs => rw [D.down, D.shift]
    exact (Approx.getV_imap (D.shift (n + 1) n) (D.shift n (n + 1)) D.shift_bot _).symm
  · intro d hne hdir a ha
    apply Dinf.isLUB_of_approx
    intro n
    simpa [Function.comp, Set.image_image] using
      ((Dinf.scottContinuous_approx (n + 1)).comp
        (Approx.getV_scottContinuous)) hne hdir ha

@[simp]
theorem Dinf.projV_op {v : List.Vector D∞ t.arity.1} {w} :
    Dinf.projV t i (Dinf.op t v w) = v.get i := by
  apply Dinf.ext; intro n
  show Approx.getV t i ((Dinf.op t v w).approx (n + 1)) = _
  simp [Dinf.op, List.Vector.get_map]

@[expose]
public def Dinf.fst : D∞ →ₛ D∞ := Dinf.projV .pair ⟨0, by simp [Tag.arity]⟩
@[expose]
public def Dinf.snd : D∞ →ₛ D∞ := Dinf.projV .pair ⟨1, by simp [Tag.arity]⟩

@[simp]
public theorem Dinf.fst_bot : Dinf.fst ⊥ = ⊥ := Dinf.ext fun _ => rfl

@[simp]
public theorem Dinf.snd_bot : Dinf.snd ⊥ = ⊥ := Dinf.ext fun _ => rfl

@[simp]
public theorem Dinf.fst_pair : Dinf.fst (Dinf.pair a b) = a := Dinf.projV_op

@[simp]
public theorem Dinf.snd_pair : Dinf.snd (Dinf.pair a b) = b := Dinf.projV_op

open Classical in
@[expose]
public def Dinf.guardInj : D∞ →ₛ D∞ →ₛ D∞ →ₛ D∞ :=
  ƛₛ x z y ↦ Dinf.case (fun t => ƛₛ _ ↦
    if t = .ne then Dinf.ne else if ∃ c k, t = .inj c k then z else y) x

strict_lemmas guardInj (z y : D∞) : Dinf.guardInj x z y

@[expose]
public def Dinf.fstNe : D∞ →ₛ D∞ := ƛₛ p ↦ Dinf.guardInj p p (Dinf.fst p)

@[expose]
public def Dinf.sndNe : D∞ →ₛ D∞ := ƛₛ p ↦ Dinf.guard p (Dinf.snd p)

public theorem Dinf.fstNe_apply (p : D∞) : Dinf.fstNe p = Dinf.guardInj p p (Dinf.fst p) := rfl

public theorem Dinf.guardInj_of_tagOf (h : x.tagOf = some t) (ht : t ≠ .ne)
    (hi : ∀ c k, t ≠ .inj c k) (z y : D∞) : Dinf.guardInj x z y = y := by
  simp [Dinf.guardInj, h, ht, hi]

public theorem Dinf.guardInj_of_tagOf_inj (h : x.tagOf = some (.inj c k)) (z y : D∞) :
    Dinf.guardInj x z y = z := by
  simp [Dinf.guardInj, h]

public theorem Dinf.sndNe_apply (p : D∞) : Dinf.sndNe p = Dinf.guard p (Dinf.snd p) := rfl

strict_lemmas fstNe : Dinf.fstNe x

strict_lemmas sndNe : Dinf.sndNe x

@[simp]
public theorem Dinf.fstNe_pair (a b : D∞) : Dinf.fstNe (Dinf.pair a b) = a := by
  rw [Dinf.fstNe_apply, Dinf.guardInj_of_tagOf (Dinf.tagOf_pair a b) nofun nofun, Dinf.fst_pair]

@[simp]
public theorem Dinf.sndNe_pair (a b : D∞) : Dinf.sndNe (Dinf.pair a b) = b := by
  simp [Dinf.sndNe, Dinf.guard_of_tagOf (Dinf.tagOf_pair a b)]

public theorem Dinf.shift_approx_of_le (x : D∞) {m n : Nat} (h : m ≤ n) :
    D.shift n m (x.approx n) = x.approx m := by
  induction n with
  | zero => obtain rfl : m = 0 := Nat.le_zero.mp h; simp
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with hm | hm
    · have hmn : m ≤ n := Nat.lt_succ_iff.mp hm
      rw [← ih hmn, ← D.shift_comp (m := n) (by grind), x.coh n]
    · obtain rfl : m = n + 1 := Nat.le_antisymm h hm
      simp

public theorem Dinf.eq_ne_of_tagOf {x : D∞} (h : x.tagOf = some .ne) : x = Dinf.ne := by
  apply Dinf.ext
  intro n
  cases n with
  | zero => cases x.approx 0; rfl
  | succ n =>
    rcases e : x.approx (n + 1) with _ | ⟨t, v, w⟩
    · have h1 := Dinf.shift_approx_of_le x (Nat.succ_le_succ (Nat.zero_le n))
      rw [e] at h1
      have h2 : x.approx 1 = ⊥ := h1.symm.trans D.shift_bot
      rw [Dinf.tagOf, h2] at h
      exact absurd h nofun
    · obtain rfl : t = .ne := Option.some.inj ((Dinf.tagOf_of_approx e).symm.trans h)
      show _ = Approx.op .ne _ _
      congr 1
      · exact (List.Vector.eq_nil _).trans (List.Vector.eq_nil _).symm
      · exact (List.Vector.eq_nil _).trans (List.Vector.eq_nil _).symm

theorem Dinf.emb_approx_le (x : D∞) (n : Nat) : Dinf.emb (x.approx n) ≤ x := by
  intro m
  show D.shift n m (x.approx n) ≤ x.approx m
  rcases Nat.le_total m n with h | h
  · rw [Dinf.shift_approx_of_le x h]
  · rw [← Dinf.shift_approx_of_le x h]
    exact D.shift_up_down_le h _

@[simp]
theorem Dinf.emb_approx (x : D n) (k : Nat) :
    (Dinf.emb x).approx k = D.shift n k x := rfl

theorem Dinf.isLUB_emb_approx (x : D∞) :
    IsLUB (Set.range fun n => Dinf.emb (x.approx n)) x := by
  constructor
  · rintro _ ⟨n, rfl⟩; exact Dinf.emb_approx_le x n
  · intro u hu m
    have := hu ⟨m, rfl⟩ m
    rwa [Dinf.emb_approx, D.shift_zero] at this

theorem Dinf.up_approx_le (a : D∞) (n : Nat) : D.up (a.approx n) ≤ a.approx (n + 1) := by
  simpa [D.embedding, a.coh n] using (D.embedding).inj_ret (a.approx (n + 1))

theorem Dinf.emb_approx_monotone (a : D∞) : Monotone (fun n => Dinf.emb (a.approx n)) := by
  intro p q hpq k
  show D.shift p k (a.approx p) ≤ D.shift q k (a.approx q)
  conv_lhs => rw [← Dinf.shift_approx_of_le a hpq]
  exact D.shift_shift_le hpq k _

theorem Dinf.directedOn_emb_approx (a : D∞) :
    DirectedOn (· ≤ ·) (Set.range fun n => Dinf.emb (a.approx n)) :=
  directedOn_range_of_monotone (Dinf.emb_approx_monotone a)

@[expose]
public def Dinf.appAt (t : Tag) (j : Fin t.arity.2) (f a : D∞) (n : Nat) : D∞ :=
  Dinf.emb ((f.approx (n + 1)).getW t j (a.approx n))

theorem Dinf.appAt_succ (t : Tag) (j : Fin t.arity.2) (f a : D∞) (n : Nat) :
    Dinf.appAt t j f a n ≤ Dinf.appAt t j f a (n + 1) := by
  rw [Dinf.appAt, Dinf.appAt]
  have key : (f.approx (n + 1)).getW t j (a.approx n)
      = D.down ((f.approx (n + 2)).getW t j (D.up (a.approx n))) := by
    rw [← f.coh (n + 1)]
    conv_lhs => rw [D.down, D.shift]
    exact Approx.getW_imap (D.shift (n+1) n) (D.shift n (n+1)) D.shift_bot _ _
  rw [key, ← Dinf.emb_up (D.down _)]
  exact ((Dinf.emb).monotone (D.embedding.inj_ret _)).trans
    ((Dinf.emb).monotone (Approx.getW_mono_arg _ (Dinf.up_approx_le a n)))

public theorem Dinf.appAt_monotone (t : Tag) (j : Fin t.arity.2) (f a : D∞) :
    Monotone (Dinf.appAt t j f a) :=
  monotone_nat_of_le_succ (Dinf.appAt_succ t j f a)

theorem Approx.getW_scottContinuous [CompletePartialOrder ρ] (a : ρ) :
    ScottContinuous (fun x : Approx ρ => x.getW t j a) :=
  Approx.get'_scottContinuous (fun _ hw => hw j a) fun hd ha _ hu =>
    (Approx.isLUB_proj_w hd ha j a).2 fun _ ⟨v', w', hm, e⟩ => e ▸ hu v' w' hm

public theorem Dinf.scottContinuous_projW [Preorder E] {f a : E → D∞}
    (hf : ScottContinuous f) (ha : ScottContinuous a) :
    ScottContinuous fun e => sSup (Set.range (Dinf.appAt t j (f e) (a e))) := by
  apply ScottContinuous.sSup_range
  · intro n
    refine ScottContinuous.comp ?_ (Dinf.emb).scottContinuous
    exact ScottContinuous.comp₂
      (fun h₁ h₂ => le_trans (Approx.getW_mono h₁ _) (Approx.getW_mono_arg _ h₂))
      (fun b => Approx.getW_scottContinuous b) (fun x => Approx.getW_scottContinuous_arg x)
      (hf.comp (Dinf.scottContinuous_approx (n + 1))) (ha.comp (Dinf.scottContinuous_approx n))
  · intro e p q hpq; exact Dinf.appAt_monotone t j (f e) (a e) hpq

@[expose]
public def Dinf.projW (t : Tag) (j : Fin t.arity.2) : D∞ →ₛ D∞ →ₛ D∞ := by
  refine ƛₛ[?_] f ↦ ƛₛ[?_] a ↦ sSup (Set.range (Dinf.appAt t j f a))
  · apply Dinf.scottContinuous_projW <;> fun_prop
  · apply ScottContinuousF.of_apply₂; intro a
    apply Dinf.scottContinuous_projW <;> fun_prop

public theorem Dinf.stages_monotone (f : D∞ →ₛ D∞) (a : D∞) :
    Monotone fun n => Dinf.emb ((f (Dinf.emb (a.approx n))).approx n) := fun _ _ h =>
  ((Dinf.emb).monotone ((f.monotone (Dinf.emb_approx_monotone a h)) _)).trans
    (Dinf.emb_approx_monotone _ h)

public theorem Dinf.isLUB_stages (f : D∞ →ₛ D∞) (a : D∞) :
    IsLUB (Set.range fun n => Dinf.emb ((f (Dinf.emb (a.approx n))).approx n)) (f a) := by
  have stage : ∀ {k m n}, k ≤ n → m ≤ n →
      Dinf.emb ((f (Dinf.emb (a.approx k))).approx m)
        ≤ Dinf.emb ((f (Dinf.emb (a.approx n))).approx n) := fun hk hm =>
    ((Dinf.emb).monotone ((f.monotone (Dinf.emb_approx_monotone a hk)) _)).trans
      (Dinf.emb_approx_monotone _ hm)
  refine ⟨?_, fun u hu => ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (Dinf.emb_approx_le _ n).trans (f.monotone (Dinf.emb_approx_le a n))
  · refine (f.scottContinuous (Set.range_nonempty _) (Dinf.directedOn_emb_approx a)
      (Dinf.isLUB_emb_approx a)).2 ?_
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    refine (Dinf.isLUB_emb_approx _).2 ?_
    rintro _ ⟨m, rfl⟩
    exact (stage (le_max_left k m) (le_max_right k m)).trans (hu ⟨max k m, rfl⟩)

theorem Dinf.sSup_stages (f : D∞ →ₛ D∞) (a : D∞) :
    sSup (Set.range fun n => Dinf.emb ((f (Dinf.emb (a.approx n))).approx n)) = f a :=
  (directedOn_range_of_monotone (Dinf.stages_monotone f a)).isLUB_sSup.unique (Dinf.isLUB_stages f a)

theorem Dinf.projW_op (t : Tag) (j : Fin t.arity.2) {v : List.Vector D∞ t.arity.1}
    {w : List.Vector (D∞ →ₛ D∞) t.arity.2} (a : D∞) :
    Dinf.projW t j (Dinf.op t v w) a = (w.get j) a := by
  have hstage : Set.range (Dinf.appAt t j (Dinf.op t v w) a)
      = Set.range (fun n => Dinf.emb (((w.get j) (Dinf.emb (a.approx n))).approx n)) := by
    refine congrArg Set.range (funext fun n => ?_)
    simp [Dinf.appAt, Dinf.op, Approx.getW, Approx.get'_op, List.Vector.get_map]
  show sSup (Set.range (Dinf.appAt t j (Dinf.op t v w) a)) = (w.get j) a
  rw [hstage, Dinf.sSup_stages]

theorem Dinf.op_inj (h : Dinf.op t v w = Dinf.op t v' w') : v.1 = v'.1 ∧ w.1 = w'.1 :=
  ⟨congrArg Subtype.val (List.Vector.ext fun i => by
      simpa [Dinf.projV_op] using congrArg (Dinf.projV t i) h),
    congrArg Subtype.val (List.Vector.ext fun j => ScottContinuousF.ext fun a => by
      simpa [Dinf.projW_op] using congrArg (fun z => Dinf.projW t j z a) h)⟩

@[expose]
public def Dinf.app : D∞ →ₛ D∞ →ₛ D∞ := Dinf.projW .lam ⟨0, by simp [Tag.arity]⟩

public instance : CoeFun D∞ (fun _ => D∞ → D∞) where
  coe x := Dinf.app x

open Lean PrettyPrinter Delaborator SubExpr in
@[delab app.DFunLike.coe]
public meta def Dinf.delabApp : Delab := do
  let e ← getExpr
  unless e.isAppOfArity ``DFunLike.coe 6 do failure
  let g := e.getArg! 4
  unless g.isAppOfArity ``DFunLike.coe 6 && (g.getArg! 4).isConstOf ``Dinf.app do failure
  let f ← withNaryArg 4 <| withNaryArg 5 delab
  let a ← withNaryArg 5 delab
  match f with
  | `($h $as*) => `($h $as* $a)
  | _ => `($f $a)

@[simp]
public theorem Dinf.app_lam (b : D∞ →ₛ D∞) (a : D∞)
  : Dinf.app (Dinf.lam b) a = b a := Dinf.projW_op _ _ a

@[simp]
public theorem Dinf.app_bot (a : D∞) : Dinf.app ⊥ a = ⊥ := by
  have h := Dinf.app.monotone (bot_le : ⊥ ≤ Dinf.lam (ƛₛ _ ↦ ⊥)) a
  simpa using h

@[expose]
public def Dinf.appNe : D∞ →ₛ D∞ →ₛ D∞ := ƛₛ f a ↦ Dinf.guard f (Dinf.app f a)

public theorem Dinf.appNe_apply (f a : D∞) : Dinf.appNe f a = Dinf.guard f (Dinf.app f a) := rfl

strict_lemmas appNe (a : D∞) : Dinf.appNe x a

@[simp]
public theorem Dinf.appNe_lam (b : D∞ →ₛ D∞) (a : D∞) : Dinf.appNe (Dinf.lam b) a = b a := by
  simp [Dinf.appNe, Dinf.guard_of_tagOf (Dinf.tagOf_lam b)]

public theorem Dinf.appNe_seq (a f x : D∞) : Dinf.appNe (a ⨾ f) x = a ⨾ Dinf.appNe f x :=
  Dinf.seq_strict (f := fun f => Dinf.appNe f x) (Dinf.appNe_bot x) a f

public theorem Dinf.projV_of_tagOf (h : x.tagOf = some t') (ht : t' ≠ t) (i : Fin t.arity.1) :
    Dinf.projV t i x = ⊥ := by
  apply Dinf.ext; intro n
  show Approx.getV t i (x.approx (n + 1)) = _
  rcases e : x.approx (n + 1) with _ | ⟨t'', v, w⟩
  · rfl
  · obtain rfl : t'' = t' := Option.some.inj ((Dinf.tagOf_of_approx e).symm.trans h)
    simp [Approx.get'_op_of_ne ht]
    rfl

public theorem Dinf.projW_of_tagOf (h : x.tagOf = some t') (ht : t' ≠ t) (j : Fin t.arity.2)
    (a : D∞) : Dinf.projW t j x a = ⊥ := by
  have hz : ∀ n, Dinf.appAt t j x a n = ⊥ := fun n => by
    rw [Dinf.appAt]
    rcases e : x.approx (n + 1) with _ | ⟨t'', v, w⟩
    · exact Dinf.emb_bot
    · obtain rfl : t'' = t' := Option.some.inj ((Dinf.tagOf_of_approx e).symm.trans h)
      simp [Approx.get'_op_of_ne ht, Dinf.emb_bot]
  show sSup (Set.range (Dinf.appAt t j x a)) = ⊥
  rw [show Dinf.appAt t j x a = fun _ => ⊥ from funext hz]
  rw [Set.range_const]
  exact (DirectedOn.isLUB_sSup (d := ({⊥} : Set D∞)) (fun x hx y hy => ⟨⊥, rfl, le_of_eq hx, le_of_eq hy⟩)).unique isLUB_singleton

public theorem Dinf.appNe_of_tagOf (h : f.tagOf = some t) (hl : t ≠ .lam) (hn : t ≠ .ne)
    (a : D∞) : Dinf.appNe f a = ⊥ := by
  rw [Dinf.appNe_apply, Dinf.guard_of_tagOf h hn]
  exact Dinf.projW_of_tagOf h hl _ a

public theorem Dinf.fstNe_of_tagOf (h : p.tagOf = some t) (hp : t ≠ .pair) (hn : t ≠ .ne)
    (hi : ∀ c k, t ≠ .inj c k) : Dinf.fstNe p = ⊥ := by
  rw [Dinf.fstNe_apply, Dinf.guardInj_of_tagOf h hn hi]
  exact Dinf.projV_of_tagOf h hp _

public theorem Dinf.fstNe_of_tagOf_inj (h : p.tagOf = some (.inj c k)) : Dinf.fstNe p = p := by
  rw [Dinf.fstNe_apply, Dinf.guardInj_of_tagOf_inj h]

public theorem Dinf.sndNe_of_tagOf (h : p.tagOf = some t) (hp : t ≠ .pair) (hn : t ≠ .ne) :
    Dinf.sndNe p = ⊥ := by
  rw [Dinf.sndNe_apply, Dinf.guard_of_tagOf h hn]
  exact Dinf.projV_of_tagOf h hp _

public theorem Dinf.whenRefl_of_tagOf (h : p.tagOf = some t) (hr : t ≠ .refl) (hn : t ≠ .ne)
    (y : D∞) : Dinf.whenRefl p y = ⊥ := by
  simp [Dinf.whenRefl, h, hr, hn]

public theorem Dinf.whenStar_of_tagOf (h : p.tagOf = some t) (hs : t ≠ .star) (hn : t ≠ .ne)
    (y : D∞) : Dinf.whenStar p y = ⊥ := by
  simp [Dinf.whenStar, h, hs, hn]

@[expose]
public def Dinf.dispatch (a : Nat) : (Fin a → D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞ := by
  refine ƛₛ[?_] h ↦ Dinf.case fun t => match t with
    | .inj c k => if hk : k < a then ƛₛ x ↦ h ⟨k, hk⟩ (Dinf.projV (.inj c k) ⟨0, Nat.one_pos⟩ x)
      else ƛₛ _ ↦ ⊥
    | _ => ƛₛ _ ↦ ⊥
  refine ScottContinuous.comp (ScottContinuous.of_apply₂ fun t => ?_) (Dinf.case).scottContinuous
  cases t with
  | inj c k =>
    by_cases hk : k < a
    · simp [hk]
      fun_prop
    · simp [hk]
  | _ => fun_prop

@[simp]
public theorem Dinf.dispatch_inj (h : Fin a → D∞ →ₛ D∞) (c : Nat) (k : Fin a) (v : D∞) :
    Dinf.dispatch a h (Dinf.inj c k v) = h k v := by
  simp [Dinf.dispatch, k.isLt]
  exact congrArg (h k) Dinf.projV_op

@[expose]
public def Dinf.dispatchNe (a : Nat) : (Fin a → D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞ :=
  ƛₛ h d ↦ Dinf.guard d (Dinf.dispatch a h d)

public theorem Dinf.dispatchNe_apply (h : Fin a → D∞ →ₛ D∞) (d : D∞) :
    Dinf.dispatchNe a h d = Dinf.guard d (Dinf.dispatch a h d) := rfl

strict_lemmas dispatchNe (h : Fin a → D∞ →ₛ D∞) : Dinf.dispatchNe a h x

@[simp]
public theorem Dinf.dispatchNe_inj (h : Fin a → D∞ →ₛ D∞) (c : Nat) (k : Fin a) (v : D∞) :
    Dinf.dispatchNe a h (Dinf.inj c k v) = h k v := by
  simp [Dinf.dispatchNe, Dinf.guard_of_tagOf (Dinf.tagOf_inj c k v)]

public theorem Dinf.dispatchNe_of_tagOf (h : x.tagOf = some t) (hn : t ≠ .ne)
    (hi : ∀ c k, t = .inj c k → a ≤ k) (g : Fin a → D∞ →ₛ D∞) : Dinf.dispatchNe a g x = ⊥ := by
  rw [Dinf.dispatchNe_apply, Dinf.guard_of_tagOf h hn]
  cases t with
  | inj c k => simp [Dinf.dispatch, h, Nat.not_lt.mpr (hi c k rfl)]
  | _ => simp [Dinf.dispatch, h]

@[simp]
public theorem Dinf.univ_inj : Dinf.univ ℓ = Dinf.univ ℓ' ↔ ℓ = ℓ' := by
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  exact Tag.univ.inj (Option.some.inj (congrArg Dinf.tagOf h))

@[simp]
public theorem Dinf.mu_inj : Dinf.mu c d = Dinf.mu c' d' ↔ c = c' ∧ d = d' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  obtain rfl : c = c' := Tag.mu.inj (Option.some.inj (congrArg Dinf.tagOf h))
  simpa using Dinf.op_inj h

@[simp]
public theorem Dinf.pi_inj : Dinf.pi a f = Dinf.pi a' f' ↔ a = a' ∧ f = f' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  simpa using Dinf.op_inj h

@[simp]
public theorem Dinf.sigma_inj : Dinf.sigma a f = Dinf.sigma a' f' ↔ a = a' ∧ f = f' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  simpa using Dinf.op_inj h

@[simp]
public theorem Dinf.id_inj : Dinf.id t a b = Dinf.id t' a' b' ↔ t = t' ∧ a = a' ∧ b = b' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  simpa using Dinf.op_inj h

public theorem Dinf.tagOf_of_fst (h : (Dinf.fst y).tagOf = some t) : y.tagOf = some .pair := by
  have e : (Dinf.fst y).approx 1 = (y.approx 2).getV .pair ⟨0, by simp [Tag.arity]⟩ := rfl
  rw [Dinf.tagOf, e] at h
  rcases ey : y.approx 2 with _ | ⟨t', v, w⟩
  · simp [ey] at h
  · by_cases ht : t' = .pair
    · subst ht
      exact Dinf.tagOf_of_approx ey
    · simp [ey, Approx.get'_op_of_ne ht] at h

public theorem Dinf.tagOf_of_fstNe (h : (Dinf.fstNe y).tagOf = some t) :
    y.tagOf = some .pair ∨ y = Dinf.ne ∨ ∃ c k, y.tagOf = some (.inj c k) := by
  rcases hy : y.tagOf with _ | t'
  · rw [← Dinf.eq_bot_iff_tagOf] at hy
    simp [hy] at h
  · by_cases ht : t' = .ne
    · subst ht
      exact .inr (.inl (Dinf.eq_ne_of_tagOf hy))
    · by_cases hi : ∃ c k, t' = .inj c k
      · obtain ⟨c, k, rfl⟩ := hi
        exact .inr (.inr ⟨c, k, rfl⟩)
      · simp at hi
        rw [Dinf.fstNe_apply, Dinf.guardInj_of_tagOf hy ht hi] at h
        exact .inl (hy ▸ Dinf.tagOf_of_fst h)

@[expose]
public def Dinf.unlessPair : (D∞ →ₛ D∞) →ₛ D∞ →ₛ D∞ :=
  ƛₛ q y ↦ Dinf.case (fun t => if t = .pair then ƛₛ z ↦ z else q) y

@[simp]
public theorem Dinf.unlessPair_bot (q : D∞ →ₛ D∞) : Dinf.unlessPair q ⊥ = ⊥ := rfl

public theorem Dinf.unlessPair_of_pair (h : y.tagOf = some .pair) (q : D∞ →ₛ D∞) :
    Dinf.unlessPair q y = y := by
  simp [Dinf.unlessPair, h]

@[simp]
theorem Dinf.unlessPair_pair (q : D∞ →ₛ D∞) (a b : D∞) :
    Dinf.unlessPair q (Dinf.pair a b) = Dinf.pair a b :=
  Dinf.unlessPair_of_pair (Dinf.tagOf_pair a b) q

theorem Dinf.unlessPair_of_tagOf (h : y.tagOf = some t) (ht : t ≠ .pair) (q : D∞ →ₛ D∞) :
    Dinf.unlessPair q y = q y := by
  simp [Dinf.unlessPair, h, ht]

@[expose]
public noncomputable def Dinf.graphLeaf (r : D∞ →ₛ D∞ →ₛ D∞) : D∞ →ₛ D∞ →ₛ D∞ :=
  ƛₛ d y ↦ Dinf.unlessPair (ƛₛ z ↦ Dinf.pair z (r d z)) y

public theorem Dinf.graphLeaf_of_pair (h : y.tagOf = some .pair) (r : D∞ →ₛ D∞ →ₛ D∞) (d : D∞) :
    Dinf.graphLeaf r d y = y := by
  simp [Dinf.graphLeaf, Dinf.unlessPair_of_pair h]

@[simp]
public theorem Dinf.graphLeaf_pair (r : D∞ →ₛ D∞ →ₛ D∞) (d a b : D∞) :
    Dinf.graphLeaf r d (Dinf.pair a b) = Dinf.pair a b := by
  simp [Dinf.graphLeaf]

theorem Dinf.graphLeaf_of_tagOf (h : y.tagOf = some t) (ht : t ≠ .pair) (r : D∞ →ₛ D∞ →ₛ D∞)
    (d : D∞) : Dinf.graphLeaf r d y = Dinf.pair y (r d y) := by
  simp [Dinf.graphLeaf, Dinf.unlessPair_of_tagOf h ht]

public theorem Dinf.graphLeaf_inj (r : D∞ →ₛ D∞ →ₛ D∞) (d : D∞) (c j : Nat) (u : D∞) :
    Dinf.graphLeaf r d (Dinf.inj c j u) = Dinf.pair (Dinf.inj c j u) (r d (Dinf.inj c j u)) :=
  Dinf.graphLeaf_of_tagOf (Dinf.tagOf_inj c j u) (by simp) r d

public theorem Dinf.graphLeaf_idem (r : D∞ →ₛ D∞ →ₛ D∞) (d d' y : D∞) :
    Dinf.graphLeaf r d' (Dinf.graphLeaf r d y) = Dinf.graphLeaf r d y := by
  cases h : y.tagOf with
  | none => simp [Dinf.graphLeaf, Dinf.unlessPair, h]
  | some t =>
    by_cases ht : t = .pair
    · subst ht
      rw [Dinf.graphLeaf_of_pair h, Dinf.graphLeaf_of_pair h]
    · rw [Dinf.graphLeaf_of_tagOf h ht, Dinf.graphLeaf_pair]

@[expose]
public def Dinf.graphLeafNe (r : D∞ →ₛ D∞ →ₛ D∞) : D∞ →ₛ D∞ →ₛ D∞ :=
  ƛₛ d y ↦ Dinf.guard y (Dinf.graphLeaf r d y)

strict_lemmas graphLeafNe (r : D∞ →ₛ D∞ →ₛ D∞) (d : D∞) : Dinf.graphLeafNe r d x

public theorem Dinf.graphLeafNe_of_pair (h : y.tagOf = some .pair) (r : D∞ →ₛ D∞ →ₛ D∞) (d : D∞) :
    Dinf.graphLeafNe r d y = y := by
  simp [Dinf.graphLeafNe, Dinf.guard_of_tagOf h, Dinf.graphLeaf_of_pair h]

@[simp]
public theorem Dinf.graphLeafNe_pair (r : D∞ →ₛ D∞ →ₛ D∞) (d a b : D∞) :
    Dinf.graphLeafNe r d (Dinf.pair a b) = Dinf.pair a b :=
  Dinf.graphLeafNe_of_pair (Dinf.tagOf_pair a b) r d

public theorem Dinf.graphLeafNe_inj (r : D∞ →ₛ D∞ →ₛ D∞) (d : D∞) (c j : Nat) (u : D∞) :
    Dinf.graphLeafNe r d (Dinf.inj c j u) = Dinf.pair (Dinf.inj c j u) (r d (Dinf.inj c j u)) := by
  simp [Dinf.graphLeafNe, Dinf.guard_of_tagOf (Dinf.tagOf_inj c j u), Dinf.graphLeaf_inj]

public theorem Dinf.graphLeafNe_idem (r : D∞ →ₛ D∞ →ₛ D∞) (d d' y : D∞) :
    Dinf.graphLeafNe r d' (Dinf.graphLeafNe r d y) = Dinf.graphLeafNe r d y := by
  cases h : y.tagOf with
  | none =>
    obtain rfl := Dinf.eq_bot_iff_tagOf.mpr h
    simp
  | some t =>
    by_cases hn : t = .ne
    · subst hn
      obtain rfl := Dinf.eq_ne_of_tagOf h
      simp
    · by_cases hp : t = .pair
      · subst hp
        rw [Dinf.graphLeafNe_of_pair h, Dinf.graphLeafNe_of_pair h]
      · simp [Dinf.graphLeafNe, Dinf.guard_of_tagOf h hn, Dinf.graphLeaf_of_tagOf h hp,
          Dinf.guard_of_tagOf (Dinf.tagOf_pair _ _)]

public theorem Dinf.seq_assoc (x y z : D∞) : (x ⨾ y) ⨾ z = x ⨾ y ⨾ z := by
  by_cases hx : x = ⊥
  · simp [hx]
  · simp [Dinf.seq_of_ne_bot hx]

@[simp]
public theorem Dinf.ne_seq (y : D∞) : Dinf.ne ⨾ y = y :=
  Dinf.seq_of_ne_bot (by simp) y

public theorem Dinf.seq_self (x : D∞) : x ⨾ x = x := by
  by_cases hx : x = ⊥
  · simp [hx]
  · exact Dinf.seq_of_ne_bot hx x

public theorem Dinf.seq_left_comm (x y z : D∞) : x ⨾ y ⨾ z = y ⨾ x ⨾ z := by
  by_cases hx : x = ⊥ <;> by_cases hy : y = ⊥ <;> simp [hx, hy, Dinf.seq_of_ne_bot]

@[simp]
public theorem Dinf.seq_seq_self (x y : D∞) : x ⨾ x ⨾ y = x ⨾ y := by
  rw [← Dinf.seq_assoc, Dinf.seq_self]

public theorem Dinf.approx_ne_bot {x : D∞} (hx : x ≠ ⊥) (n : Nat) : x.approx (n + 1) ≠ ⊥ := by
  intro h
  have h1 := Dinf.shift_approx_of_le x (Nat.succ_le_succ (Nat.zero_le n))
  rw [h, D.shift_bot] at h1
  exact hx (Dinf.eq_bot_iff_tagOf.mpr (by rw [Dinf.tagOf, ← h1]; rfl))

public theorem Dinf.lam_getW (g : D∞ →ₛ D∞) (n : Nat) (e : D n) :
    Approx.getW .lam ⟨0, by decide⟩ ((Dinf.lam g).approx (n + 1)) e = (g (Dinf.emb e)).approx n := by
  show Approx.get' .lam _ (Approx.op .lam _ _) = _
  rw [Approx.get'_op]
  rfl

public theorem Dinf.pair_getV (p q : D∞) (n : Nat) :
    Approx.getV .pair ⟨0, by decide⟩ ((Dinf.pair p q).approx (n + 1)) = p.approx n ∧
      Approx.getV .pair ⟨1, by decide⟩ ((Dinf.pair p q).approx (n + 1)) = q.approx n := by
  refine ⟨?_, ?_⟩ <;>
  · show Approx.get' .pair _ (Approx.op .pair _ _) = _
    rw [Approx.get'_op]
    rfl

public theorem Dinf.inj_getV (c k : Nat) (v : D∞) (n : Nat) :
    Approx.getV (.inj c k) ⟨0, Nat.one_pos⟩ ((Dinf.inj c k v).approx (n + 1)) = v.approx n := by
  show Approx.get' (.inj c k) _ (Approx.op (.inj c k) _ _) = _
  rw [Approx.get'_op]
  rfl
