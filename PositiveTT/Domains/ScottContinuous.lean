module

public import Mathlib.Order.CompletePartialOrder

public structure ScottContinuousF (D : Type u) (E : Type v) [Preorder D] [Preorder E] where
  to_fun : D → E
  scott_continuous : ScottContinuous to_fun
infixr:25 "→ₛ" => ScottContinuousF

public instance [Preorder D] [Preorder E] : FunLike (D →ₛ E) D E where
  coe f := f.to_fun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[ext]
public theorem ScottContinuousF.ext [Preorder D] [Preorder E]
    {f g : ScottContinuousF D E} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.coe_injective (funext h)

@[simp]
public theorem ScottContinuousF.to_fun_eq_coe [Preorder D] [Preorder E]
    (f : D →ₛ E) : f.to_fun = f :=
  rfl

public theorem ScottContinuousF.monotone [Preorder D] [Preorder E] (f : D →ₛ E) : Monotone f :=
  f.scott_continuous.monotone

@[fun_prop]
public theorem ScottContinuous.const_fun [Preorder D] [Preorder E] (c : E) :
    ScottContinuous fun _ : D => c :=
  ScottContinuous.const c

@[fun_prop]
public theorem ScottContinuous.id_fun [Preorder D] : ScottContinuous fun d : D => d :=
  ScottContinuous.id

notation "ƛₛ[" p "]" a "↦" b => ScottContinuousF.mk (fun a ↦ b) p
syntax "ƛₛ" (ppSpace Lean.Parser.Term.funBinder)+ " ↦ " term : term

macro_rules
  | `(ƛₛ $x:funBinder ↦ $b) =>
    `(ScottContinuousF.mk (fun $x ↦ $b) (by first | exact ScottContinuous.const_fun _ | fun_prop))
  | `(ƛₛ $x:funBinder $xs:funBinder* ↦ $b) => `(ƛₛ $x ↦ ƛₛ $xs* ↦ $b)

notation "ƛₒ[" p "]" a "↦" b => OrderHom.mk (fun a ↦ b) p

@[simp]
public theorem ScottContinuousF.mk_coe [Preorder D] [Preorder E]
  (f : D → E) (h : ScottContinuous f)
  : (ScottContinuousF.mk f h : D → E) = f := rfl

@[simp]
public theorem ScottContinuousF.mk_lam_apply [Preorder α] [Preorder β]
  (f : α → β) (h : ScottContinuous f) (x : α)
  : (ScottContinuousF.mk f h) x = f x := rfl

public instance [Preorder D] [Preorder E] : Preorder (D →ₛ E) where
  le f g := ∀ x, f x ≤ g x
  le_refl f x := le_refl (f x)
  le_trans f g h hfg hgh x := le_trans (hfg x) (hgh x)

public instance [Preorder D] [PartialOrder E] : PartialOrder (D →ₛ E) where
  le_antisymm f g hfg hgf := by ext x; exact le_antisymm (hfg x) (hgf x)

public instance [Preorder D] [Preorder E] [OrderBot E] : OrderBot (D →ₛ E) where
  bot      := ⟨fun _ => ⊥, ScottContinuous.const_fun ⊥⟩
  bot_le _ := fun _ => bot_le

public theorem directedOn_image_apply [Preorder D] [Preorder E] {s : Set (D →ₛ E)}
    (hs : DirectedOn (· ≤ ·) s) (x : D) :
    DirectedOn (· ≤ ·) ((fun f : D →ₛ E => f x) '' s) := by
  rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
  obtain ⟨h, hh, hfh, hgh⟩ := hs f hf g hg
  exact ⟨h x, ⟨h, hh, rfl⟩, hfh x, hgh x⟩

public theorem ScottContinuous.sSup_image [Preorder D] [CompletePartialOrder E] {s : Set (D →ₛ E)}
    (hs : DirectedOn (· ≤ ·) s) :
    ScottContinuous fun x => sSup ((fun f : D →ₛ E => f x) '' s) := by
  intro d hne hd a ha
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    refine (directedOn_image_apply hs x).sSup_le ?_
    rintro _ ⟨f, hf, rfl⟩
    exact le_trans (f.monotone (ha.1 hx))
                   ((directedOn_image_apply hs a).le_sSup ⟨f, hf, rfl⟩)
  · intro u hu
    refine (directedOn_image_apply hs a).sSup_le ?_
    rintro _ ⟨f, hf, rfl⟩
    refine (f.scott_continuous hne hd ha).2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact le_trans ((directedOn_image_apply hs x).le_sSup ⟨f, hf, rfl⟩) (hu ⟨x, hx, rfl⟩)

open Classical in
public noncomputable instance [Preorder D] [CompletePartialOrder E] :
    CompletePartialOrder (D →ₛ E) where
  sSup s := if h : DirectedOn (· ≤ ·) s then
      ⟨fun x => sSup ((fun f : D →ₛ E => f x) '' s), ScottContinuous.sSup_image h⟩
    else ⊥
  lubOfDirected s hs := by
    rw [dite_eq_left_of_eq_true (eq_true hs)]
    constructor
    · intro f hf x
      exact (directedOn_image_apply hs x).le_sSup ⟨f, hf, rfl⟩
    · intro u hu x
      refine (directedOn_image_apply hs x).sSup_le ?_
      rintro _ ⟨f, hf, rfl⟩
      exact hu hf x

public structure Embedding (D : Type u) (E : Type v) [Preorder D] [Preorder E] where
  inj : D →ₛ E
  ret : E →ₛ D
  ret_inj : ∀ e, ret (inj e) = e
  inj_ret : ∀ d, inj (ret d) ≤ d

@[fun_prop]
public theorem ScottContinuousF.scottContinuous [Preorder α] [Preorder β]
  (f : α →ₛ β) : ScottContinuous (fun x => f x) := f.scott_continuous

@[fun_prop]
public theorem ScottContinuousF.mk_apply [Preorder α] [Preorder β] [Preorder E] {g : E → α → β}
    {p : ∀ e, ScottContinuous (g e)} {x : α} (h : ScottContinuous fun e => g e x) :
    ScottContinuous fun e => (ƛₛ[p e] a ↦ g e a) x :=
  h

open Classical in
@[fun_prop]
public theorem ScottContinuous.apply {α : ι → Type v} [∀ i, Preorder (α i)] (i : ι) :
    ScottContinuous (fun f : ∀ i, α i => f i) := by
  intro d _ _ a ha
  constructor
  · rintro _ ⟨f, hf, rfl⟩; exact ha.1 hf i
  · intro c hc
    have hub : a ≤ Function.update a i c := by
      refine ha.2 fun f hf j => ?_
      by_cases hj : j = i
      · subst hj; simpa using hc ⟨f, hf, rfl⟩
      · simpa [Function.update_of_ne hj] using ha.1 hf j
    simpa using hub i

@[fun_prop]
public theorem ScottContinuous.ite [Preorder D] [Preorder E] {c : Prop} [Decidable c]
    {f g : D → E} (hf : ScottContinuous f) (hg : ScottContinuous g) :
    ScottContinuous fun a => if c then f a else g a := by
  by_cases h : c <;> simpa [h]

@[fun_prop]
public lemma ScottContinuous.of_apply₂ {β : α → _} {f : γ → ∀ x, β x}
  [Preorder γ] [∀ x, Preorder <| β x]
  (hf : ∀ a, ScottContinuous (f · a)) : ScottContinuous f := by
  intro d hne hd a ha
  constructor
  · rintro _ ⟨x, hx, rfl⟩ i
    exact ((hf i) hne hd ha).1 ⟨x, hx, rfl⟩
  · intro u hu i
    refine ((hf i) hne hd ha).2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hu ⟨x, hx, rfl⟩ i

@[fun_prop]
public theorem ScottContinuousF.apply [Preorder D] [CompletePartialOrder E] (x : D) :
    ScottContinuous (fun f : D →ₛ E => f x) := by
  intro d hne hdir a ha
  constructor
  · rintro _ ⟨f, hf, rfl⟩
    exact ha.1 hf x
  · intro u hu
    refine le_trans (ha.2 (?_ : (ƛₛ[ScottContinuous.sSup_image hdir] y ↦
      sSup ((fun f : D →ₛ E => f y) '' d)) ∈ upperBounds d) x) ?_
    · intro f hf y
      exact (directedOn_image_apply hdir y).le_sSup ⟨f, hf, rfl⟩
    · refine (directedOn_image_apply hdir x).sSup_le ?_
      rintro _ ⟨f, hf, rfl⟩
      exact hu ⟨f, hf, rfl⟩

@[fun_prop]
public lemma ScottContinuousF.of_apply₂ [Preorder γ] [Preorder α] [Preorder β] {f : γ → α →ₛ β}
  (hf : ∀ a, ScottContinuous (f · a)) : ScottContinuous f := by
  intro d hne hd a ha
  constructor
  · rintro _ ⟨x, hx, rfl⟩ i
    exact ((hf i) hne hd ha).1 ⟨x, hx, rfl⟩
  · intro u hu i
    refine ((hf i) hne hd ha).2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hu ⟨x, hx, rfl⟩ i

public theorem ScottContinuous.comp₂ [Preorder α] [Preorder β] [Preorder γ] [Preorder E]
    {g : α → β → γ} {f₁ : E → α} {f₂ : E → β}
    (hm : ∀ {a₁ a₂ b₁ b₂}, a₁ ≤ a₂ → b₁ ≤ b₂ → g a₁ b₁ ≤ g a₂ b₂)
    (hg₁ : ∀ b, ScottContinuous (g · b)) (hg₂ : ∀ a, ScottContinuous (g a))
    (h₁ : ScottContinuous f₁) (h₂ : ScottContinuous f₂) :
    ScottContinuous fun e => g (f₁ e) (f₂ e) := by
  intro d hne hdir c hc
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    exact hm (h₁.monotone (hc.1 hx)) (h₂.monotone (hc.1 hx))
  · intro u hu
    refine (hg₂ (f₁ c) (hne.image f₂) (hdir.mono_comp h₂.monotone) (h₂ hne hdir hc)).2 ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine (hg₁ (f₂ x) (hne.image f₁) (hdir.mono_comp h₁.monotone) (h₁ hne hdir hc)).2 ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨z, hz, hyz, hxz⟩ := hdir y hy x hx
    exact le_trans (hm (h₁.monotone hyz) (h₂.monotone hxz)) (hu ⟨z, hz, rfl⟩)

@[fun_prop]
public lemma ScottContinuousF.scottContinuous_apply [Preorder α] [Preorder β]
    [CompletePartialOrder γ]
  {f : α → β →ₛ γ} (hf : ScottContinuous f) {g : α → β} (hg : ScottContinuous g) :
  ScottContinuous fun x => f x (g x) := by
  intro d hne hd a ha
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    exact le_trans (hf.monotone (ha.1 hx) (g x))
                   ((f a).monotone (hg.monotone (ha.1 hx)))
  · intro u hu
    refine ((f a).scottContinuous (hne.image g)
      (hd.mono_comp hg.monotone) (hg hne hd ha)).2 ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ((hf.comp (ScottContinuousF.apply (g x))) hne hd ha).2 ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hyz, hxz⟩ := hd y hy x hx
    exact le_trans (le_trans (hf.monotone hyz (g x))
      ((f z).monotone (hg.monotone hxz))) (hu ⟨z, hz, rfl⟩)

public theorem directedOn_range_of_monotone [Preorder β] {g : Nat → β} (h : Monotone g) :
    DirectedOn (· ≤ ·) (Set.range g) := by
  rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩
  exact ⟨_, ⟨max k₁ k₂, rfl⟩, h (le_max_left _ _), h (le_max_right _ _)⟩

@[fun_prop]
public theorem ScottContinuous.sSup_range [Preorder α] [CompletePartialOrder β]
    {g : Nat → α → β} (hg : ∀ k, ScottContinuous (g k)) (hm : ∀ x, Monotone (g · x)) :
    ScottContinuous fun x => sSup (Set.range (g · x)) := by
  intro d hne hd a ha
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    refine (directedOn_range_of_monotone (hm x)).sSup_le ?_
    rintro _ ⟨k, rfl⟩
    exact le_trans ((hg k).monotone (ha.1 hx))
      ((directedOn_range_of_monotone (hm a)).le_sSup ⟨k, rfl⟩)
  · intro u hu
    refine (directedOn_range_of_monotone (hm a)).sSup_le ?_
    rintro _ ⟨k, rfl⟩
    refine ((hg k) hne hd ha).2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact le_trans ((directedOn_range_of_monotone (hm x)).le_sSup ⟨k, rfl⟩) (hu ⟨x, hx, rfl⟩)

@[expose]
public def ScottContinuous.lfp [CompletePartialOrder β] : (β →ₛ β) →ₛ β := by
  refine ƛₛ[?_] f ↦ sSup (Set.range ((⇑f)^[·] ⊥))
  apply ScottContinuous.sSup_range
  · intro k; induction k <;> simp [Function.iterate_succ_apply']
    case succ ih =>
      exact ScottContinuousF.scottContinuous_apply ScottContinuous.id ih
  · intro f; apply monotone_nat_of_le_succ
    intro n; induction n
    case zero => simp
    case succ n ih =>
      simpa [Function.iterate_succ_apply'] using f.monotone ih

public theorem ScottContinuous.lfp_fix [CompletePartialOrder β] (f : β →ₛ β) :
    f (ScottContinuous.lfp f) = ScottContinuous.lfp f := by
  set c : Nat → β := fun n => (⇑f)^[n] ⊥ with hc
  have hstep : ∀ n, c (n + 1) = f (c n) := fun n => Function.iterate_succ_apply' _ _ _
  have hmono : Monotone c := by
    apply monotone_nat_of_le_succ
    intro n; induction n
    case zero => exact bot_le
    case succ m ih => rw [hstep m, hstep (m + 1)]; exact f.monotone ih
  have hdir := directedOn_range_of_monotone hmono
  have hle : ∀ n, c n ≤ ScottContinuous.lfp f := fun n => hdir.le_sSup ⟨n, rfl⟩
  apply le_antisymm
  · have hlub : IsLUB (Set.range c) (ScottContinuous.lfp f) :=
      ⟨fun _ hx => by obtain ⟨n, rfl⟩ := hx; exact hle n, fun _ hu => hdir.sSup_le hu⟩
    refine (f.scottContinuous (Set.range_nonempty c) hdir hlub).2 ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact (hstep n).ge.trans (hle (n + 1))
  · refine hdir.sSup_le ?_
    rintro _ ⟨n, rfl⟩
    cases n
    case zero => exact bot_le
    case succ m => rw [hstep]; exact f.monotone (hle m)

@[fun_prop]
public theorem ScottContinuousF.mk_scottContinuous [Preorder E] [Preorder α] [Preorder β]
    {g : E → α → β} {p : ∀ e, ScottContinuous (g e)} (h : ∀ a, ScottContinuous fun e => g e a) :
    ScottContinuous fun e => ScottContinuousF.mk (g e) (p e) :=
  ScottContinuousF.of_apply₂ h

public theorem ScottContinuousF.le₁ [Preorder α] [Preorder β] (F : α →ₛ β) (h : x₁ ≤ x₂) : F x₁ ≤ F x₂ :=
  F.monotone h

public theorem ScottContinuousF.le₂ [Preorder α] [Preorder β] [Preorder γ] (F : α →ₛ β →ₛ γ)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : F x₁ y₁ ≤ F x₂ y₂ :=
  le_trans (F.monotone hx y₁) ((F x₂).monotone hy)

public theorem ScottContinuousF.le₃ [Preorder α] [Preorder β] [Preorder γ] [Preorder δ]
    (F : α →ₛ β →ₛ γ →ₛ δ) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hz : z₁ ≤ z₂) : F x₁ y₁ z₁ ≤ F x₂ y₂ z₂ :=
  le_trans (ScottContinuousF.le₂ F hx hy z₁) ((F x₂ y₂).monotone hz)

public theorem ScottContinuousF.le₄ [Preorder α] [Preorder β] [Preorder γ] [Preorder δ]
    [Preorder ε] (F : α →ₛ β →ₛ γ →ₛ δ →ₛ ε) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hz : z₁ ≤ z₂)
    (hw : w₁ ≤ w₂) : F x₁ y₁ z₁ w₁ ≤ F x₂ y₂ z₂ w₂ :=
  le_trans (ScottContinuousF.le₃ F hx hy hz w₁) ((F x₂ y₂ z₂).monotone hw)
