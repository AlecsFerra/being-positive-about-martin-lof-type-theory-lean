module

public import PositiveTT.Structure.PER
public import PositiveTT.Domains.Dinf
public import PositiveTT.Model.World
public import PositiveTT.Model.TypePERs

namespace Realizability

open Realizability

public inductive DecodeAt (ℓ : Nat) (U : (ℓ' : Nat) → ℓ' < ℓ → PER D∞) (W : World) :
    D∞ → D∞ → PER D∞ → Prop where
  | univ (lt : ℓ' < ℓ) : DecodeAt ℓ U W (Dinf.univ ℓ') (Dinf.univ ℓ') (U ℓ' lt)
  | mu (entry : W c = some ⟨l, A, F⟩) (level : l ≤ ℓ) (index : i₁ ~ i₂ ∈ₚ A) :
      DecodeAt ℓ U W (Dinf.mu c i₁) (Dinf.mu c i₂) (F i₁)
  | pi (dom : DecodeAt ℓ U W t₁ t₂ A)
      (cod : ∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → DecodeAt ℓ U W (υ₁ a₁) (υ₂ a₂) (F a₁)) :
      DecodeAt ℓ U W (Dinf.pi t₁ υ₁) (Dinf.pi t₂ υ₂) (PiRel Dinf.app A F)
  | sigma (dom : DecodeAt ℓ U W t₁ t₂ A)
      (cod : ∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → DecodeAt ℓ U W (υ₁ a₁) (υ₂ a₂) (F a₁)) :
      DecodeAt ℓ U W (Dinf.sigma t₁ υ₁) (Dinf.sigma t₂ υ₂) (SigmaRel Dinf.fst Dinf.snd A F)
  | id (ty : DecodeAt ℓ U W t₁ t₂ T) (lhs : a₁ ~ a₂ ∈ₚ T) (rhs : b₁ ~ b₂ ∈ₚ T) :
      DecodeAt ℓ U W (Dinf.id t₁ a₁ b₁) (Dinf.id t₂ a₂ b₂) (IdRel T a₁ b₂)
  | top : DecodeAt ℓ U W Dinf.top Dinf.top TopRel

public theorem DecodeAt.univ_left (h : DecodeAt ℓ U W (Dinf.univ ℓ') t₂ τ) :
    ∃ lt, t₂ = Dinf.univ ℓ' ∧ τ = U ℓ' lt := by
  generalize e : Dinf.univ ℓ' = t₁ at h
  cases h with
  | univ lt => grind [Dinf.univ_inj]
  | _ => simpa using congrArg Dinf.tagOf e

public theorem DecodeAt.mu_left (h : DecodeAt ℓ U W (Dinf.mu c i₁) t₂ τ) :
    ∃ l A, ∃ F : A →ₚ PER D∞, ∃ i₂, W c = some ⟨l, A, F⟩ ∧ l ≤ ℓ ∧ i₁ ~ i₂ ∈ₚ A ∧
      t₂ = Dinf.mu c i₂ ∧ τ = F i₁ := by
  generalize e : Dinf.mu c i₁ = t₁ at h
  cases h with
  | mu entry level index =>
    obtain ⟨rfl, rfl⟩ := Dinf.mu_inj.mp e
    exact ⟨_, _, _, _, entry, level, index, rfl, rfl⟩
  | _ => simpa using congrArg Dinf.tagOf e

theorem DecodeAt.pi_left (h : DecodeAt ℓ U W (Dinf.pi t₁ υ₁) t τ) :
    ∃ t₂ υ₂ A, ∃ F : A →ₚ PER D∞, t = Dinf.pi t₂ υ₂ ∧ DecodeAt ℓ U W t₁ t₂ A ∧
      (∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → DecodeAt ℓ U W (υ₁ a₁) (υ₂ a₂) (F a₁)) ∧
      τ = PiRel Dinf.app A F := by
  generalize e : Dinf.pi t₁ υ₁ = t' at h
  cases h with
  | pi dom cod =>
    obtain ⟨rfl, rfl⟩ := Dinf.pi_inj.mp e
    exact ⟨_, _, _, _, rfl, dom, cod, rfl⟩
  | _ => simpa using congrArg Dinf.tagOf e

theorem DecodeAt.sigma_left (h : DecodeAt ℓ U W (Dinf.sigma t₁ υ₁) t τ) :
    ∃ t₂ υ₂ A, ∃ F : A →ₚ PER D∞, t = Dinf.sigma t₂ υ₂ ∧ DecodeAt ℓ U W t₁ t₂ A ∧
      (∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → DecodeAt ℓ U W (υ₁ a₁) (υ₂ a₂) (F a₁)) ∧
      τ = SigmaRel Dinf.fst Dinf.snd A F := by
  generalize e : Dinf.sigma t₁ υ₁ = t' at h
  cases h with
  | sigma dom cod =>
    obtain ⟨rfl, rfl⟩ := Dinf.sigma_inj.mp e
    exact ⟨_, _, _, _, rfl, dom, cod, rfl⟩
  | _ => simpa using congrArg Dinf.tagOf e

public theorem DecodeAt.id_left (h : DecodeAt ℓ U W (Dinf.id t₁ a₁ b₁) t τ) :
    ∃ t₂ a₂ b₂ T, t = Dinf.id t₂ a₂ b₂ ∧ DecodeAt ℓ U W t₁ t₂ T ∧ a₁ ~ a₂ ∈ₚ T ∧
      b₁ ~ b₂ ∈ₚ T ∧ τ = IdRel T a₁ b₂ := by
  generalize e : Dinf.id t₁ a₁ b₁ = t' at h
  cases h with
  | id ty lhs rhs =>
    obtain ⟨rfl, rfl, rfl⟩ := Dinf.id_inj.mp e
    exact ⟨_, _, _, _, rfl, ty, lhs, rhs, rfl⟩
  | _ => simpa using congrArg Dinf.tagOf e

public theorem DecodeAt.top_left
    (h : DecodeAt ℓ U W Dinf.top t₂ τ) : t₂ = Dinf.top ∧ τ = TopRel := by
  generalize e : Dinf.top = t₁ at h
  cases h with
  | top => exact ⟨rfl, rfl⟩
  | _ => simpa using congrArg Dinf.tagOf e

theorem DecodeAt.decides (h : DecodeAt ℓ U W t₁ t₂ τ) :
    ∀ t₂' τ', DecodeAt ℓ U W t₁ t₂' τ' → τ = τ' := by
  induction h with
  | univ lt =>
    intro _ _ h'
    obtain ⟨_, -, rfl⟩ := h'.univ_left
    rfl
  | mu entry =>
    intro _ _ h'
    obtain ⟨_, _, _, _, entry', -, -, -, rfl⟩ := h'.mu_left
    cases entry.symm.trans entry'
    rfl
  | pi _ _ ihdom ihcod =>
    intro _ _ h'
    obtain ⟨_, _, _, _, rfl, dom', cod', rfl⟩ := h'.pi_left
    obtain rfl := ihdom _ _ dom'
    exact PiRel.congr fun a₁ a₂ r => ihcod a₁ a₂ r _ _ (cod' a₁ a₂ r)
  | sigma _ _ ihdom ihcod =>
    intro _ _ h'
    obtain ⟨_, _, _, _, rfl, dom', cod', rfl⟩ := h'.sigma_left
    obtain rfl := ihdom _ _ dom'
    exact SigmaRel.congr fun a₁ a₂ r => ihcod a₁ a₂ r _ _ (cod' a₁ a₂ r)
  | @id _ _ T _ _ _ _ _ lhs rhs ih =>
    intro _ _ h'
    obtain ⟨_, _, _, _, rfl, ty', -, rhs', rfl⟩ := h'.id_left
    obtain rfl := ih _ _ ty'
    exact IdRel.congr (T.refl_left lhs) (T.trans (T.symm rhs) rhs')
  | top =>
    intro _ _ h'
    obtain ⟨-, rfl⟩ := h'.top_left
    rfl

public theorem DecodeAt.symm (h : DecodeAt ℓ U W t₁ t₂ τ) : DecodeAt ℓ U W t₂ t₁ τ := by
  induction h with
  | univ lt => exact .univ lt
  | @mu _ _ _ F _ _ entry level index =>
    have e : F _ = F _ := F.respRelation _ _ index
    simpa [e] using .mu entry level (PER.symm _ index)
  | @pi _ _ _ _ _ F _ _ ihdom ihcod =>
    refine .pi ihdom fun a₂ a₁ r => ?_
    have e : F _ = F _ := F.respRelation _ _ (PER.symm _ r)
    simpa [e] using ihcod a₁ a₂ (PER.symm _ r)
  | @sigma _ _ _ _ _ F _ _ ihdom ihcod =>
    refine .sigma ihdom fun a₂ a₁ r => ?_
    have e : F _ = F _ := F.respRelation _ _ (PER.symm _ r)
    simpa [e] using ihcod a₁ a₂ (PER.symm _ r)
  | @id _ _ T _ _ _ _ _ lhs rhs ih =>
    rw [← IdRel.congr (T.symm lhs) rhs]
    exact .id ih (T.symm lhs) (T.symm rhs)
  | top => exact .top

public theorem DecodeAt.trans (h₁ : DecodeAt ℓ U W t₁ t₂ τ) (h₂ : DecodeAt ℓ U W t₂ t₃ τ') :
    DecodeAt ℓ U W t₁ t₃ τ := by
  induction h₁ generalizing t₃ τ' with
  | univ lt =>
    obtain ⟨_, rfl, -⟩ := h₂.univ_left
    exact .univ lt
  | @mu _ _ A _ _ _ entry level index =>
    obtain ⟨_, _, _, _, entry₂, -, index₂, rfl, -⟩ := h₂.mu_left
    cases entry.symm.trans entry₂
    exact .mu entry level (A.trans index index₂)
  | @pi _ _ A _ _ _ dom cod ihdom ihcod =>
    obtain ⟨_, _, _, _, rfl, dom₂, cod₂, -⟩ := h₂.pi_left
    obtain rfl := dom.symm.decides _ _ dom₂
    exact .pi (ihdom dom₂) fun a₁ a₃ r => ihcod a₁ a₃ r (cod₂ a₃ a₃ (A.refl_right r))
  | @sigma _ _ A _ _ _ dom cod ihdom ihcod =>
    obtain ⟨_, _, _, _, rfl, dom₂, cod₂, -⟩ := h₂.sigma_left
    obtain rfl := dom.symm.decides _ _ dom₂
    exact .sigma (ihdom dom₂) fun a₁ a₃ r => ihcod a₁ a₃ r (cod₂ a₃ a₃ (A.refl_right r))
  | @id _ _ T _ _ _ _ ty lhs rhs ih =>
    obtain ⟨_, _, _, _, rfl, ty₂, lhs₂, rhs₂, -⟩ := h₂.id_left
    obtain rfl := ty.symm.decides _ _ ty₂
    rw [← IdRel.congr (T.refl_left lhs) (T.symm rhs₂)]
    exact .id (ih ty₂) (T.trans lhs lhs₂) (T.trans rhs rhs₂)
  | top =>
    obtain ⟨rfl, -⟩ := h₂.top_left
    exact .top

@[expose]
public def Universe (W : World) (ℓ : Nat) : PER D∞ where
  rel t₁ t₂ := ∃ τ, DecodeAt ℓ (fun ℓ' _ => Universe W ℓ') W t₁ t₂ τ
  sym := ⟨fun _ _ h => ⟨_, h.choose_spec.symm⟩⟩
  tra := ⟨fun _ _ _ h₁ h₂ => ⟨_, h₁.choose_spec.trans h₂.choose_spec⟩⟩

@[expose]
public def Decode (ℓ : Nat) (W : World) (t₁ t₂ : D∞) (τ : PER D∞) : Prop :=
  DecodeAt ℓ (fun ℓ' _ => Universe W ℓ') W t₁ t₂ τ

scoped notation:40 " ⊨[" W "] " t₁:51 " ∼ " t₂:51 " ∈[" ℓ "] " τ:41 => Decode ℓ W t₁ t₂ τ

public theorem univRel_iff : t₁ ~ t₂ ∈ₚ Universe W ℓ ↔ ∃ τ, ⊨[W] t₁ ∼ t₂ ∈[ℓ] τ := by
  rw [Universe]
  rfl

public theorem DecodeAt.cumul (h : DecodeAt ℓ U W t₁ t₂ τ) (hle : ℓ ≤ ℓ')
    (hU : ∀ ℓ'' lt lt', U ℓ'' lt = U' ℓ'' lt') : DecodeAt ℓ' U' W t₁ t₂ τ := by
  induction h with
  | univ lt => exact hU _ lt (lt.trans_le hle) ▸ .univ _
  | mu entry level index => exact .mu entry (level.trans hle) index
  | pi _ _ ihdom ihcod => exact .pi ihdom ihcod
  | sigma _ _ ihdom ihcod => exact .sigma ihdom ihcod
  | id _ lhs rhs ih => exact .id ih lhs rhs
  | top => exact .top

public theorem Decode.cumul (h : ⊨[W] t₁ ∼ t₂ ∈[ℓ] τ) (hle : ℓ ≤ ℓ') : ⊨[W] t₁ ∼ t₂ ∈[ℓ'] τ :=
  DecodeAt.cumul h hle fun _ _ _ => rfl

public theorem Decode.left_eq (h : ⊨[W] t₁ ∼ t₂ ∈[ℓ] τ) (h' : ⊨[W] t₁ ∼ t₂' ∈[ℓ'] τ') : τ = τ' :=
  DecodeAt.decides (h.cumul (le_max_left ℓ ℓ')) _ _ (h'.cumul (le_max_right ℓ ℓ'))

public theorem Decode.symm (h : ⊨[W] t₁ ∼ t₂ ∈[ℓ] τ) : ⊨[W] t₂ ∼ t₁ ∈[ℓ] τ :=
  DecodeAt.symm h

public theorem Decode.right_eq (h : ⊨[W] t₁ ∼ t₂ ∈[ℓ] τ) (h' : ⊨[W] t₁' ∼ t₂ ∈[ℓ'] τ') : τ = τ' :=
  Decode.left_eq (Decode.symm h) (Decode.symm h')

public theorem Decode.mid_eq (h : ⊨[W] t₁ ∼ t₂ ∈[ℓ] τ) (h' : ⊨[W] t₂ ∼ t₃ ∈[ℓ'] τ') : τ = τ' :=
  Decode.left_eq (Decode.symm h) h'

public theorem Decode.trans (h : ⊨[W] t₁ ∼ t₂ ∈[ℓ] τ) (h' : ⊨[W] t₂ ∼ t₃ ∈[ℓ'] τ') :
    ⊨[W] t₁ ∼ t₃ ∈[max ℓ ℓ'] τ :=
  DecodeAt.trans (h.cumul (le_max_left ℓ ℓ')) (h'.cumul (le_max_right ℓ ℓ'))

@[expose]
public def Decode.per (W : World) (t₁ t₂ : D∞) : PER D∞ where
  rel x y := ∃ ℓ τ, (⊨[W] t₁ ∼ t₂ ∈[ℓ] τ) ∧ x ~ y ∈ₚ τ
  sym := ⟨fun _ _ ⟨ℓ, τ, h, r⟩ => ⟨ℓ, τ, h, τ.symm r⟩⟩
  tra := ⟨fun _ _ _ ⟨ℓ, τ, h, r⟩ ⟨_, _, h', r'⟩ => by
    obtain rfl := Decode.left_eq h h'
    exact ⟨ℓ, τ, h, τ.trans r r'⟩⟩

public theorem Decode.per_eq (h : ⊨[W] t₁ ∼ t₂ ∈[ℓ] τ) : Decode.per W t₁ t₂ = τ := by
  ext x y
  constructor
  · rintro ⟨_, _, h', r⟩
    rwa [Decode.left_eq h h']
  · intro r
    exact ⟨ℓ, τ, h, r⟩

public theorem Decode.per_left (h : ⊨[W] t₁ ∼ t₂ ∈[ℓ] τ) (h' : ⊨[W] t₁ ∼ t₂' ∈[ℓ'] τ') :
    Decode.per W t₁ t₂ = Decode.per W t₁ t₂' := by
  rw [Decode.per_eq h, Decode.per_eq h', Decode.left_eq h h']

public theorem Decode.per_right (h : ⊨[W] t₁ ∼ t₂ ∈[ℓ] τ) (h' : ⊨[W] t₁' ∼ t₂ ∈[ℓ'] τ') :
    Decode.per W t₁ t₂ = Decode.per W t₁' t₂ := by
  rw [Decode.per_eq h, Decode.per_eq h', Decode.right_eq h h']

@[expose]
public def Decodes (W : World) (A : PER D∞) (U₁ U₂ : D∞ → D∞) : Prop :=
  ∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → ∃ ℓ τ, ⊨[W] U₁ a₁ ∼ U₂ a₂ ∈[ℓ] τ

@[expose]
public noncomputable def Decodes.fam (h : Decodes W A U₁ U₂) : A →ₚ PER D∞ where
  toFun a := Decode.per W (U₁ a) (U₂ a)
  respCarrier _ _ _ := rfl
  respRelation _ _ r := by
    obtain ⟨_, _, d₁⟩ := h _ _ (A.refl_left r)
    obtain ⟨_, _, d⟩ := h _ _ r
    obtain ⟨_, _, d₂⟩ := h _ _ (A.refl_right r)
    exact (Decode.per_left d₁ d).trans (Decode.per_right d d₂)

public theorem Decodes.fib_eq (h : Decodes W A U₁ U₂) (r : a₁ ~ a₂ ∈ₚ A)
    (d : ⊨[W] U₁ a₁ ∼ U₂ a₂ ∈[ℓ] τ) : h.fam a₁ = τ := by
  obtain ⟨_, _, d'⟩ := h _ _ (A.refl_left r)
  exact (Decode.per_left d' d).trans (Decode.per_eq d)

public theorem Decode.univ_eq
    (h : ⊨[W] Dinf.univ ℓ' ∼ Dinf.univ ℓ' ∈[ℓ] τ) : τ = Universe W ℓ' := by
  obtain ⟨_, -, rfl⟩ := DecodeAt.univ_left h
  rfl

public theorem Decode.univ (ℓ : Nat) : ⊨[W] Dinf.univ ℓ ∼ Dinf.univ ℓ ∈[ℓ + 1] Universe W ℓ :=
  DecodeAt.univ (Nat.lt_succ_self ℓ)

public theorem Decode.top : ⊨[W] Dinf.top ∼ Dinf.top ∈[ℓ] TopRel := DecodeAt.top

public theorem Decode.mu (h : W c = some ⟨l, A, F⟩) (hl : l ≤ ℓ) (hd : i₁ ~ i₂ ∈ₚ A) :
    ⊨[W] Dinf.mu c i₁ ∼ Dinf.mu c i₂ ∈[ℓ] F i₁ :=
  DecodeAt.mu h hl hd

public theorem Decode.id (d : ⊨[W] t₁ ∼ t₂ ∈[ℓ] T) (lhs : a₁ ~ a₂ ∈ₚ T) (rhs : b₁ ~ b₂ ∈ₚ T) :
    ⊨[W] Dinf.id t₁ a₁ b₁ ∼ Dinf.id t₂ a₂ b₂ ∈[ℓ] IdRel T a₁ b₂ :=
  DecodeAt.id d lhs rhs

public theorem Decode.id_left (h : ⊨[W] Dinf.id t₁ a₁ b₁ ∼ t ∈[ℓ] τ) :
    ∃ t₂ a₂ b₂ T, t = Dinf.id t₂ a₂ b₂ ∧ (⊨[W] t₁ ∼ t₂ ∈[ℓ] T) ∧ a₁ ~ a₂ ∈ₚ T ∧
      b₁ ~ b₂ ∈ₚ T ∧ τ = IdRel T a₁ b₂ :=
  DecodeAt.id_left h

public theorem Universe.cumul (h : t₁ ~ t₂ ∈ₚ Universe W ℓ) (hle : ℓ ≤ ℓ') :
    t₁ ~ t₂ ∈ₚ Universe W ℓ' := by
  obtain ⟨τ, d⟩ := univRel_iff.mp h
  exact univRel_iff.mpr ⟨τ, d.cumul hle⟩

public theorem Decode.pi_inv (h : ⊨[W] Dinf.pi t₁ υ₁ ∼ Dinf.pi t₂ υ₂ ∈[ℓ] τ) :
    ∃ A, ∃ F : A →ₚ PER D∞, (⊨[W] t₁ ∼ t₂ ∈[ℓ] A) ∧
      (∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → ⊨[W] υ₁ a₁ ∼ υ₂ a₂ ∈[ℓ] F a₁) ∧ τ = PiRel Dinf.app A F := by
  obtain ⟨_, _, A, F, e, dom, cod, rfl⟩ := DecodeAt.pi_left h
  obtain ⟨rfl, rfl⟩ := Dinf.pi_inj.mp e
  exact ⟨A, F, dom, cod, rfl⟩

public theorem Decode.sigma_inv (h : ⊨[W] Dinf.sigma t₁ υ₁ ∼ Dinf.sigma t₂ υ₂ ∈[ℓ] τ) :
    ∃ A, ∃ F : A →ₚ PER D∞, (⊨[W] t₁ ∼ t₂ ∈[ℓ] A) ∧
      (∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → ⊨[W] υ₁ a₁ ∼ υ₂ a₂ ∈[ℓ] F a₁) ∧
        τ = SigmaRel Dinf.fst Dinf.snd A F := by
  obtain ⟨_, _, A, F, e, dom, cod, rfl⟩ := DecodeAt.sigma_left h
  obtain ⟨rfl, rfl⟩ := Dinf.sigma_inj.mp e
  exact ⟨A, F, dom, cod, rfl⟩

public theorem DecodeAt.transport (d : DecodeAt ℓ U W t₁ t₂ τ)
    (hU : ∀ ℓ' lt lt', U ℓ' lt = U' ℓ' lt')
    (hW : W.upTo ℓ ≤ W') : DecodeAt ℓ U' W' t₁ t₂ τ := by
  induction d with
  | univ lt => exact hU _ lt lt ▸ .univ lt
  | mu entry level index =>
    exact .mu (hW _ _ (by unfold World.upTo; simp [entry, level])) level index
  | pi _ _ ihdom ihcod => exact .pi ihdom ihcod
  | sigma _ _ ihdom ihcod => exact .sigma ihdom ihcod
  | id _ lhs rhs ih => exact .id ih lhs rhs
  | top => exact .top

public theorem Universe.agree (h : World.Agree ℓ W W') : Universe W ℓ = Universe W' ℓ := by
  induction ℓ using Nat.strong_induction_on generalizing W W' with
  | _ ℓ ih =>
    have le : ∀ V V', World.Agree ℓ V V' → Universe V ℓ ≤ Universe V' ℓ := by
      intro V V' h _ _ r
      obtain ⟨τ, d⟩ := univRel_iff.mp r
      refine univRel_iff.mpr ⟨τ, d.transport (fun ℓ' lt _ => ?_) ?_⟩
      · exact ih ℓ' lt (h.mono lt.le)
      · exact (le_of_eq h).trans V'.upTo_le
    exact le_antisymm (le W W' h) (le W' W h.symm)

public theorem Decode.agree (h : World.Agree ℓ W W') (d : ⊨[W] t₁ ∼ t₂ ∈[ℓ] τ) :
    ⊨[W'] t₁ ∼ t₂ ∈[ℓ] τ :=
  DecodeAt.transport d (fun _ lt _ => Universe.agree (h.mono lt.le)) ((le_of_eq h).trans W'.upTo_le)

public theorem Decode.extend (hle : W ≤ W') (hag : ∀ ℓ' < ℓ, World.Agree ℓ' W W')
    (d : ⊨[W] t₁ ∼ t₂ ∈[ℓ] τ) : ⊨[W'] t₁ ∼ t₂ ∈[ℓ] τ :=
  DecodeAt.transport d (fun ℓ' lt _ => Universe.agree (hag ℓ' lt)) (W.upTo_le.trans hle)

public theorem Decode.meet (hb : BddAbove ({W₁, W₂} : Set World))
    (hag : ∀ ℓ' < ℓ, World.Agree ℓ' W₁ W₂)
    (h₁ : ⊨[W₁] t₁ ∼ t₂ ∈[ℓ] τ) (h₂ : ⊨[W₂] t₁ ∼ t₂ ∈[ℓ] τ') : ⊨[W₁ ⊓ W₂] t₁ ∼ t₂ ∈[ℓ] τ := by
  induction h₁ generalizing τ' with
  | univ lt =>
    rw [← Universe.agree ((hag _ lt).inf.trans (hag _ lt).symm)]
    exact DecodeAt.univ lt
  | mu entry level index =>
    obtain ⟨_, _, _, _, entry₂, -, -, -, -⟩ := DecodeAt.mu_left h₂
    obtain ⟨V, hV⟩ := hb
    have e₁ := hV (Set.mem_insert _ _) _ _ entry
    have e₂ := hV (Set.mem_insert_of_mem _ rfl) _ _ entry₂
    cases e₁.symm.trans e₂
    exact DecodeAt.mu (by simp [World.inf_apply, entry, entry₂]) level index
  | pi _ _ ihdom ihcod =>
    obtain ⟨_, _, _, _, e, dom₂, cod₂, -⟩ := DecodeAt.pi_left h₂
    obtain ⟨rfl, rfl⟩ := Dinf.pi_inj.mp e
    have d := ihdom dom₂
    obtain rfl := Decode.left_eq (Decode.extend inf_le_right (fun ℓ' lt => (hag ℓ' lt).inf) d) dom₂
    exact DecodeAt.pi d fun a₁ a₂ r => ihcod a₁ a₂ r (cod₂ a₁ a₂ r)
  | sigma _ _ ihdom ihcod =>
    obtain ⟨_, _, _, _, e, dom₂, cod₂, -⟩ := DecodeAt.sigma_left h₂
    obtain ⟨rfl, rfl⟩ := Dinf.sigma_inj.mp e
    have d := ihdom dom₂
    obtain rfl := Decode.left_eq (Decode.extend inf_le_right (fun ℓ' lt => (hag ℓ' lt).inf) d) dom₂
    exact DecodeAt.sigma d fun a₁ a₂ r => ihcod a₁ a₂ r (cod₂ a₁ a₂ r)
  | id _ lhs rhs ih =>
    obtain ⟨_, _, _, _, e, ty₂, -, -, -⟩ := DecodeAt.id_left h₂
    obtain ⟨rfl, rfl, rfl⟩ := Dinf.id_inj.mp e
    exact DecodeAt.id (ih ty₂) lhs rhs
  | top => exact DecodeAt.top

public theorem Decode.meet_eq (hb : BddAbove ({W₁, W₂} : Set World))
    (hag : ∀ ℓ' < ℓ, World.Agree ℓ' W₁ W₂) (h₁ : ⊨[W₁] t₁ ∼ t₂ ∈[ℓ] τ)
    (h₂ : ⊨[W₂] t₁ ∼ t₂ ∈[ℓ] τ') : τ = τ' :=
  Decode.left_eq
    (Decode.extend inf_le_right (fun ℓ' lt => (hag ℓ' lt).inf) (Decode.meet hb hag h₁ h₂)) h₂

public theorem Decode.not_lam (h : ⊨[W] Dinf.lam b ∼ t₂ ∈[ℓ] τ) : False := by
  generalize e : Dinf.lam b = t₁ at h
  cases h <;> simpa using congrArg Dinf.tagOf e

public theorem Decode.not_pair (h : ⊨[W] Dinf.pair a b ∼ t₂ ∈[ℓ] τ) : False := by
  generalize e : Dinf.pair a b = t₁ at h
  cases h <;> simpa using congrArg Dinf.tagOf e

public theorem Decodes.shift (h : Decodes W A U₁ U₂) (r : a₁ ~ a₂ ∈ₚ A) (r' : a₁ ~ a₂' ∈ₚ A)
    (r₀ : a₀ ~ a₂' ∈ₚ A) : Decode.per W (U₁ a₁) (U₂ a₂) = Decode.per W (U₁ a₀) (U₂ a₂') := by
  obtain ⟨_, _, d⟩ := h _ _ r
  obtain ⟨_, _, d'⟩ := h _ _ r'
  obtain ⟨_, _, d₀⟩ := h _ _ r₀
  rw [Decode.per_left d d', Decode.per_right d' d₀]


end Realizability
