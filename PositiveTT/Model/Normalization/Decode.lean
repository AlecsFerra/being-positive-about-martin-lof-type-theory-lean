module

public import PositiveTT.Structure.PER
public import PositiveTT.Domains.Dinf
public import PositiveTT.Model.World
public import PositiveTT.Model.TypePERs

namespace Normalization

open Normalization

public inductive DecodeAt (ℓ : Nat) (U : (ℓ' : Nat) → ℓ' < ℓ → PER D∞) (W : World) :
    D∞ → D∞ → PER D∞ → Prop where
  | univ (lt : ℓ' < ℓ) : DecodeAt ℓ U W (Dinf.univ ℓ') (Dinf.univ ℓ') (U ℓ' lt)
  | mu (hentry : W c = some ⟨l, A, F⟩) (level : l ≤ ℓ) (index : i₁ ~ i₂ ∈ₚ A) :
      DecodeAt ℓ U W (Dinf.mu c i₁) (Dinf.mu c i₂) (F i₁)
  | pi (dom : DecodeAt ℓ U W t₁ t₂ A)
      (cod : ∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → DecodeAt ℓ U W (υ₁ a₁) (υ₂ a₂) (F a₁)) :
      DecodeAt ℓ U W (Dinf.pi t₁ υ₁) (Dinf.pi t₂ υ₂) (PiRel Dinf.appNe A F)
  | sigma (dom : DecodeAt ℓ U W t₁ t₂ A)
      (cod : ∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → DecodeAt ℓ U W (υ₁ a₁) (υ₂ a₂) (F a₁)) :
      DecodeAt ℓ U W (Dinf.sigma t₁ υ₁) (Dinf.sigma t₂ υ₂) (SigmaRel Dinf.fstNe Dinf.sndNe A F)
  | id (ty : DecodeAt ℓ U W t₁ t₂ T) (lhs : a₁ ~ a₂ ∈ₚ T) (rhs : b₁ ~ b₂ ∈ₚ T) :
      DecodeAt ℓ U W (Dinf.id t₁ a₁ b₁) (Dinf.id t₂ a₂ b₂) (IdRel T a₁ b₂).addNe
  | top : DecodeAt ℓ U W Dinf.top Dinf.top TopRel.mixNe
  | ne : DecodeAt ℓ U W Dinf.ne Dinf.ne NeRel

open Classical

namespace DecodeAt

public theorem univ_left (h : DecodeAt ℓ U W (Dinf.univ ℓ') t₂ τ) :
    ∃ lt, t₂ = Dinf.univ ℓ' ∧ τ = U ℓ' lt := by
  generalize e : Dinf.univ ℓ' = t₁ at h
  cases h with
  | univ lt => grind [Dinf.univ_inj]
  | _ => simpa using congrArg Dinf.tagOf e

public theorem mu_left (h : DecodeAt ℓ U W (Dinf.mu c i₁) t₂ τ) :
    ∃ l A, ∃ F : A →ₚ PER D∞, ∃ i₂, W c = some ⟨l, A, F⟩ ∧ l ≤ ℓ ∧ i₁ ~ i₂ ∈ₚ A ∧
      t₂ = Dinf.mu c i₂ ∧ τ = F i₁ := by
  generalize e : Dinf.mu c i₁ = t₁ at h
  cases h with
  | mu hentry level index =>
    obtain ⟨rfl, rfl⟩ := Dinf.mu_inj.mp e
    exact ⟨_, _, _, _, hentry, level, index, rfl, rfl⟩
  | _ => simpa using congrArg Dinf.tagOf e

public theorem pi_left (h : DecodeAt ℓ U W (Dinf.pi t₁ υ₁) t τ) :
    ∃ t₂ υ₂ A, ∃ F : A →ₚ PER D∞, t = Dinf.pi t₂ υ₂ ∧ DecodeAt ℓ U W t₁ t₂ A ∧
      (∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → DecodeAt ℓ U W (υ₁ a₁) (υ₂ a₂) (F a₁)) ∧ τ = PiRel Dinf.appNe A F := by
  generalize e : Dinf.pi t₁ υ₁ = t' at h
  cases h with
  | pi dom cod =>
    obtain ⟨rfl, rfl⟩ := Dinf.pi_inj.mp e
    exact ⟨_, _, _, _, rfl, dom, cod, rfl⟩
  | _ => simpa using congrArg Dinf.tagOf e

public theorem sigma_left (h : DecodeAt ℓ U W (Dinf.sigma t₁ υ₁) t τ) :
    ∃ t₂ υ₂ A, ∃ F : A →ₚ PER D∞, t = Dinf.sigma t₂ υ₂ ∧ DecodeAt ℓ U W t₁ t₂ A ∧
      (∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → DecodeAt ℓ U W (υ₁ a₁) (υ₂ a₂) (F a₁)) ∧ τ = SigmaRel Dinf.fstNe Dinf.sndNe A F := by
  generalize e : Dinf.sigma t₁ υ₁ = t' at h
  cases h with
  | sigma dom cod =>
    obtain ⟨rfl, rfl⟩ := Dinf.sigma_inj.mp e
    exact ⟨_, _, _, _, rfl, dom, cod, rfl⟩
  | _ => simpa using congrArg Dinf.tagOf e

public theorem id_left (h : DecodeAt ℓ U W (Dinf.id t₁ a₁ b₁) t τ) :
    ∃ t₂ a₂ b₂ T, t = Dinf.id t₂ a₂ b₂ ∧ DecodeAt ℓ U W t₁ t₂ T ∧ a₁ ~ a₂ ∈ₚ T ∧
      b₁ ~ b₂ ∈ₚ T ∧ τ = (IdRel T a₁ b₂).addNe := by
  generalize e : Dinf.id t₁ a₁ b₁ = t' at h
  cases h with
  | id ty lhs rhs =>
    obtain ⟨rfl, rfl, rfl⟩ := Dinf.id_inj.mp e
    exact ⟨_, _, _, _, rfl, ty, lhs, rhs, rfl⟩
  | _ => simpa using congrArg Dinf.tagOf e

public theorem top_left (h : DecodeAt ℓ U W Dinf.top t₂ τ) : t₂ = Dinf.top ∧ τ = TopRel.mixNe := by
  generalize e : Dinf.top = t₁ at h
  cases h with
  | top => exact ⟨rfl, rfl⟩
  | _ => simpa using congrArg Dinf.tagOf e

public theorem ne_left (h : DecodeAt ℓ U W Dinf.ne t₂ τ) : t₂ = Dinf.ne ∧ τ = NeRel := by
  generalize e : Dinf.ne = t₁ at h
  cases h with
  | ne => exact ⟨rfl, rfl⟩
  | _ => simpa using congrArg Dinf.tagOf e

end DecodeAt

namespace DecodeAt

theorem decides (h : DecodeAt ℓ U W t₁ t₂ τ) : ∀ t₂' τ', DecodeAt ℓ U W t₁ t₂' τ' → τ = τ' := by
  induction h with
  | univ lt =>
    intro _ _ h'
    obtain ⟨_, -, rfl⟩ := h'.univ_left
    rfl
  | mu hentry =>
    intro _ _ h'
    obtain ⟨_, _, _, _, entry', -, -, -, rfl⟩ := h'.mu_left
    cases hentry.symm.trans entry'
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
    exact congrArg PER.addNe (IdRel.congr (T.refl_left lhs) (T.trans (T.symm rhs) rhs'))
  | top =>
    intro _ _ h'
    obtain ⟨-, rfl⟩ := h'.top_left
    rfl
  | ne =>
    intro _ _ h'
    obtain ⟨-, rfl⟩ := h'.ne_left
    rfl

public theorem symm (h : DecodeAt ℓ U W t₁ t₂ τ) : DecodeAt ℓ U W t₂ t₁ τ := by
  induction h with
  | univ lt => exact .univ lt
  | @mu _ _ _ F _ _ hentry level index =>
    have e : F _ = F _ := F.respRelation _ _ index
    simpa [e] using .mu hentry level (PER.symm _ index)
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
  | ne => exact .ne

public theorem trans (h₁ : DecodeAt ℓ U W t₁ t₂ τ) (h₂ : DecodeAt ℓ U W t₂ t₃ τ') :
    DecodeAt ℓ U W t₁ t₃ τ := by
  induction h₁ generalizing t₃ τ' with
  | univ lt =>
    obtain ⟨_, rfl, -⟩ := h₂.univ_left
    exact .univ lt
  | @mu _ _ A _ _ _ hentry level index =>
    obtain ⟨_, _, _, _, entry₂, -, index₂, rfl, -⟩ := h₂.mu_left
    cases hentry.symm.trans entry₂
    exact .mu hentry level (A.trans index index₂)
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
  | ne =>
    obtain ⟨rfl, -⟩ := h₂.ne_left
    exact .ne

public theorem cumul (h : DecodeAt ℓ U W t₁ t₂ τ) (hle : ℓ ≤ ℓ')
    (hU : ∀ ℓ'' lt lt', U ℓ'' lt = U' ℓ'' lt') : DecodeAt ℓ' U' W t₁ t₂ τ := by
  induction h with
  | univ lt => exact hU _ lt (lt.trans_le hle) ▸ .univ _
  | mu hentry level index => exact .mu hentry (level.trans hle) index
  | pi _ _ ihdom ihcod => exact .pi ihdom ihcod
  | sigma _ _ ihdom ihcod => exact .sigma ihdom ihcod
  | id _ lhs rhs ih => exact .id ih lhs rhs
  | top => exact .top
  | ne => exact .ne

public theorem transport (d : DecodeAt ℓ U W t₁ t₂ τ) (hU : ∀ ℓ' lt lt', U ℓ' lt = U' ℓ' lt')
    (hW : W.upTo ℓ ≤ W') : DecodeAt ℓ U' W' t₁ t₂ τ := by
  induction d with
  | univ lt => exact hU _ lt lt ▸ .univ lt
  | mu hentry level index =>
    exact .mu (hW _ _ (by unfold World.upTo; simp [hentry, level])) level index
  | pi _ _ ihdom ihcod => exact .pi ihdom ihcod
  | sigma _ _ ihdom ihcod => exact .sigma ihdom ihcod
  | id _ lhs rhs ih => exact .id ih lhs rhs
  | top => exact .top
  | ne => exact .ne

end DecodeAt

@[expose]
public def Universe (W : World) (ℓ : Nat) : PER D∞ where
  rel t₁ t₂ := ∃ τ, DecodeAt ℓ (fun ℓ' _ => Universe W ℓ') W t₁ t₂ τ
  sym := ⟨fun _ _ h => ⟨_, h.choose_spec.symm⟩⟩
  tra := ⟨fun _ _ _ h₁ h₂ => ⟨_, h₁.choose_spec.trans h₂.choose_spec⟩⟩

@[expose]
public def Decode (ℓ : Nat) (W : World) (t₁ t₂ : D∞) (τ : PER D∞) : Prop :=
  DecodeAt ℓ (fun ℓ' _ => Universe W ℓ') W t₁ t₂ τ

scoped notation:40 " ⊨[" W "] " t₁:51 " ∼ " t₂:51 " ∈[" ℓ "] " τ:41 => Decode ℓ W t₁ t₂ τ

public theorem Universe.rel_iff : t₁ ~ t₂ ∈ₚ Universe W ℓ ↔ ∃ τ, ⊨[W] t₁ ∼ t₂ ∈[ℓ] τ := by
  rw [Universe]
  rfl

namespace Decode

public theorem cumul (h : ⊨[W] t₁ ∼ t₂ ∈[ℓ] τ) (hle : ℓ ≤ ℓ') : ⊨[W] t₁ ∼ t₂ ∈[ℓ'] τ :=
  DecodeAt.cumul h hle fun _ _ _ => rfl

public theorem left_eq (h : ⊨[W] t₁ ∼ t₂ ∈[ℓ] τ) (h' : ⊨[W] t₁ ∼ t₂' ∈[ℓ'] τ') : τ = τ' :=
  DecodeAt.decides (h.cumul (le_max_left ℓ ℓ')) _ _ (h'.cumul (le_max_right ℓ ℓ'))

public theorem symm (h : ⊨[W] t₁ ∼ t₂ ∈[ℓ] τ) : ⊨[W] t₂ ∼ t₁ ∈[ℓ] τ :=
  DecodeAt.symm h

public theorem right_eq (h : ⊨[W] t₁ ∼ t₂ ∈[ℓ] τ) (h' : ⊨[W] t₁' ∼ t₂ ∈[ℓ'] τ') : τ = τ' :=
  left_eq h.symm h'.symm

public theorem mid_eq (h : ⊨[W] t₁ ∼ t₂ ∈[ℓ] τ) (h' : ⊨[W] t₂ ∼ t₃ ∈[ℓ'] τ') : τ = τ' :=
  left_eq h.symm h'

public theorem trans (h : ⊨[W] t₁ ∼ t₂ ∈[ℓ] τ) (h' : ⊨[W] t₂ ∼ t₃ ∈[ℓ'] τ') :
    ⊨[W] t₁ ∼ t₃ ∈[max ℓ ℓ'] τ :=
  DecodeAt.trans (h.cumul (le_max_left ℓ ℓ')) (h'.cumul (le_max_right ℓ ℓ'))

@[expose]
public def per (W : World) (t₁ t₂ : D∞) : PER D∞ where
  rel x y := ∃ ℓ τ, (⊨[W] t₁ ∼ t₂ ∈[ℓ] τ) ∧ x ~ y ∈ₚ τ
  sym := ⟨fun _ _ ⟨ℓ, τ, h, r⟩ => ⟨ℓ, τ, h, τ.symm r⟩⟩
  tra := ⟨fun _ _ _ ⟨ℓ, τ, h, r⟩ ⟨_, _, h', r'⟩ => by
    obtain rfl := left_eq h h'
    exact ⟨ℓ, τ, h, τ.trans r r'⟩⟩

public theorem per_eq (h : ⊨[W] t₁ ∼ t₂ ∈[ℓ] τ) : per W t₁ t₂ = τ := by
  ext x y
  constructor
  · rintro ⟨_, _, h', r⟩
    rwa [left_eq h h']
  · intro r
    exact ⟨ℓ, τ, h, r⟩

public theorem per_left (h : ⊨[W] t₁ ∼ t₂ ∈[ℓ] τ) (h' : ⊨[W] t₁ ∼ t₂' ∈[ℓ'] τ') :
    per W t₁ t₂ = per W t₁ t₂' := by
  rw [per_eq h, per_eq h', left_eq h h']

public theorem per_right (h : ⊨[W] t₁ ∼ t₂ ∈[ℓ] τ) (h' : ⊨[W] t₁' ∼ t₂ ∈[ℓ'] τ') :
    per W t₁ t₂ = per W t₁' t₂ := by
  rw [per_eq h, per_eq h', right_eq h h']

public theorem univ (ℓ : Nat) : ⊨[W] Dinf.univ ℓ ∼ Dinf.univ ℓ ∈[ℓ + 1] Universe W ℓ :=
  DecodeAt.univ (Nat.lt_succ_self ℓ)

public theorem univ_eq (h : ⊨[W] Dinf.univ ℓ' ∼ Dinf.univ ℓ' ∈[ℓ] τ) : τ = Universe W ℓ' := by
  obtain ⟨_, -, rfl⟩ := DecodeAt.univ_left h
  rfl

public theorem top : ⊨[W] Dinf.top ∼ Dinf.top ∈[ℓ] TopRel.mixNe := DecodeAt.top

public theorem ne : ⊨[W] Dinf.ne ∼ Dinf.ne ∈[ℓ] NeRel := DecodeAt.ne

public theorem mu (h : W c = some ⟨l, A, F⟩) (hl : l ≤ ℓ) (hd : i₁ ~ i₂ ∈ₚ A) :
    ⊨[W] Dinf.mu c i₁ ∼ Dinf.mu c i₂ ∈[ℓ] F i₁ :=
  DecodeAt.mu h hl hd

public theorem id (d : ⊨[W] t₁ ∼ t₂ ∈[ℓ] T) (lhs : a₁ ~ a₂ ∈ₚ T) (rhs : b₁ ~ b₂ ∈ₚ T) :
    ⊨[W] Dinf.id t₁ a₁ b₁ ∼ Dinf.id t₂ a₂ b₂ ∈[ℓ] (IdRel T a₁ b₂).addNe :=
  DecodeAt.id d lhs rhs

public theorem id_left (h : ⊨[W] Dinf.id t₁ a₁ b₁ ∼ t ∈[ℓ] τ) :
    ∃ t₂ a₂ b₂ T, t = Dinf.id t₂ a₂ b₂ ∧ (⊨[W] t₁ ∼ t₂ ∈[ℓ] T) ∧ a₁ ~ a₂ ∈ₚ T ∧
      b₁ ~ b₂ ∈ₚ T ∧ τ = (IdRel T a₁ b₂).addNe :=
  DecodeAt.id_left h

public theorem pi_inv (h : ⊨[W] Dinf.pi t₁ υ₁ ∼ Dinf.pi t₂ υ₂ ∈[ℓ] τ) :
    ∃ A, ∃ F : A →ₚ PER D∞, (⊨[W] t₁ ∼ t₂ ∈[ℓ] A) ∧
      (∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → ⊨[W] υ₁ a₁ ∼ υ₂ a₂ ∈[ℓ] F a₁) ∧ τ = PiRel Dinf.appNe A F := by
  obtain ⟨_, _, A, F, e, dom, cod, rfl⟩ := DecodeAt.pi_left h
  obtain ⟨rfl, rfl⟩ := Dinf.pi_inj.mp e
  exact ⟨A, F, dom, cod, rfl⟩

public theorem sigma_inv (h : ⊨[W] Dinf.sigma t₁ υ₁ ∼ Dinf.sigma t₂ υ₂ ∈[ℓ] τ) :
    ∃ A, ∃ F : A →ₚ PER D∞, (⊨[W] t₁ ∼ t₂ ∈[ℓ] A) ∧
      (∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → ⊨[W] υ₁ a₁ ∼ υ₂ a₂ ∈[ℓ] F a₁) ∧ τ = SigmaRel Dinf.fstNe Dinf.sndNe A F := by
  obtain ⟨_, _, A, F, e, dom, cod, rfl⟩ := DecodeAt.sigma_left h
  obtain ⟨rfl, rfl⟩ := Dinf.sigma_inj.mp e
  exact ⟨A, F, dom, cod, rfl⟩

public theorem not_lam (h : ⊨[W] Dinf.lam b ∼ t₂ ∈[ℓ] τ) : False := by
  generalize e : Dinf.lam b = t₁ at h
  cases h <;> simpa using congrArg Dinf.tagOf e

public theorem not_pair (h : ⊨[W] Dinf.pair a b ∼ t₂ ∈[ℓ] τ) : False := by
  generalize e : Dinf.pair a b = t₁ at h
  cases h <;> simpa using congrArg Dinf.tagOf e

end Decode

public theorem Universe.cumul (h : t₁ ~ t₂ ∈ₚ Universe W ℓ) (hle : ℓ ≤ ℓ') :
    t₁ ~ t₂ ∈ₚ Universe W ℓ' := by
  obtain ⟨τ, d⟩ := Universe.rel_iff.mp h
  exact Universe.rel_iff.mpr ⟨τ, d.cumul hle⟩

public theorem Universe.agree (h : World.Agree ℓ W W') : Universe W ℓ = Universe W' ℓ := by
  induction ℓ using Nat.strong_induction_on generalizing W W' with
  | _ ℓ ih =>
    have le : ∀ V V', World.Agree ℓ V V' → Universe V ℓ ≤ Universe V' ℓ := by
      intro V V' h _ _ r
      obtain ⟨τ, d⟩ := Universe.rel_iff.mp r
      refine Universe.rel_iff.mpr ⟨τ, d.transport (fun ℓ' lt _ => ?_) ?_⟩
      · exact ih ℓ' lt (h.mono lt.le)
      · exact (le_of_eq h).trans V'.upTo_le
    exact le_antisymm (le W W' h) (le W' W h.symm)

namespace Decode

public theorem agree (h : World.Agree ℓ W W') (d : ⊨[W] t₁ ∼ t₂ ∈[ℓ] τ) :
    ⊨[W'] t₁ ∼ t₂ ∈[ℓ] τ :=
  DecodeAt.transport d (fun _ lt _ => Universe.agree (h.mono lt.le))
    ((le_of_eq h).trans W'.upTo_le)

public theorem extend (hle : W ≤ W') (hag : ∀ ℓ' < ℓ, World.Agree ℓ' W W')
    (d : ⊨[W] t₁ ∼ t₂ ∈[ℓ] τ) : ⊨[W'] t₁ ∼ t₂ ∈[ℓ] τ :=
  DecodeAt.transport d (fun ℓ' lt _ => Universe.agree (hag ℓ' lt)) (W.upTo_le.trans hle)

end Decode

@[expose]
public def PER.Good (R : PER D∞) : Prop := Dinf.ne ~ Dinf.ne ∈ₚ R ∧ ∀ x y, x ~ y ∈ₚ R → x ≠ ⊥

@[expose]
public def World.Good (W : World) : Prop :=
  ∀ c l A F, W c = some ⟨l, A, F⟩ → ∀ i, i ~ i ∈ₚ A → (F i).Good

public theorem PER.Good.ne_bot_right (h : R.Good) (r : x ~ y ∈ₚ R) : y ≠ ⊥ :=
  h.2 y x (R.symm r)

public theorem DecodeAt.left_ne_bot (h : DecodeAt ℓ U W t₁ t₂ τ) : t₁ ≠ ⊥ := by
  cases h <;> simp

theorem DecodeAt.good {U : (ℓ' : Nat) → ℓ' < ℓ → PER D∞} (hW : W.Good) (hU : ∀ ℓ' lt, (U ℓ' lt).Good)
    (h : DecodeAt ℓ U W t₁ t₂ τ) :
    τ.Good := by
  induction h with
  | univ lt => exact hU _ lt
  | mu hentry _ index => exact hW _ _ _ _ hentry _ (PER.refl_left _ index)
  | @pi _ _ A _ _ F dom _ ihdom ihcod =>
    refine ⟨fun d d' r => ?_, fun f g h => ?_⟩
    · simpa using (ihcod d d' r).1
    · intro hf
      have := (ihcod _ _ ihdom.1).2 _ _ (h _ _ ihdom.1)
      simp [hf] at this
  | sigma _ _ ihdom ihcod =>
    refine ⟨⟨by simpa using ihdom.1, by simpa using (ihcod _ _ ihdom.1).1⟩, fun p q h => ?_⟩
    intro hp
    have := ihdom.2 _ _ h.1
    simp [hp] at this
  | id _ _ _ _ =>
    refine ⟨.inr ⟨rfl, rfl⟩, fun p q h => ?_⟩
    rcases h with ⟨rfl, -, -⟩ | ⟨rfl, -⟩ <;> simp
  | top =>
    refine ⟨⟨.inr rfl, .inr rfl⟩, fun p q h => ?_⟩
    rcases h.1 with ⟨rfl, -⟩ | rfl <;> simp
  | ne => exact ⟨⟨rfl, rfl⟩, fun p q ⟨hp, _⟩ => hp ▸ by simp⟩

public theorem Universe.good (W : World) (ℓ : Nat) : (Universe W ℓ).Good :=
  ⟨Universe.rel_iff.mpr ⟨_, Decode.ne⟩,
    fun _ _ h => (Universe.rel_iff.mp h).choose_spec.left_ne_bot⟩

public theorem Decode.good (hW : W.Good) (h : ⊨[W] t₁ ∼ t₂ ∈[ℓ] τ) : τ.Good :=
  DecodeAt.good hW (fun ℓ' _ => Universe.good W ℓ') h

public theorem Decode.ne_mem (hW : W.Good) (h : ⊨[W] t₁ ∼ t₂ ∈[ℓ] τ) : Dinf.ne ~ Dinf.ne ∈ₚ τ :=
  (h.good hW).1

public theorem Decode.ne_bot (hW : W.Good) (h : ⊨[W] t₁ ∼ t₂ ∈[ℓ] τ) (r : x ~ y ∈ₚ τ) :
    x ≠ ⊥ ∧ y ≠ ⊥ :=
  ⟨(h.good hW).2 x y r, (h.good hW).ne_bot_right r⟩

public theorem Decode.left_ne_bot (h : ⊨[W] t₁ ∼ t₂ ∈[ℓ] τ) : t₁ ≠ ⊥ ∧ t₂ ≠ ⊥ :=
  ⟨DecodeAt.left_ne_bot h, DecodeAt.left_ne_bot h.symm⟩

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

public theorem DecodeAt.seq_both (hx : x ≠ ⊥ ∧ x' ≠ ⊥) (h : DecodeAt ℓ U W y y' τ) :
    DecodeAt ℓ U W (x ⨾ y) (x' ⨾ y') τ := by
  rwa [Dinf.seq_of_ne_bot hx.1, Dinf.seq_of_ne_bot hx.2]

public theorem Decode.unseq_left (h : ⊨[W] x ⨾ y ∼ z ∈[ℓ] R) : ⊨[W] y ∼ z ∈[ℓ] R := by
  rwa [Dinf.seq_of_ne_bot (Dinf.seq_ne_bot h.left_ne_bot.1).1] at h

public theorem Decode.unseq_right (h : ⊨[W] z ∼ x ⨾ y ∈[ℓ] R) : ⊨[W] z ∼ y ∈[ℓ] R := by
  rwa [Dinf.seq_of_ne_bot (Dinf.seq_ne_bot h.left_ne_bot.2).1] at h

public theorem Decode.per_ne_bot (hW : W.Good) (r : x ~ y ∈ₚ Decode.per W t₁ t₂) : x ≠ ⊥ := by
  obtain ⟨_, _, d, r⟩ := r
  exact (d.ne_bot hW r).1

public theorem Decode.meet (hb : BddAbove ({W₁, W₂} : Set World))
    (hag : ∀ ℓ' < ℓ, World.Agree ℓ' W₁ W₂)
    (h₁ : ⊨[W₁] t₁ ∼ t₂ ∈[ℓ] τ) (h₂ : ⊨[W₂] t₁ ∼ t₂ ∈[ℓ] τ') : ⊨[W₁ ⊓ W₂] t₁ ∼ t₂ ∈[ℓ] τ := by
  induction h₁ generalizing τ' with
  | univ lt =>
    rw [← Universe.agree ((hag _ lt).inf.trans (hag _ lt).symm)]
    exact DecodeAt.univ lt
  | mu hentry level index =>
    obtain ⟨_, _, _, _, entry₂, -, -, -, -⟩ := DecodeAt.mu_left h₂
    obtain ⟨V, hV⟩ := hb
    have e₁ := hV (Set.mem_insert _ _) _ _ hentry
    have e₂ := hV (Set.mem_insert_of_mem _ rfl) _ _ entry₂
    cases e₁.symm.trans e₂
    exact DecodeAt.mu (by simp [World.inf_apply, hentry, entry₂]) level index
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
  | ne => exact DecodeAt.ne

public theorem Decode.meet_eq (hb : BddAbove ({W₁, W₂} : Set World))
    (hag : ∀ ℓ' < ℓ, World.Agree ℓ' W₁ W₂) (h₁ : ⊨[W₁] t₁ ∼ t₂ ∈[ℓ] τ)
    (h₂ : ⊨[W₂] t₁ ∼ t₂ ∈[ℓ] τ') : τ = τ' :=
  Decode.left_eq (Decode.extend inf_le_right (fun ℓ' lt => (hag ℓ' lt).inf) (Decode.meet hb hag h₁ h₂)) h₂


end Normalization
