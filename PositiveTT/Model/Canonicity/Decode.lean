module

public import PositiveTT.Model.Canonicity.Candidates
import PositiveTT.Typing.TypingProperties

namespace Canonicity

open Canonicity

public structure World.Entry (s : Nat) where
  idx : PER (Tm s 0)
  fam : idx →ₚ PER (Tm s 0)

@[expose]
public def World (s : Nat) := Fin s → Option (World.Entry s)

@[expose]
public def World.Agree (Δ : Sig s) (ℓ : Nat) (W W' : World s) : Prop :=
  ∀ c, Δ[c].level ≤ ℓ → W c = W' c

public theorem World.Agree.symm (h : World.Agree Δ ℓ W W') : World.Agree Δ ℓ W' W :=
  fun c hc => (h c hc).symm

public theorem World.Agree.mono (h : World.Agree Δ ℓ W W') (hl : ℓ' ≤ ℓ) : World.Agree Δ ℓ' W W' :=
  fun c hc => h c (hc.trans hl)

public structure Heads (Δ : Sig s) (ℓ : Nat) (T₁ T₂ H₁ H₂ : Tm s 0) : Prop where
  left : Δ ⊢ T₁ ⇘ H₁ ∶ 𝓤 ℓ
  right : Δ ⊢ T₂ ⇘ H₂ ∶ 𝓤 ℓ
  eq : Δ ∣ ∅ ⊢ H₁ ≡ H₂ ∶ 𝓤 ℓ

public theorem Heads.rfl (h : Δ ∣ ∅ ⊢ H₁ ≡ H₂ ∶ 𝓤 ℓ) : Heads Δ ℓ H₁ H₂ H₁ H₂ :=
  ⟨.rfl h.wf_left, .rfl h.wf_right, h⟩

public theorem Heads.symm (h : Heads Δ ℓ T₁ T₂ H₁ H₂) : Heads Δ ℓ T₂ T₁ H₂ H₁ :=
  ⟨h.right, h.left, h.eq.symm⟩

public theorem Heads.trans (h : Heads Δ ℓ T₁ T₂ H₁ H₂) (h' : Heads Δ ℓ T₂ T₃ H₂ H₃) :
    Heads Δ ℓ T₁ T₃ H₁ H₃ :=
  ⟨h.left, h'.right, h.eq.trans h'.eq⟩

public theorem Heads.cumul (h : Heads Δ ℓ T₁ T₂ H₁ H₂) (hl : ℓ ≤ ℓ') : Heads Δ ℓ' T₁ T₂ H₁ H₂ :=
  ⟨h.left.cumul hl, h.right.cumul hl, h.eq.cumul hl⟩

public theorem Heads.expand (hT : Δ ⊢ T ⇘ T₁ ∶ 𝓤 ℓ) (h : Heads Δ ℓ T₁ T₂ H₁ H₂) :
    Heads Δ ℓ T T₂ H₁ H₂ :=
  ⟨hT.trans h.left, h.right, h.eq⟩

public theorem Heads.reduce (hT : Δ ⊢ T₁ ⇘ T ∶ 𝓤 ℓ) (h : Heads Δ ℓ T₁ T₂ H₁ H₂) (i : H₁.IsIntro) :
    Heads Δ ℓ T T₂ H₁ H₂ :=
  ⟨h.left.confluent hT i, h.right, h.eq⟩

public theorem Heads.escape (h : Heads Δ ℓ T₁ T₂ H₁ H₂) : Δ ∣ ∅ ⊢ T₁ ≡ T₂ ∶ 𝓤 ℓ :=
  h.left.2.trans (h.eq.trans h.right.2.symm)

public inductive DecodeAt (Δ : Sig s) (ℓ : Nat) (U : (ℓ' : Nat) → ℓ' < ℓ → PER (Tm s 0))
    (W : World s) : Tm s 0 → Tm s 0 → PER (Tm s 0) → Prop where
  | univ (h : Heads Δ ℓ T₁ T₂ (𝓤 ℓ') (𝓤 ℓ')) (lt : ℓ' < ℓ) : DecodeAt Δ ℓ U W T₁ T₂ (U ℓ' lt)
  | top (h : Heads Δ ℓ T₁ T₂ ⊤̶ ⊤̶) : DecodeAt Δ ℓ U W T₁ T₂ (ValRel Δ ⊤̶ (Single ⋆ True))
  | pi (h : Heads Δ ℓ T₁ T₂ (Π̶ τ₁ υ₁) (Π̶ τ₂ υ₂)) (dom : DecodeAt Δ ℓ U W τ₁ τ₂ A)
      (cod : ∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → DecodeAt Δ ℓ U W (υ₁ [/ a₁ ]) (υ₂ [/ a₂ ]) (F a₁)) :
      DecodeAt Δ ℓ U W T₁ T₂ (PiRel Δ (Π̶ τ₁ υ₁) A F)
  | sigma (h : Heads Δ ℓ T₁ T₂ (Σ̶ τ₁ υ₁) (Σ̶ τ₂ υ₂)) (dom : DecodeAt Δ ℓ U W τ₁ τ₂ A)
      (cod : ∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → DecodeAt Δ ℓ U W (υ₁ [/ a₁ ]) (υ₂ [/ a₂ ]) (F a₁)) :
      DecodeAt Δ ℓ U W T₁ T₂ (SigmaRel Δ (Σ̶ τ₁ υ₁) A F)
  | id (h : Heads Δ ℓ T₁ T₂ (Id τ₁ a₁ b₁) (Id τ₂ a₂ b₂)) (ty : DecodeAt Δ ℓ U W τ₁ τ₂ A)
      (lhs : a₁ ~ a₂ ∈ₚ A) (rhs : b₁ ~ b₂ ∈ₚ A) :
      DecodeAt Δ ℓ U W T₁ T₂ (ValRel Δ (Id τ₁ a₁ b₁) (Single refl (a₁ ~ b₁ ∈ₚ A)))
  | mu (h : Heads Δ ℓ T₁ T₂ (μ c i₁) (μ c i₂)) (entry : W c = some ⟨A, X⟩)
      (level : Δ[c].level ≤ ℓ) (index : i₁ ~ i₂ ∈ₚ A) :
      DecodeAt Δ ℓ U W T₁ T₂ (ValRel Δ (μ c i₁) (X i₁))

public theorem DecodeAt.univ_left (h : DecodeAt Δ ℓ U W T₁ T₂ R) (r : Δ ⊢ T₁ ⟶ₕ* 𝓤 ℓ') :
    ∃ lt, Heads Δ ℓ T₁ T₂ (𝓤 ℓ') (𝓤 ℓ') ∧ R = U ℓ' lt := by
  cases h with
  | univ h lt => cases r.intro_unique h.left.1 (.univ _) (.univ _); exact ⟨lt, h, rfl⟩
  | _ h => cases r.intro_unique h.left.1 (.univ _) (by constructor)

public theorem DecodeAt.top_left (h : DecodeAt Δ ℓ U W T₁ T₂ R) (r : Δ ⊢ T₁ ⟶ₕ* ⊤̶) :
    Heads Δ ℓ T₁ T₂ ⊤̶ ⊤̶ ∧ R = ValRel Δ ⊤̶ (Single ⋆ True) := by
  cases h with
  | top h => exact ⟨h, rfl⟩
  | _ h => cases r.intro_unique h.left.1 .top (by constructor)

public theorem DecodeAt.pi_left (h : DecodeAt Δ ℓ U W T₁ T₂ R) (r : Δ ⊢ T₁ ⟶ₕ* Π̶ τ₁ υ₁) :
    ∃ τ₂ υ₂ A, ∃ F : A →ₚ PER (Tm _ 0), Heads Δ ℓ T₁ T₂ (Π̶ τ₁ υ₁) (Π̶ τ₂ υ₂) ∧
      DecodeAt Δ ℓ U W τ₁ τ₂ A ∧
      (∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → DecodeAt Δ ℓ U W (υ₁ [/ a₁ ]) (υ₂ [/ a₂ ]) (F a₁)) ∧
      R = PiRel Δ (Π̶ τ₁ υ₁) A F := by
  cases h with
  | pi h dom cod =>
    cases r.intro_unique h.left.1 (.pi _ _) (.pi _ _)
    exact ⟨_, _, _, _, h, dom, cod, rfl⟩
  | _ h => cases r.intro_unique h.left.1 (.pi _ _) (by constructor)

public theorem DecodeAt.sigma_left (h : DecodeAt Δ ℓ U W T₁ T₂ R) (r : Δ ⊢ T₁ ⟶ₕ* Σ̶ τ₁ υ₁) :
    ∃ τ₂ υ₂ A, ∃ F : A →ₚ PER (Tm _ 0), Heads Δ ℓ T₁ T₂ (Σ̶ τ₁ υ₁) (Σ̶ τ₂ υ₂) ∧
      DecodeAt Δ ℓ U W τ₁ τ₂ A ∧
      (∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → DecodeAt Δ ℓ U W (υ₁ [/ a₁ ]) (υ₂ [/ a₂ ]) (F a₁)) ∧
      R = SigmaRel Δ (Σ̶ τ₁ υ₁) A F := by
  cases h with
  | sigma h dom cod =>
    cases r.intro_unique h.left.1 (.sigma _ _) (.sigma _ _)
    exact ⟨_, _, _, _, h, dom, cod, rfl⟩
  | _ h => cases r.intro_unique h.left.1 (.sigma _ _) (by constructor)

public theorem DecodeAt.id_left (h : DecodeAt Δ ℓ U W T₁ T₂ R) (r : Δ ⊢ T₁ ⟶ₕ* Id τ₁ a₁ b₁) :
    ∃ τ₂ a₂ b₂ A, Heads Δ ℓ T₁ T₂ (Id τ₁ a₁ b₁) (Id τ₂ a₂ b₂) ∧ DecodeAt Δ ℓ U W τ₁ τ₂ A ∧
      a₁ ~ a₂ ∈ₚ A ∧ b₁ ~ b₂ ∈ₚ A ∧ R = ValRel Δ (Id τ₁ a₁ b₁) (Single refl (a₁ ~ b₁ ∈ₚ A)) := by
  cases h with
  | id h ty lhs rhs =>
    cases r.intro_unique h.left.1 (.id _ _ _) (.id _ _ _)
    exact ⟨_, _, _, _, h, ty, lhs, rhs, rfl⟩
  | _ h => cases r.intro_unique h.left.1 (.id _ _ _) (by constructor)

public theorem DecodeAt.mu_left (h : DecodeAt Δ ℓ U W T₁ T₂ R) (r : Δ ⊢ T₁ ⟶ₕ* μ c i₁) :
    ∃ i₂ A, ∃ X : A →ₚ PER (Tm _ 0), Heads Δ ℓ T₁ T₂ (μ c i₁) (μ c i₂) ∧ W c = some ⟨A, X⟩ ∧
      Δ[c].level ≤ ℓ ∧ i₁ ~ i₂ ∈ₚ A ∧ R = ValRel Δ (μ c i₁) (X i₁) := by
  cases h with
  | mu h entry level index =>
    cases r.intro_unique h.left.1 (.mu _ _) (.mu _ _)
    exact ⟨_, _, _, h, entry, level, index, rfl⟩
  | _ h => cases r.intro_unique h.left.1 (.mu _ _) (by constructor)

public theorem DecodeAt.escape (h : DecodeAt Δ ℓ U W T₁ T₂ R) : Δ ∣ ∅ ⊢ T₁ ≡ T₂ ∶ 𝓤 ℓ := by
  cases h <;> exact Heads.escape ‹_›

public theorem DecodeAt.expand (hT : Δ ⊢ T ⇘ T₁ ∶ 𝓤 ℓ) (h : DecodeAt Δ ℓ U W T₁ T₂ R) :
    DecodeAt Δ ℓ U W T T₂ R := by
  cases h with
  | univ h lt => exact .univ (h.expand hT) lt
  | top h => exact .top (h.expand hT)
  | pi h dom cod => exact .pi (h.expand hT) dom cod
  | sigma h dom cod => exact .sigma (h.expand hT) dom cod
  | id h ty lhs rhs => exact .id (h.expand hT) ty lhs rhs
  | mu h entry level index => exact .mu (h.expand hT) entry level index

public theorem DecodeAt.reduce (hT : Δ ⊢ T₁ ⇘ T ∶ 𝓤 ℓ) (h : DecodeAt Δ ℓ U W T₁ T₂ R) :
    DecodeAt Δ ℓ U W T T₂ R := by
  cases h with
  | univ h lt => exact .univ (h.reduce hT (.univ _)) lt
  | top h => exact .top (h.reduce hT .top)
  | pi h dom cod => exact .pi (h.reduce hT (.pi _ _)) dom cod
  | sigma h dom cod => exact .sigma (h.reduce hT (.sigma _ _)) dom cod
  | id h ty lhs rhs => exact .id (h.reduce hT (.id _ _ _)) ty lhs rhs
  | mu h entry level index => exact .mu (h.reduce hT (.mu _ _)) entry level index

theorem DecodeAt.left_eq (h : DecodeAt Δ ℓ U W T₁ T₂ R) :
    ∀ {T₃ R'}, DecodeAt Δ ℓ U W T₁ T₃ R' → R = R' := by
  induction h with
  | univ h lt => exact fun h' => have ⟨_, _, e⟩ := h'.univ_left h.left.1; e.symm
  | top h => exact fun h' => (h'.top_left h.left.1).2.symm
  | pi h _ _ ihdom ihcod =>
    intro _ _ h'
    obtain ⟨_, _, _, _, h', dom', cod', rfl⟩ := h'.pi_left h.left.1
    obtain rfl := ihdom dom'
    exact PiRel.congr h.eq.wf_left fun a b r => ihcod a b r (cod' a b r)
  | sigma h _ _ ihdom ihcod =>
    intro _ _ h'
    obtain ⟨_, _, _, _, h', dom', cod', rfl⟩ := h'.sigma_left h.left.1
    obtain rfl := ihdom dom'
    exact SigmaRel.congr h.eq.wf_left fun a b r => ihcod a b r (cod' a b r)
  | id h _ _ _ ih =>
    intro _ _ h'
    obtain ⟨_, _, _, _, _, ty', -, -, rfl⟩ := h'.id_left h.left.1
    rw [ih ty']
  | mu h entry =>
    intro _ _ h'
    obtain ⟨_, _, _, _, entry', -, -, rfl⟩ := h'.mu_left h.left.1
    cases entry.symm.trans entry'
    rfl

public theorem DecodeAt.symm (h : DecodeAt Δ ℓ U W T₁ T₂ R) : DecodeAt Δ ℓ U W T₂ T₁ R := by
  induction h with
  | univ h lt => exact .univ h.symm lt
  | top h => exact .top h.symm
  | @pi _ _ _ _ _ _ A F h _ _ ihdom ihcod =>
    rw [PiRel.congr (F' := F) h.eq fun _ _ _ => rfl]
    exact .pi h.symm ihdom fun a b r => F.congr r ▸ ihcod b a (A.symm r)
  | @sigma _ _ _ _ _ _ A F h _ _ ihdom ihcod =>
    rw [SigmaRel.congr (F' := F) h.eq fun _ _ _ => rfl]
    exact .sigma h.symm ihdom fun a b r => F.congr r ▸ ihcod b a (A.symm r)
  | @id _ _ _ a₁ b₁ _ a₂ b₂ A h _ lhs rhs ih =>
    have e : (a₁ ~ b₁ ∈ₚ A) = (a₂ ~ b₂ ∈ₚ A) := propext
      ⟨fun r => A.trans (A.symm lhs) (A.trans r rhs), fun r => A.trans lhs (A.trans r (A.symm rhs))⟩
    rw [ValRel.congr h.eq, e]
    exact .id h.symm ih (A.symm lhs) (A.symm rhs)
  | @mu _ _ _ _ _ A X h entry level index =>
    rw [ValRel.congr h.eq, X.congr index]
    exact .mu h.symm entry level (A.symm index)

public theorem DecodeAt.trans (h₁ : DecodeAt Δ ℓ U W T₁ T₂ R) (h₂ : DecodeAt Δ ℓ U W T₂ T₃ R') :
    DecodeAt Δ ℓ U W T₁ T₃ R := by
  induction h₁ generalizing T₃ R' with
  | univ h lt =>
    obtain ⟨_, h', -⟩ := h₂.univ_left h.right.1
    exact .univ (h.trans h') lt
  | top h => exact .top (h.trans (h₂.top_left h.right.1).1)
  | @pi _ _ _ _ _ _ A _ h dom _ ihdom ihcod =>
    obtain ⟨_, _, _, _, h', dom', cod', -⟩ := h₂.pi_left h.right.1
    obtain rfl := dom.symm.left_eq dom'
    exact .pi (h.trans h') (ihdom dom') fun a b r => ihcod a b r (cod' b b (A.refl_right r))
  | @sigma _ _ _ _ _ _ A _ h dom _ ihdom ihcod =>
    obtain ⟨_, _, _, _, h', dom', cod', -⟩ := h₂.sigma_left h.right.1
    obtain rfl := dom.symm.left_eq dom'
    exact .sigma (h.trans h') (ihdom dom') fun a b r => ihcod a b r (cod' b b (A.refl_right r))
  | @id _ _ _ _ _ _ _ _ A h ty lhs rhs ih =>
    obtain ⟨_, _, _, _, h', ty', lhs', rhs', -⟩ := h₂.id_left h.right.1
    obtain rfl := ty.symm.left_eq ty'
    exact .id (h.trans h') (ih ty') (A.trans lhs lhs') (A.trans rhs rhs')
  | @mu _ _ _ _ _ A _ h entry level index =>
    obtain ⟨_, _, _, h', entry', -, index', -⟩ := h₂.mu_left h.right.1
    cases entry.symm.trans entry'
    exact .mu (h.trans h') entry level (A.trans index index')

theorem DecodeAt.saturated (h : DecodeAt Δ ℓ U W T₁ T₂ R)
    (hU : ∀ ℓ' lt, Saturated Δ (𝓤 ℓ') (U ℓ' lt)) : Saturated Δ T₁ R := by
  induction h with
  | univ h lt => exact (hU _ lt).conv h.left.2.symm
  | top h => exact ValRel.saturated.conv h.left.2.symm
  | pi h _ _ ihdom ihcod => exact (PiRel.saturated ihdom ihcod).conv h.left.2.symm
  | sigma h _ _ ihdom ihcod => exact (SigmaRel.saturated ihdom ihcod).conv h.left.2.symm
  | id h => exact ValRel.saturated.conv h.left.2.symm
  | mu h => exact ValRel.saturated.conv h.left.2.symm

theorem DecodeAt.transport {Δ : Sig s} (h : DecodeAt Δ ℓ U W T₁ T₂ R) (hl : ℓ ≤ ℓ')
    (hU : ∀ ℓ'' lt lt', U ℓ'' lt = U' ℓ'' lt')
    (hW : ∀ c e, Δ[c].level ≤ ℓ → W c = some e → W' c = some e) : DecodeAt Δ ℓ' U' W' T₁ T₂ R := by
  induction h with
  | univ h lt => exact hU _ lt (lt.trans_le hl) ▸ .univ (h.cumul hl) _
  | top h => exact .top (h.cumul hl)
  | pi h _ _ ihdom ihcod => exact .pi (h.cumul hl) ihdom ihcod
  | sigma h _ _ ihdom ihcod => exact .sigma (h.cumul hl) ihdom ihcod
  | id h _ lhs rhs ih => exact .id (h.cumul hl) ih lhs rhs
  | mu h entry level index => exact .mu (h.cumul hl) (hW _ _ level entry) (level.trans hl) index

@[expose]
public def Universe (Δ : Sig s) (W : World s) (ℓ : Nat) : PER (Tm s 0) where
  rel T₁ T₂ := ∃ R, DecodeAt Δ ℓ (fun ℓ' _ => Universe Δ W ℓ') W T₁ T₂ R
  sym := ⟨fun _ _ h => ⟨_, h.choose_spec.symm⟩⟩
  tra := ⟨fun _ _ _ h₁ h₂ => ⟨_, h₁.choose_spec.trans h₂.choose_spec⟩⟩

@[expose]
public def Decode (Δ : Sig s) (W : World s) (ℓ : Nat) (T₁ T₂ : Tm s 0) (R : PER (Tm s 0)) : Prop :=
  DecodeAt Δ ℓ (fun ℓ' _ => Universe Δ W ℓ') W T₁ T₂ R

scoped notation:40 Δ:41 " ⊨[" W "] " T₁:51 " ∼ " T₂:51 " ∈[" ℓ "] " R:41 => Decode Δ W ℓ T₁ T₂ R

public theorem Universe.iff : T₁ ~ T₂ ∈ₚ Universe Δ W ℓ ↔ ∃ R, Δ ⊨[W] T₁ ∼ T₂ ∈[ℓ] R := by
  rw [Universe]
  rfl

public theorem Universe.saturated : Saturated Δ (𝓤 ℓ) (Universe Δ W ℓ) where
  escape r := have ⟨_, d⟩ := Universe.iff.mp r; DecodeAt.escape d
  expand hx r := have ⟨_, d⟩ := Universe.iff.mp r; Universe.iff.mpr ⟨_, DecodeAt.expand hx d⟩
  reduce hx r := have ⟨_, d⟩ := Universe.iff.mp r; Universe.iff.mpr ⟨_, DecodeAt.reduce hx d⟩

public theorem Decode.escape (d : Δ ⊨[W] T₁ ∼ T₂ ∈[ℓ] R) : Δ ∣ ∅ ⊢ T₁ ≡ T₂ ∶ 𝓤 ℓ :=
  DecodeAt.escape d

public theorem Decode.saturated (d : Δ ⊨[W] T₁ ∼ T₂ ∈[ℓ] R) : Saturated Δ T₁ R :=
  DecodeAt.saturated d fun _ _ => Universe.saturated

public theorem Decode.expand (hT : Δ ⊢ T ⇘ T₁ ∶ 𝓤 ℓ) (d : Δ ⊨[W] T₁ ∼ T₂ ∈[ℓ] R) :
    Δ ⊨[W] T ∼ T₂ ∈[ℓ] R :=
  DecodeAt.expand hT d

public theorem Decode.cumul (d : Δ ⊨[W] T₁ ∼ T₂ ∈[ℓ] R) (hl : ℓ ≤ ℓ') : Δ ⊨[W] T₁ ∼ T₂ ∈[ℓ'] R :=
  DecodeAt.transport d hl (fun _ _ _ => rfl) fun _ _ _ h => h

public theorem Universe.cumul (r : T₁ ~ T₂ ∈ₚ Universe Δ W ℓ) (hl : ℓ ≤ ℓ') :
    T₁ ~ T₂ ∈ₚ Universe Δ W ℓ' :=
  Universe.iff.mpr ((Universe.iff.mp r).imp fun _ d => d.cumul hl)

public theorem Decode.symm (d : Δ ⊨[W] T₁ ∼ T₂ ∈[ℓ] R) : Δ ⊨[W] T₂ ∼ T₁ ∈[ℓ] R :=
  DecodeAt.symm d

public theorem Decode.expand₂ (h₁ : Δ ⊢ T₁ ⇘ T₁' ∶ 𝓤 ℓ) (h₂ : Δ ⊢ T₂ ⇘ T₂' ∶ 𝓤 ℓ)
    (d : Δ ⊨[W] T₁' ∼ T₂' ∈[ℓ] R) : Δ ⊨[W] T₁ ∼ T₂ ∈[ℓ] R :=
  Decode.expand h₁ (Decode.symm (Decode.expand h₂ (Decode.symm d)))

public theorem Decode.left_eq (d : Δ ⊨[W] T₁ ∼ T₂ ∈[ℓ] R) (d' : Δ ⊨[W] T₁ ∼ T₃ ∈[ℓ'] R') :
    R = R' :=
  DecodeAt.left_eq (d.cumul (le_max_left ℓ ℓ')) (d'.cumul (le_max_right ℓ ℓ'))

public theorem Decode.right_eq (d : Δ ⊨[W] T₁ ∼ T₃ ∈[ℓ] R) (d' : Δ ⊨[W] T₂ ∼ T₃ ∈[ℓ'] R') :
    R = R' :=
  Decode.left_eq d.symm d'.symm

public theorem Decode.mid_eq (d : Δ ⊨[W] T₁ ∼ T₂ ∈[ℓ] R) (d' : Δ ⊨[W] T₂ ∼ T₃ ∈[ℓ'] R') :
    R = R' :=
  Decode.left_eq d.symm d'

public theorem Decode.trans (d : Δ ⊨[W] T₁ ∼ T₂ ∈[ℓ] R) (d' : Δ ⊨[W] T₂ ∼ T₃ ∈[ℓ] R') :
    Δ ⊨[W] T₁ ∼ T₃ ∈[ℓ] R :=
  DecodeAt.trans d d'

public theorem Universe.agree (h : World.Agree Δ ℓ W W') : Universe Δ W ℓ = Universe Δ W' ℓ := by
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    ext T₁ T₂
    simp [Universe.iff]
    exact exists_congr fun R =>
      ⟨fun d => DecodeAt.transport d le_rfl (fun ℓ' lt _ => ih ℓ' lt (h.mono lt.le))
        fun c _ hc e => h c hc ▸ e,
      fun d => DecodeAt.transport d le_rfl (fun ℓ' lt _ => (ih ℓ' lt (h.mono lt.le)).symm)
        fun c _ hc e => h c hc ▸ e⟩

public theorem Decode.extend (hle : ∀ c e, W c = some e → W' c = some e)
    (h : ∀ ℓ' < ℓ, World.Agree Δ ℓ' W W') (d : Δ ⊨[W] T₁ ∼ T₂ ∈[ℓ] R) : Δ ⊨[W'] T₁ ∼ T₂ ∈[ℓ] R :=
  DecodeAt.transport d le_rfl (fun ℓ' lt _ => Universe.agree (h ℓ' lt)) fun c e _ => hle c e

public theorem Decode.agree (h : World.Agree Δ ℓ W W') (d : Δ ⊨[W] T₁ ∼ T₂ ∈[ℓ] R) :
    Δ ⊨[W'] T₁ ∼ T₂ ∈[ℓ] R :=
  DecodeAt.transport d le_rfl (fun _ lt _ => Universe.agree (h.mono lt.le))
    fun c _ hc e => h c hc ▸ e

public theorem Decode.univ (Δ : Sig s) (W : World s) (ℓ : Nat) :
    Δ ⊨[W] 𝓤 ℓ ∼ 𝓤 ℓ ∈[ℓ + 1] Universe Δ W ℓ :=
  DecodeAt.univ (.rfl .u) (Nat.lt_succ_self ℓ)

public theorem Decode.top (Δ : Sig s) (W : World s) :
    Δ ⊨[W] ⊤̶ ∼ ⊤̶ ∈[0] ValRel Δ ⊤̶ (Single ⋆ True) :=
  DecodeAt.top (.rfl .top)

public theorem Decode.mu (entry : W c = some ⟨A, X⟩) (h : Δ ∣ ∅ ⊢ i₁ ≡ i₂ ∶ Δ[c].indexTy)
    (r : i₁ ~ i₂ ∈ₚ A) : Δ ⊨[W] μ c i₁ ∼ μ c i₂ ∈[Δ[c].level] ValRel Δ (μ c i₁) (X i₁) :=
  DecodeAt.mu (.rfl (.mu h)) entry le_rfl r

public theorem Decode.id (d : Δ ⊨[W] τ₁ ∼ τ₂ ∈[ℓ] A) (ra : a₁ ~ a₂ ∈ₚ A) (rb : b₁ ~ b₂ ∈ₚ A) :
    Δ ⊨[W] Id τ₁ a₁ b₁ ∼ Id τ₂ a₂ b₂ ∈[ℓ] ValRel Δ (Id τ₁ a₁ b₁) (Single refl (a₁ ~ b₁ ∈ₚ A)) :=
  DecodeAt.id (.rfl (.id d.escape (d.saturated.escape ra) (d.saturated.escape rb))) d ra rb

public theorem Decode.univ_eq (d : Δ ⊨[W] 𝓤 ℓ' ∼ T ∈[ℓ] R) : R = Universe Δ W ℓ' :=
  Decode.left_eq d (Decode.univ Δ W ℓ')

public theorem Decode.pi_left (d : Δ ⊨[W] Π̶ τ₁ υ₁ ∼ T ∈[ℓ] R) :
    ∃ τ₂ υ₂ A, ∃ F : A →ₚ PER (Tm _ 0), (Δ ⊨[W] τ₁ ∼ τ₂ ∈[ℓ] A) ∧
      (∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → Δ ⊨[W] υ₁ [/ a₁ ] ∼ υ₂ [/ a₂ ] ∈[ℓ] F a₁) ∧
      Heads Δ ℓ (Π̶ τ₁ υ₁) T (Π̶ τ₁ υ₁) (Π̶ τ₂ υ₂) ∧ R = PiRel Δ (Π̶ τ₁ υ₁) A F :=
  have ⟨τ₂, υ₂, A, F, h, dom, cod, e⟩ := DecodeAt.pi_left d .refl
  ⟨τ₂, υ₂, A, F, dom, cod, h, e⟩

public theorem Decode.sigma_left (d : Δ ⊨[W] Σ̶ τ₁ υ₁ ∼ T ∈[ℓ] R) :
    ∃ τ₂ υ₂ A, ∃ F : A →ₚ PER (Tm _ 0), (Δ ⊨[W] τ₁ ∼ τ₂ ∈[ℓ] A) ∧
      (∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → Δ ⊨[W] υ₁ [/ a₁ ] ∼ υ₂ [/ a₂ ] ∈[ℓ] F a₁) ∧
      Heads Δ ℓ (Σ̶ τ₁ υ₁) T (Σ̶ τ₁ υ₁) (Σ̶ τ₂ υ₂) ∧ R = SigmaRel Δ (Σ̶ τ₁ υ₁) A F :=
  have ⟨τ₂, υ₂, A, F, h, dom, cod, e⟩ := DecodeAt.sigma_left d .refl
  ⟨τ₂, υ₂, A, F, dom, cod, h, e⟩

public theorem Decode.pi_inv (d : Δ ⊨[W] Π̶ τ₁ υ₁ ∼ Π̶ τ₂ υ₂ ∈[ℓ] R) :
    ∃ A, ∃ F : A →ₚ PER (Tm _ 0), (Δ ⊨[W] τ₁ ∼ τ₂ ∈[ℓ] A) ∧
      (∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → Δ ⊨[W] υ₁ [/ a₁ ] ∼ υ₂ [/ a₂ ] ∈[ℓ] F a₁) ∧
      R = PiRel Δ (Π̶ τ₁ υ₁) A F := by
  obtain ⟨_, _, A, F, dom, cod, h, e⟩ := d.pi_left
  cases h.right.1.intro_unique .refl (.pi _ _) (.pi _ _)
  exact ⟨A, F, dom, cod, e⟩

public theorem Decode.sigma_inv (d : Δ ⊨[W] Σ̶ τ₁ υ₁ ∼ Σ̶ τ₂ υ₂ ∈[ℓ] R) :
    ∃ A, ∃ F : A →ₚ PER (Tm _ 0), (Δ ⊨[W] τ₁ ∼ τ₂ ∈[ℓ] A) ∧
      (∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → Δ ⊨[W] υ₁ [/ a₁ ] ∼ υ₂ [/ a₂ ] ∈[ℓ] F a₁) ∧
      R = SigmaRel Δ (Σ̶ τ₁ υ₁) A F := by
  obtain ⟨_, _, A, F, dom, cod, h, e⟩ := d.sigma_left
  cases h.right.1.intro_unique .refl (.sigma _ _) (.sigma _ _)
  exact ⟨A, F, dom, cod, e⟩

public theorem Decode.id_inv (d : Δ ⊨[W] Id τ₁ a₁ b₁ ∼ Id τ₂ a₂ b₂ ∈[ℓ] R) :
    ∃ A, (Δ ⊨[W] τ₁ ∼ τ₂ ∈[ℓ] A) ∧ a₁ ~ a₂ ∈ₚ A ∧ b₁ ~ b₂ ∈ₚ A ∧
      R = ValRel Δ (Id τ₁ a₁ b₁) (Single refl (a₁ ~ b₁ ∈ₚ A)) := by
  obtain ⟨_, _, _, A, h, ty, lhs, rhs, e⟩ := DecodeAt.id_left d .refl
  cases HeadSteps.intro_unique h.right.1 .refl (.id _ _ _) (.id _ _ _)
  exact ⟨A, ty, lhs, rhs, e⟩

public theorem Decode.mu_inv (d : Δ ⊨[W] μ c i₁ ∼ μ c i₂ ∈[ℓ] R) :
    ∃ A, ∃ X : A →ₚ PER (Tm _ 0), W c = some ⟨A, X⟩ ∧ i₁ ~ i₂ ∈ₚ A ∧
      R = ValRel Δ (μ c i₁) (X i₁) := by
  obtain ⟨_, A, X, h, entry, -, index, e⟩ := DecodeAt.mu_left d .refl
  cases HeadSteps.intro_unique h.right.1 .refl (.mu _ _) (.mu _ _)
  exact ⟨A, X, entry, index, e⟩

end Canonicity
