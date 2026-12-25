module

public import PositiveTT.Model.WeakHeadNormalization.Candidates
import PositiveTT.Typing.TypingProperties

namespace WeakHeadNormalization

open WeakHeadNormalization

public structure World.Entry (s m : Nat) where
  idx : PER (Tm s m)
  fam : idx →ₚ PER (Tm s m)

@[expose]
public def World (_ : Ctx s m) := Fin s → Option (World.Entry s m)

@[expose]
public def World.Agree (Δ : Sig s) {Ψ : Ctx s m} (ℓ : Nat) (W W' : World Ψ) : Prop :=
  ∀ c, Δ[c].level ≤ ℓ → W c = W' c

public theorem World.Agree.symm (h : World.Agree Δ ℓ W W') : World.Agree Δ ℓ W' W :=
  fun c hc => (h c hc).symm

public theorem World.Agree.mono (h : World.Agree Δ ℓ W W') (hl : ℓ' ≤ ℓ) : World.Agree Δ ℓ' W W' :=
  fun c hc => h c (hc.trans hl)

public structure Heads (Δ : Sig s) (Ψ : Ctx s m) (ℓ : Nat) (T₁ T₂ H₁ H₂ : Tm s m) : Prop where
  left : Δ ∣ Ψ ⊢ T₁ ⇘ H₁ ∶ 𝓤 ℓ
  right : Δ ∣ Ψ ⊢ T₂ ⇘ H₂ ∶ 𝓤 ℓ
  eq : Δ ∣ Ψ ⊢ H₁ ≡ H₂ ∶ 𝓤 ℓ

public theorem Heads.rfl (h : Δ ∣ Ψ ⊢ H₁ ≡ H₂ ∶ 𝓤 ℓ) : Heads Δ Ψ ℓ H₁ H₂ H₁ H₂ :=
  ⟨.rfl h.wf_left, .rfl h.wf_right, h⟩

public theorem Heads.symm (h : Heads Δ Ψ ℓ T₁ T₂ H₁ H₂) : Heads Δ Ψ ℓ T₂ T₁ H₂ H₁ :=
  ⟨h.right, h.left, h.eq.symm⟩

public theorem Heads.trans (h : Heads Δ Ψ ℓ T₁ T₂ H₁ H₂) (h' : Heads Δ Ψ ℓ T₂ T₃ H₂ H₃) :
    Heads Δ Ψ ℓ T₁ T₃ H₁ H₃ :=
  ⟨h.left, h'.right, h.eq.trans h'.eq⟩

public theorem Heads.cumul (h : Heads Δ Ψ ℓ T₁ T₂ H₁ H₂) (hl : ℓ ≤ ℓ') : Heads Δ Ψ ℓ' T₁ T₂ H₁ H₂ :=
  ⟨h.left.cumul hl, h.right.cumul hl, h.eq.cumul hl⟩

public theorem Heads.expand (hT : Δ ∣ Ψ ⊢ T ⇘ T₁ ∶ 𝓤 ℓ) (h : Heads Δ Ψ ℓ T₁ T₂ H₁ H₂) :
    Heads Δ Ψ ℓ T T₂ H₁ H₂ :=
  ⟨hT.trans h.left, h.right, h.eq⟩

public theorem Heads.reduce (hT : Δ ∣ Ψ ⊢ T₁ ⇘ T ∶ 𝓤 ℓ) (h : Heads Δ Ψ ℓ T₁ T₂ H₁ H₂)
    (i : H₁.IsWhnf) :
    Heads Δ Ψ ℓ T T₂ H₁ H₂ :=
  ⟨h.left.confluent hT i, h.right, h.eq⟩

public theorem Heads.escape (h : Heads Δ Ψ ℓ T₁ T₂ H₁ H₂) : Δ ∣ Ψ ⊢ T₁ ≡ T₂ ∶ 𝓤 ℓ :=
  h.left.2.trans (h.eq.trans h.right.2.symm)

public inductive DecodeAt (Δ : Sig s) {Ψ : Ctx s m} (ℓ : Nat)
    (U : (ℓ' : Nat) → ℓ' < ℓ → PER (Tm s m))
    (W : World Ψ) : Tm s m → Tm s m → PER (Tm s m) → Prop where
  | univ (h : Heads Δ Ψ ℓ T₁ T₂ (𝓤 ℓ') (𝓤 ℓ')) (lt : ℓ' < ℓ) : DecodeAt Δ ℓ U W T₁ T₂ (U ℓ' lt)
  | top (h : Heads Δ Ψ ℓ T₁ T₂ ⊤̶ ⊤̶) : DecodeAt Δ ℓ U W T₁ T₂ (TopRel Δ Ψ)
  | pi (h : Heads Δ Ψ ℓ T₁ T₂ (Π̶ τ₁ υ₁) (Π̶ τ₂ υ₂)) (dom : DecodeAt Δ ℓ U W τ₁ τ₂ A)
      (cod : ∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → DecodeAt Δ ℓ U W (υ₁ [/ a₁ ]) (υ₂ [/ a₂ ]) (F a₁)) :
      DecodeAt Δ ℓ U W T₁ T₂ (PiRel Δ Ψ (Π̶ τ₁ υ₁) A F)
  | sigma (h : Heads Δ Ψ ℓ T₁ T₂ (Σ̶ τ₁ υ₁) (Σ̶ τ₂ υ₂)) (dom : DecodeAt Δ ℓ U W τ₁ τ₂ A)
      (cod : ∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → DecodeAt Δ ℓ U W (υ₁ [/ a₁ ]) (υ₂ [/ a₂ ]) (F a₁)) :
      DecodeAt Δ ℓ U W T₁ T₂ (SigmaRel Δ Ψ (Σ̶ τ₁ υ₁) A F)
  | id (h : Heads Δ Ψ ℓ T₁ T₂ (Id τ₁ a₁ b₁) (Id τ₂ a₂ b₂)) (ty : DecodeAt Δ ℓ U W τ₁ τ₂ A)
      (lhs : a₁ ~ a₂ ∈ₚ A) (rhs : b₁ ~ b₂ ∈ₚ A) :
      DecodeAt Δ ℓ U W T₁ T₂ (ValRel Δ Ψ (Id τ₁ a₁ b₁) (Single refl (a₁ ~ b₁ ∈ₚ A)))
  | mu (h : Heads Δ Ψ ℓ T₁ T₂ (μ c i₁) (μ c i₂)) (entry : W c = some ⟨A, X⟩)
      (level : Δ[c].level ≤ ℓ) (index : i₁ ~ i₂ ∈ₚ A) :
      DecodeAt Δ ℓ U W T₁ T₂ (ValRel Δ Ψ (μ c i₁) (X i₁))
  | ne (h : Heads Δ Ψ ℓ T₁ T₂ N₁ N₂) (n₁ : N₁.Neutral) (n₂ : N₂.Neutral) :
      DecodeAt Δ ℓ U W T₁ T₂ (ValRel Δ Ψ N₁ ⊥)

public theorem DecodeAt.univ_left {W : World Ψ} (h : DecodeAt Δ ℓ U W T₁ T₂ R)
    (r : Δ ⊢ T₁ ⟶ₕ* 𝓤 ℓ') :
    ∃ lt, Heads Δ Ψ ℓ T₁ T₂ (𝓤 ℓ') (𝓤 ℓ') ∧ R = U ℓ' lt := by
  cases h with
  | univ h lt => cases r.intro_unique h.left.1 (.univ _) (.univ _); exact ⟨lt, h, rfl⟩
  | ne h n => exact (r.not_neutral h.left.1 (by constructor) n).elim
  | _ h => cases r.intro_unique h.left.1 (.univ _) (by constructor)

public theorem DecodeAt.top_left {W : World Ψ} (h : DecodeAt Δ ℓ U W T₁ T₂ R) (r : Δ ⊢ T₁ ⟶ₕ* ⊤̶) :
    Heads Δ Ψ ℓ T₁ T₂ ⊤̶ ⊤̶ ∧ R = TopRel Δ Ψ := by
  cases h with
  | top h => exact ⟨h, rfl⟩
  | ne h n => exact (r.not_neutral h.left.1 (by constructor) n).elim
  | _ h => cases r.intro_unique h.left.1 .top (by constructor)

public theorem DecodeAt.pi_left {W : World Ψ} (h : DecodeAt Δ ℓ U W T₁ T₂ R)
    (r : Δ ⊢ T₁ ⟶ₕ* Π̶ τ₁ υ₁) :
    ∃ τ₂ υ₂ A, ∃ F : A →ₚ PER (Tm _ _), Heads Δ Ψ ℓ T₁ T₂ (Π̶ τ₁ υ₁) (Π̶ τ₂ υ₂) ∧
      DecodeAt Δ ℓ U W τ₁ τ₂ A ∧
      (∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → DecodeAt Δ ℓ U W (υ₁ [/ a₁ ]) (υ₂ [/ a₂ ]) (F a₁)) ∧
      R = PiRel Δ Ψ (Π̶ τ₁ υ₁) A F := by
  cases h with
  | pi h dom cod =>
    cases r.intro_unique h.left.1 (.pi _ _) (.pi _ _)
    exact ⟨_, _, _, _, h, dom, cod, rfl⟩
  | ne h n => exact (r.not_neutral h.left.1 (by constructor) n).elim
  | _ h => cases r.intro_unique h.left.1 (.pi _ _) (by constructor)

public theorem DecodeAt.sigma_left {W : World Ψ} (h : DecodeAt Δ ℓ U W T₁ T₂ R)
    (r : Δ ⊢ T₁ ⟶ₕ* Σ̶ τ₁ υ₁) :
    ∃ τ₂ υ₂ A, ∃ F : A →ₚ PER (Tm _ _), Heads Δ Ψ ℓ T₁ T₂ (Σ̶ τ₁ υ₁) (Σ̶ τ₂ υ₂) ∧
      DecodeAt Δ ℓ U W τ₁ τ₂ A ∧
      (∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → DecodeAt Δ ℓ U W (υ₁ [/ a₁ ]) (υ₂ [/ a₂ ]) (F a₁)) ∧
      R = SigmaRel Δ Ψ (Σ̶ τ₁ υ₁) A F := by
  cases h with
  | sigma h dom cod =>
    cases r.intro_unique h.left.1 (.sigma _ _) (.sigma _ _)
    exact ⟨_, _, _, _, h, dom, cod, rfl⟩
  | ne h n => exact (r.not_neutral h.left.1 (by constructor) n).elim
  | _ h => cases r.intro_unique h.left.1 (.sigma _ _) (by constructor)

public theorem DecodeAt.id_left {W : World Ψ} (h : DecodeAt Δ ℓ U W T₁ T₂ R)
    (r : Δ ⊢ T₁ ⟶ₕ* Id τ₁ a₁ b₁) :
    ∃ τ₂ a₂ b₂ A, Heads Δ Ψ ℓ T₁ T₂ (Id τ₁ a₁ b₁) (Id τ₂ a₂ b₂) ∧ DecodeAt Δ ℓ U W τ₁ τ₂ A ∧
      a₁ ~ a₂ ∈ₚ A ∧ b₁ ~ b₂ ∈ₚ A ∧ R = ValRel Δ Ψ (Id τ₁ a₁ b₁) (Single refl (a₁ ~ b₁ ∈ₚ A)) := by
  cases h with
  | id h ty lhs rhs =>
    cases r.intro_unique h.left.1 (.id _ _ _) (.id _ _ _)
    exact ⟨_, _, _, _, h, ty, lhs, rhs, rfl⟩
  | ne h n => exact (r.not_neutral h.left.1 (by constructor) n).elim
  | _ h => cases r.intro_unique h.left.1 (.id _ _ _) (by constructor)

public theorem DecodeAt.mu_left {W : World Ψ} (h : DecodeAt Δ ℓ U W T₁ T₂ R)
    (r : Δ ⊢ T₁ ⟶ₕ* μ c i₁) :
    ∃ i₂ A, ∃ X : A →ₚ PER (Tm _ _), Heads Δ Ψ ℓ T₁ T₂ (μ c i₁) (μ c i₂) ∧ W c = some ⟨A, X⟩ ∧
      Δ[c].level ≤ ℓ ∧ i₁ ~ i₂ ∈ₚ A ∧ R = ValRel Δ Ψ (μ c i₁) (X i₁) := by
  cases h with
  | mu h entry level index =>
    cases r.intro_unique h.left.1 (.mu _ _) (.mu _ _)
    exact ⟨_, _, _, h, entry, level, index, rfl⟩
  | ne h n => exact (r.not_neutral h.left.1 (by constructor) n).elim
  | _ h => cases r.intro_unique h.left.1 (.mu _ _) (by constructor)

public theorem DecodeAt.ne_left {Ψ : Ctx s m} {W : World Ψ} (h : DecodeAt Δ ℓ U W T₁ T₂ R)
    (r : Δ ⊢ T₁ ⟶ₕ* N₁)
    (n₁ : N₁.Neutral) : ∃ N₂, N₂.Neutral ∧ Heads Δ Ψ ℓ T₁ T₂ N₁ N₂ ∧ R = ValRel Δ Ψ N₁ ⊥ := by
  cases h with
  | ne h n n₂ =>
    cases r.whnf_unique h.left.1 (.inr n₁) (.inr n)
    exact ⟨_, n₂, h, rfl⟩
  | _ h => exact (h.left.1.not_neutral r (by constructor) n₁).elim

public theorem DecodeAt.escape {W : World Ψ} (h : DecodeAt Δ ℓ U W T₁ T₂ R) :
    Δ ∣ Ψ ⊢ T₁ ≡ T₂ ∶ 𝓤 ℓ := by
  cases h <;> exact Heads.escape ‹_›

public theorem DecodeAt.expand {W : World Ψ} (hT : Δ ∣ Ψ ⊢ T ⇘ T₁ ∶ 𝓤 ℓ)
    (h : DecodeAt Δ ℓ U W T₁ T₂ R) :
    DecodeAt Δ ℓ U W T T₂ R := by
  cases h with
  | univ h lt => exact .univ (h.expand hT) lt
  | top h => exact .top (h.expand hT)
  | pi h dom cod => exact .pi (h.expand hT) dom cod
  | sigma h dom cod => exact .sigma (h.expand hT) dom cod
  | id h ty lhs rhs => exact .id (h.expand hT) ty lhs rhs
  | mu h entry level index => exact .mu (h.expand hT) entry level index
  | ne h n₁ n₂ => exact .ne (h.expand hT) n₁ n₂

public theorem DecodeAt.reduce {W : World Ψ} (hT : Δ ∣ Ψ ⊢ T₁ ⇘ T ∶ 𝓤 ℓ)
    (h : DecodeAt Δ ℓ U W T₁ T₂ R) :
    DecodeAt Δ ℓ U W T T₂ R := by
  cases h with
  | univ h lt => exact .univ (h.reduce hT (.inl (.univ _))) lt
  | top h => exact .top (h.reduce hT (.inl .top))
  | pi h dom cod => exact .pi (h.reduce hT (.inl (.pi _ _))) dom cod
  | sigma h dom cod => exact .sigma (h.reduce hT (.inl (.sigma _ _))) dom cod
  | id h ty lhs rhs => exact .id (h.reduce hT (.inl (.id _ _ _))) ty lhs rhs
  | mu h entry level index => exact .mu (h.reduce hT (.inl (.mu _ _))) entry level index
  | ne h n₁ n₂ => exact .ne (h.reduce hT (.inr n₁)) n₁ n₂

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
  | ne h n₁ => exact fun h' => have ⟨_, _, _, e⟩ := h'.ne_left h.left.1 n₁; e.symm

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
  | ne h n₁ n₂ => exact ValRel.congr h.eq ▸ .ne h.symm n₂ n₁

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
  | ne h n₁ n₂ =>
    obtain ⟨_, n₃, h', -⟩ := h₂.ne_left h.right.1 n₂
    exact .ne (h.trans h') n₁ n₃

theorem DecodeAt.whnf {W : World Ψ} (h : DecodeAt Δ ℓ U W T₁ T₂ R) : Δ ∣ Ψ ⊢ T₁ ⇓ ∶ 𝓤 ℓ := by
  cases h with
  | ne h n => exact ⟨_, h.left, .inr n⟩
  | _ h => exact ⟨_, h.left, .inl (by constructor)⟩

theorem DecodeAt.saturated {W : World Ψ} (h : DecodeAt Δ ℓ U W T₁ T₂ R)
    (hU : ∀ ℓ' lt, Saturated Δ Ψ (𝓤 ℓ') (U ℓ' lt)) : Saturated Δ Ψ T₁ R := by
  induction h with
  | univ h lt => exact (hU _ lt).conv h.left.2.symm
  | top h => exact ValRel.saturated.conv h.left.2.symm
  | pi h _ _ ihdom ihcod => exact (PiRel.saturated ihdom ihcod).conv h.left.2.symm
  | sigma h _ _ ihdom ihcod => exact (SigmaRel.saturated ihdom ihcod).conv h.left.2.symm
  | id h => exact ValRel.saturated.conv h.left.2.symm
  | mu h | ne h => exact ValRel.saturated.conv h.left.2.symm

theorem DecodeAt.transport {Δ : Sig s} {W W' : World Ψ} (h : DecodeAt Δ ℓ U W T₁ T₂ R) (hl : ℓ ≤ ℓ')
    (hU : ∀ ℓ'' lt lt', U ℓ'' lt = U' ℓ'' lt')
    (hW : ∀ c e, Δ[c].level ≤ ℓ → W c = some e → W' c = some e) : DecodeAt Δ ℓ' U' W' T₁ T₂ R := by
  induction h with
  | univ h lt => exact hU _ lt (lt.trans_le hl) ▸ .univ (h.cumul hl) _
  | top h => exact .top (h.cumul hl)
  | pi h _ _ ihdom ihcod => exact .pi (h.cumul hl) ihdom ihcod
  | sigma h _ _ ihdom ihcod => exact .sigma (h.cumul hl) ihdom ihcod
  | id h _ lhs rhs ih => exact .id (h.cumul hl) ih lhs rhs
  | mu h entry level index => exact .mu (h.cumul hl) (hW _ _ level entry) (level.trans hl) index
  | ne h n₁ n₂ => exact .ne (h.cumul hl) n₁ n₂

@[expose]
public def Universe (Δ : Sig s) {Ψ : Ctx s m} (W : World Ψ) (ℓ : Nat) : PER (Tm s m) where
  rel T₁ T₂ := ∃ R, DecodeAt Δ ℓ (fun ℓ' _ => Universe Δ W ℓ') W T₁ T₂ R
  sym := ⟨fun _ _ h => ⟨_, h.choose_spec.symm⟩⟩
  tra := ⟨fun _ _ _ h₁ h₂ => ⟨_, h₁.choose_spec.trans h₂.choose_spec⟩⟩

@[expose]
public def Decode (Δ : Sig s) {Ψ : Ctx s m} (W : World Ψ) (ℓ : Nat) (T₁ T₂ : Tm s m)
    (R : PER (Tm s m)) : Prop :=
  DecodeAt Δ ℓ (fun ℓ' _ => Universe Δ W ℓ') W T₁ T₂ R

scoped notation:40 Δ:41 " ⊨[" W "] " T₁:51 " ∼ " T₂:51 " ∈[" ℓ "] " R:41 => Decode Δ W ℓ T₁ T₂ R

public theorem Universe.iff : T₁ ~ T₂ ∈ₚ Universe Δ W ℓ ↔ ∃ R, Δ ⊨[W] T₁ ∼ T₂ ∈[ℓ] R := by
  rw [Universe]
  rfl

public theorem Universe.saturated {W : World Ψ} : Saturated Δ Ψ (𝓤 ℓ) (Universe Δ W ℓ) where
  escape r := have ⟨_, d⟩ := Universe.iff.mp r; DecodeAt.escape d
  expand hx r := have ⟨_, d⟩ := Universe.iff.mp r; Universe.iff.mpr ⟨_, DecodeAt.expand hx d⟩
  reduce hx r := have ⟨_, d⟩ := Universe.iff.mp r; Universe.iff.mpr ⟨_, DecodeAt.reduce hx d⟩
  whnf r := have ⟨_, d⟩ := Universe.iff.mp r; DecodeAt.whnf d
  neutral h n₁ n₂ := Universe.iff.mpr ⟨_, DecodeAt.ne (.rfl h) n₁ n₂⟩

public theorem Decode.escape {W : World Ψ} (d : Δ ⊨[W] T₁ ∼ T₂ ∈[ℓ] R) : Δ ∣ Ψ ⊢ T₁ ≡ T₂ ∶ 𝓤 ℓ :=
  DecodeAt.escape d

public theorem Decode.saturated {W : World Ψ} (d : Δ ⊨[W] T₁ ∼ T₂ ∈[ℓ] R) : Saturated Δ Ψ T₁ R :=
  DecodeAt.saturated d fun _ _ => Universe.saturated

public theorem Decode.expand {W : World Ψ} (hT : Δ ∣ Ψ ⊢ T ⇘ T₁ ∶ 𝓤 ℓ) (d : Δ ⊨[W] T₁ ∼ T₂ ∈[ℓ] R) :
    Δ ⊨[W] T ∼ T₂ ∈[ℓ] R :=
  DecodeAt.expand hT d

public theorem Decode.cumul (d : Δ ⊨[W] T₁ ∼ T₂ ∈[ℓ] R) (hl : ℓ ≤ ℓ') : Δ ⊨[W] T₁ ∼ T₂ ∈[ℓ'] R :=
  DecodeAt.transport d hl (fun _ _ _ => rfl) fun _ _ _ h => h

public theorem Universe.cumul (r : T₁ ~ T₂ ∈ₚ Universe Δ W ℓ) (hl : ℓ ≤ ℓ') :
    T₁ ~ T₂ ∈ₚ Universe Δ W ℓ' :=
  Universe.iff.mpr ((Universe.iff.mp r).imp fun _ d => d.cumul hl)

public theorem Decode.symm (d : Δ ⊨[W] T₁ ∼ T₂ ∈[ℓ] R) : Δ ⊨[W] T₂ ∼ T₁ ∈[ℓ] R :=
  DecodeAt.symm d

public theorem Decode.expand₂ {W : World Ψ} (h₁ : Δ ∣ Ψ ⊢ T₁ ⇘ T₁' ∶ 𝓤 ℓ)
    (h₂ : Δ ∣ Ψ ⊢ T₂ ⇘ T₂' ∶ 𝓤 ℓ)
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

public theorem Decode.univ (Δ : Sig s) (W : World Ψ) (ℓ : Nat) :
    Δ ⊨[W] 𝓤 ℓ ∼ 𝓤 ℓ ∈[ℓ + 1] Universe Δ W ℓ :=
  DecodeAt.univ (.rfl .u) (Nat.lt_succ_self ℓ)

public theorem Decode.top (Δ : Sig s) (W : World Ψ) :
    Δ ⊨[W] ⊤̶ ∼ ⊤̶ ∈[0] TopRel Δ Ψ :=
  DecodeAt.top (.rfl .top)

public theorem Decode.mu {W : World Ψ} (entry : W c = some ⟨A, X⟩)
    (h : Δ ∣ Ψ ⊢ i₁ ≡ i₂ ∶ Δ[c].indexTy)
    (r : i₁ ~ i₂ ∈ₚ A) : Δ ⊨[W] μ c i₁ ∼ μ c i₂ ∈[Δ[c].level] ValRel Δ Ψ (μ c i₁) (X i₁) :=
  DecodeAt.mu (.rfl (.mu h)) entry le_rfl r

public theorem Decode.id {W : World Ψ} (d : Δ ⊨[W] τ₁ ∼ τ₂ ∈[ℓ] A) (ra : a₁ ~ a₂ ∈ₚ A)
    (rb : b₁ ~ b₂ ∈ₚ A) :
    Δ ⊨[W] Id τ₁ a₁ b₁ ∼ Id τ₂ a₂ b₂ ∈[ℓ] ValRel Δ Ψ (Id τ₁ a₁ b₁) (Single refl (a₁ ~ b₁ ∈ₚ A)) :=
  DecodeAt.id (.rfl (.id d.escape (d.saturated.escape ra) (d.saturated.escape rb))) d ra rb

public theorem Decode.univ_eq (d : Δ ⊨[W] 𝓤 ℓ' ∼ T ∈[ℓ] R) : R = Universe Δ W ℓ' :=
  Decode.left_eq d (Decode.univ Δ W ℓ')

public theorem Decode.pi_left {W : World Ψ} (d : Δ ⊨[W] Π̶ τ₁ υ₁ ∼ T ∈[ℓ] R) :
    ∃ τ₂ υ₂ A, ∃ F : A →ₚ PER (Tm _ _), (Δ ⊨[W] τ₁ ∼ τ₂ ∈[ℓ] A) ∧
      (∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → Δ ⊨[W] υ₁ [/ a₁ ] ∼ υ₂ [/ a₂ ] ∈[ℓ] F a₁) ∧
      Heads Δ Ψ ℓ (Π̶ τ₁ υ₁) T (Π̶ τ₁ υ₁) (Π̶ τ₂ υ₂) ∧ R = PiRel Δ Ψ (Π̶ τ₁ υ₁) A F :=
  have ⟨τ₂, υ₂, A, F, h, dom, cod, e⟩ := DecodeAt.pi_left d .refl
  ⟨τ₂, υ₂, A, F, dom, cod, h, e⟩

public theorem Decode.sigma_left {W : World Ψ} (d : Δ ⊨[W] Σ̶ τ₁ υ₁ ∼ T ∈[ℓ] R) :
    ∃ τ₂ υ₂ A, ∃ F : A →ₚ PER (Tm _ _), (Δ ⊨[W] τ₁ ∼ τ₂ ∈[ℓ] A) ∧
      (∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → Δ ⊨[W] υ₁ [/ a₁ ] ∼ υ₂ [/ a₂ ] ∈[ℓ] F a₁) ∧
      Heads Δ Ψ ℓ (Σ̶ τ₁ υ₁) T (Σ̶ τ₁ υ₁) (Σ̶ τ₂ υ₂) ∧ R = SigmaRel Δ Ψ (Σ̶ τ₁ υ₁) A F :=
  have ⟨τ₂, υ₂, A, F, h, dom, cod, e⟩ := DecodeAt.sigma_left d .refl
  ⟨τ₂, υ₂, A, F, dom, cod, h, e⟩

public theorem Decode.pi_inv {W : World Ψ} (d : Δ ⊨[W] Π̶ τ₁ υ₁ ∼ Π̶ τ₂ υ₂ ∈[ℓ] R) :
    ∃ A, ∃ F : A →ₚ PER (Tm _ _), (Δ ⊨[W] τ₁ ∼ τ₂ ∈[ℓ] A) ∧
      (∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → Δ ⊨[W] υ₁ [/ a₁ ] ∼ υ₂ [/ a₂ ] ∈[ℓ] F a₁) ∧
      R = PiRel Δ Ψ (Π̶ τ₁ υ₁) A F := by
  obtain ⟨_, _, A, F, dom, cod, h, e⟩ := d.pi_left
  cases h.right.1.intro_unique .refl (.pi _ _) (.pi _ _)
  exact ⟨A, F, dom, cod, e⟩

public theorem Decode.sigma_inv {W : World Ψ} (d : Δ ⊨[W] Σ̶ τ₁ υ₁ ∼ Σ̶ τ₂ υ₂ ∈[ℓ] R) :
    ∃ A, ∃ F : A →ₚ PER (Tm _ _), (Δ ⊨[W] τ₁ ∼ τ₂ ∈[ℓ] A) ∧
      (∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → Δ ⊨[W] υ₁ [/ a₁ ] ∼ υ₂ [/ a₂ ] ∈[ℓ] F a₁) ∧
      R = SigmaRel Δ Ψ (Σ̶ τ₁ υ₁) A F := by
  obtain ⟨_, _, A, F, dom, cod, h, e⟩ := d.sigma_left
  cases h.right.1.intro_unique .refl (.sigma _ _) (.sigma _ _)
  exact ⟨A, F, dom, cod, e⟩

public theorem Decode.id_inv {W : World Ψ} (d : Δ ⊨[W] Id τ₁ a₁ b₁ ∼ Id τ₂ a₂ b₂ ∈[ℓ] R) :
    ∃ A, (Δ ⊨[W] τ₁ ∼ τ₂ ∈[ℓ] A) ∧ a₁ ~ a₂ ∈ₚ A ∧ b₁ ~ b₂ ∈ₚ A ∧
      R = ValRel Δ Ψ (Id τ₁ a₁ b₁) (Single refl (a₁ ~ b₁ ∈ₚ A)) := by
  obtain ⟨_, _, _, A, h, ty, lhs, rhs, e⟩ := DecodeAt.id_left d .refl
  cases HeadSteps.intro_unique h.right.1 .refl (.id _ _ _) (.id _ _ _)
  exact ⟨A, ty, lhs, rhs, e⟩

public theorem Decode.mu_inv {W : World Ψ} (d : Δ ⊨[W] μ c i₁ ∼ μ c i₂ ∈[ℓ] R) :
    ∃ A, ∃ X : A →ₚ PER (Tm _ _), W c = some ⟨A, X⟩ ∧ i₁ ~ i₂ ∈ₚ A ∧
      R = ValRel Δ Ψ (μ c i₁) (X i₁) := by
  obtain ⟨_, A, X, h, entry, -, index, e⟩ := DecodeAt.mu_left d .refl
  cases HeadSteps.intro_unique h.right.1 .refl (.mu _ _) (.mu _ _)
  exact ⟨A, X, entry, index, e⟩

end WeakHeadNormalization
