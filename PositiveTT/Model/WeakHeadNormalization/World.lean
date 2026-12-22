module

public import PositiveTT.Model.WeakHeadNormalization.Decode
public import PositiveTT.Syntax.SignatureProperties
public import Mathlib.Data.Set.Basic
import PositiveTT.Typing.TypingProperties

namespace WeakHeadNormalization

open WeakHeadNormalization

@[expose]
public def Decode.per (Δ : Sig s) {Ψ : Ctx s m} (W : World Ψ) (T₁ T₂ : Tm s m) : PER (Tm s m) where
  rel x y := ∃ ℓ R, (Δ ⊨[W] T₁ ∼ T₂ ∈[ℓ] R) ∧ x ~ y ∈ₚ R
  sym := ⟨fun _ _ ⟨ℓ, R, d, r⟩ => ⟨ℓ, R, d, R.symm r⟩⟩
  tra := ⟨fun _ _ _ ⟨ℓ, R, d, r⟩ ⟨_, _, d', r'⟩ => ⟨ℓ, R, d, R.trans r (d'.left_eq d ▸ r')⟩⟩

public theorem Decode.per_eq (d : Δ ⊨[W] T₁ ∼ T₂ ∈[ℓ] R) : Decode.per Δ W T₁ T₂ = R := by
  ext x y
  exact ⟨fun ⟨_, _, d', r⟩ => d.left_eq d' ▸ r, fun r => ⟨ℓ, R, d, r⟩⟩

public theorem Decode.fam {T₁ T₂ : Tm s m → Tm s m}
    (h : ∀ a b, a ~ b ∈ₚ A → ∃ R, Δ ⊨[W] T₁ a ∼ T₂ b ∈[ℓ] R) :
    ∃ F : A →ₚ PER (Tm s m), ∀ a b, a ~ b ∈ₚ A → Δ ⊨[W] T₁ a ∼ T₂ b ∈[ℓ] F a := by
  have e : ∀ {a b}, a ~ b ∈ₚ A → Decode.per Δ W (T₁ a) (T₂ a) = Decode.per Δ W (T₁ a) (T₂ b) := by
    intro a b r
    obtain ⟨_, d⟩ := h a a (A.refl_left r)
    obtain ⟨_, d'⟩ := h a b r
    exact d.per_eq.trans ((d.left_eq d').trans d'.per_eq.symm)
  refine ⟨⟨fun a => Decode.per Δ W (T₁ a) (T₂ a), fun _ _ _ => rfl, fun a b r => ?_⟩,
    fun a b r => ?_⟩
  · obtain ⟨_, d⟩ := h a b r
    obtain ⟨_, d'⟩ := h b b (A.refl_right r)
    exact (e r).trans (d.per_eq.trans ((d.right_eq d').trans d'.per_eq.symm))
  · obtain ⟨_, d⟩ := h a b r
    simpa [DFunLike.coe, (e r).trans d.per_eq] using d

public theorem Decode.pi {W : World Ψ} (dom : Δ ⊨[W] τ₁ ∼ τ₂ ∈[ℓ] A)
    (cod : ∀ a b, a ~ b ∈ₚ A → ∃ R, Δ ⊨[W] υ₁ [/ a ] ∼ υ₂ [/ b ] ∈[ℓ] R)
    (h : Δ ∣ Ψ ⊢ Π̶ τ₁ υ₁ ≡ Π̶ τ₂ υ₂ ∶ 𝓤 ℓ) :
    ∃ F : A →ₚ PER (Tm _ _), (Δ ⊨[W] Π̶ τ₁ υ₁ ∼ Π̶ τ₂ υ₂ ∈[ℓ] PiRel Δ Ψ (Π̶ τ₁ υ₁) A F) ∧
      ∀ a b, a ~ b ∈ₚ A → Δ ⊨[W] υ₁ [/ a ] ∼ υ₂ [/ b ] ∈[ℓ] F a :=
  have ⟨F, hF⟩ := Decode.fam cod
  ⟨F, DecodeAt.pi (.rfl h) dom hF, hF⟩

public theorem Decode.sigma {W : World Ψ} (dom : Δ ⊨[W] τ₁ ∼ τ₂ ∈[ℓ] A)
    (cod : ∀ a b, a ~ b ∈ₚ A → ∃ R, Δ ⊨[W] υ₁ [/ a ] ∼ υ₂ [/ b ] ∈[ℓ] R)
    (h : Δ ∣ Ψ ⊢ Σ̶ τ₁ υ₁ ≡ Σ̶ τ₂ υ₂ ∶ 𝓤 ℓ) :
    ∃ F : A →ₚ PER (Tm _ _), (Δ ⊨[W] Σ̶ τ₁ υ₁ ∼ Σ̶ τ₂ υ₂ ∈[ℓ] SigmaRel Δ Ψ (Σ̶ τ₁ υ₁) A F) ∧
      ∀ a b, a ~ b ∈ₚ A → Δ ⊨[W] υ₁ [/ a ] ∼ υ₂ [/ b ] ∈[ℓ] F a :=
  have ⟨F, hF⟩ := Decode.fam cod
  ⟨F, DecodeAt.sigma (.rfl h) dom hF, hF⟩

@[expose]
public def World.set {Ψ : Ctx s m} (W : World Ψ) (c : Fin s) (A : PER (Tm s m))
    (X : A →ₚ PER (Tm s m)) :
    World Ψ :=
  fun m => if m = c then some ⟨A, X⟩ else W m

@[simp]
public theorem World.set_self {Ψ : Ctx s m} (W : World Ψ) (c : Fin s) (A : PER (Tm s m))
    (X : A →ₚ PER (Tm s m)) : W.set c A X c = some ⟨A, X⟩ := by
  simp [World.set]

@[expose]
public def Sig.idx (Δ : Sig s) {Ψ : Ctx s m} (c : Fin s) (W : World Ψ) : PER (Tm s m) :=
  Decode.per Δ W Δ[c].indexTy Δ[c].indexTy

@[expose]
public def Sig.bodyVal (Δ : Sig s) (c : Fin s) (k : Fin Δ[c].arity) (i : Tm s m) : Tm s m :=
  Δ[c].body k [/ ƛ (μ c # 0) , i ]

@[expose]
public def Sig.Closed (Δ : Sig s) {Ψ : Ctx s m} (c : Fin s) (W : World Ψ)
    (X : Sig.idx Δ c W →ₚ PER (Tm s m)) :
    Prop :=
  ∀ i k u v, i ~ i ∈ₚ Sig.idx Δ c W →
    u ~ v ∈ₚ Decode.per Δ (W.set c _ X) (Sig.bodyVal Δ c k i) (Sig.bodyVal Δ c k i) →
    Tm.ctor c k u ~ Tm.ctor c k v ∈ₚ X i

@[expose]
public def Sig.fix (Δ : Sig s) {Ψ : Ctx s m} (c : Fin s) (W : World Ψ) :
    Sig.idx Δ c W →ₚ PER (Tm s m) :=
  sInf {X | Sig.Closed Δ c W X}

public theorem Sig.fix_le (h : Sig.Closed Δ c W X) : Sig.fix Δ c W ≤ X :=
  sInf_le h

@[expose]
public def Sig.below (Δ : Sig s) (c : Fin s) (S : Set (Fin s)) : Set (Fin s) :=
  {m | m ∈ S ∧ Sig.Prec Δ m c}

open Classical in
@[expose]
public noncomputable def Sig.entry (Δ : Sig s) (Ψ : Ctx s m) (S : Set (Fin s)) (c : Fin s) :
    World.Entry s m :=
  let W : World Ψ := fun m => if _ : m ∈ Sig.below Δ c S then some (Sig.entry Δ Ψ S m) else none
  ⟨Sig.idx Δ c W, Sig.fix Δ c W⟩
termination_by (Δ[c].level, c.val)
decreasing_by exact Prod.lex_def.mpr (And.right ‹m ∈ _›)

open Classical in
@[expose]
public noncomputable def Sig.world (Δ : Sig s) (Ψ : Ctx s m) (S : Set (Fin s)) : World Ψ :=
  fun c => if c ∈ S then some (Sig.entry Δ Ψ S c) else none

theorem Sig.entry_congr (c : Fin s) (h : Sig.below Δ c S = Sig.below Δ c S') :
    Sig.entry Δ Ψ S c = Sig.entry Δ Ψ S' c := by
  rw [Sig.entry, Sig.entry, h]
  refine congrArg (fun W => (⟨Sig.idx Δ c W, Sig.fix Δ c W⟩ : World.Entry s _)) (funext fun m => ?_)
  split_ifs with hm
  · exact congrArg some <| Sig.entry_congr m <| Set.ext fun n => and_congr_left fun hn => by
      simpa [Sig.below, hn.trans hm.2] using Set.ext_iff.mp h n
  · rfl
termination_by (Δ[c].level, c.val)
decreasing_by exact Prod.lex_def.mpr hm.2

@[expose]
public noncomputable def Sig.stage (Δ : Sig s) (Ψ : Ctx s m) (S : Set (Fin s)) (c : Fin s) :
    World Ψ :=
  Sig.world Δ Ψ (Sig.below Δ c S)

theorem Sig.stage_apply (Δ : Sig s) (Ψ : Ctx s m) (S : Set (Fin s)) (c b : Fin s)
    [Decidable (b ∈ Sig.below Δ c S)] :
    Sig.stage Δ Ψ S c b = if b ∈ Sig.below Δ c S then some (Sig.entry Δ Ψ S b) else none := by
  simp [Sig.stage, Sig.world]
  split_ifs with hm
  · exact congrArg some <| Sig.entry_congr b <| Set.ext fun n =>
      ⟨fun hn => ⟨hn.1.1, hn.2⟩, fun hn => ⟨⟨hn.1, hn.2.trans hm.2⟩, hn.2⟩⟩
  · rfl

public theorem Sig.world_apply (Δ : Sig s) (Ψ : Ctx s m) (hc : c ∈ S) :
    Sig.world Δ Ψ S c = some ⟨Sig.idx Δ c (Sig.stage Δ Ψ S c),
      Sig.fix Δ c (Sig.stage Δ Ψ S c)⟩ := by
  classical
  have e : Sig.stage Δ Ψ S c
      = fun m => if _ : m ∈ Sig.below Δ c S then some (Sig.entry Δ Ψ S m) else none :=
    funext fun m => Sig.stage_apply Δ Ψ S c m
  simp [Sig.world, hc]
  rw [Sig.entry, e]

public theorem Sig.stage_le (Δ : Sig s) (Ψ : Ctx s m) (S : Set (Fin s)) (c b : Fin s)
    (e : World.Entry s m)
    (h : Sig.stage Δ Ψ S c b = some e) : Sig.world Δ Ψ S b = some e := by
  classical
  rw [Sig.stage_apply] at h
  split_ifs at h with hm
  simpa [Sig.world, hm.1] using h

public theorem Sig.stage_self (Δ : Sig s) (Ψ : Ctx s m) (S : Set (Fin s)) (c : Fin s) :
    Sig.stage Δ Ψ S c c = none := by
  classical simp [Sig.stage_apply, Sig.below, Sig.Prec]

theorem Sig.world_agree {Δ : Sig s} (h : ∀ c, Δ[c].level ≤ ℓ → (c ∈ S ↔ c ∈ S')) :
    World.Agree Δ ℓ (Sig.world Δ Ψ S) (Sig.world Δ Ψ S') := by
  intro c hc
  have e : Sig.entry Δ Ψ S c = Sig.entry Δ Ψ S' c :=
    Sig.entry_congr c <| Set.ext fun m => and_congr_left fun hm => h m (by grind [Sig.Prec])
  by_cases hS : c ∈ S'
  · simp [Sig.world, (h c hc).mpr hS, hS, e]
  · simp [Sig.world, mt (h c hc).mp hS, hS]

public theorem Sig.stage_agree (Δ : Sig s) (Ψ : Ctx s m) (S : Set (Fin s)) (c : Fin s) :
    ∀ ℓ < Δ[c].level, World.Agree Δ ℓ (Sig.stage Δ Ψ S c) (Sig.world Δ Ψ S) :=
  fun _ hl => Sig.world_agree fun _ hm => ⟨And.left, fun h => ⟨h, .inl (hm.trans_lt hl)⟩⟩

public noncomputable abbrev Sig.index (Δ : Sig s) (Ψ : Ctx s m) (S : Set (Fin s)) (c : Fin s) :
    PER (Tm s m) :=
  Sig.idx Δ c (Sig.stage Δ Ψ S c)

@[expose]
public noncomputable def Sig.prior (Δ : Sig s) (Ψ : Ctx s m) (S : Set (Fin s)) (c : Fin s) :
    World Ψ :=
  Sig.world Δ Ψ (Sig.below Δ c S ∪ {m | m < c})

public theorem Sig.prior_agree (h : ∀ m < c, m ∈ S) :
    World.Agree Δ Δ[c].level (Sig.prior Δ Ψ S c) (Sig.stage Δ Ψ S c) :=
  Sig.world_agree fun m hl =>
    ⟨fun hm => hm.elim id fun hm => ⟨h _ hm, by grind [Sig.Prec]⟩, .inl⟩

public theorem World.le_set {Ψ : Ctx s m} {W : World Ψ} (hc : W c = none) (A : PER (Tm s m))
    (X : A →ₚ PER (Tm s m)) (b : Fin s) (e : World.Entry s m) (h : W b = some e) :
    W.set c A X b = some e := by
  grind [World.set]

public theorem World.set_agree (A : PER (Tm s m))
    (X : A →ₚ PER (Tm s m)) (h : ℓ < Δ[c].level) : World.Agree Δ ℓ W (W.set c A X) := by
  intro b hb
  have hc : b ≠ c := fun e => absurd h (e ▸ hb).not_gt
  simp [World.set, hc]

end WeakHeadNormalization
