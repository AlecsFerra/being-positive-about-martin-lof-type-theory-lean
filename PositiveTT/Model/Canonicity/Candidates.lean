module

public import PositiveTT.OperationalSemantics.HeadReduction
public import PositiveTT.Structure.PER
public import PositiveTT.Typing.Typing
import PositiveTT.Typing.TypingProperties

namespace Canonicity

@[expose]
public def Reduces (Δ : Sig s) (A t v : Tm s 0) : Prop :=
  (Δ ⊢ t ⟶ₕ* v) ∧ Δ ∣ ∅ ⊢ t ≡ v ∶ A

scoped notation:40 Δ:41 "⊢" t:41 "⇘" v:41 "∶" A:41 => Reduces Δ A t v

public theorem Reduces.rfl (h : Δ ∣ ∅ ⊢ t ∶ A) : Δ ⊢ t ⇘ t ∶ A := ⟨.refl, h⟩

public theorem Reduces.step (h : Δ ∣ ∅ ⊢ t ≡ v ∶ A) (hs : Δ ⊢ t ⟶ₕ v) : Δ ⊢ t ⇘ v ∶ A :=
  ⟨.single hs, h⟩

public theorem Reduces.trans (h₁ : Δ ⊢ t₁ ⇘ t₂ ∶ A) (h₂ : Δ ⊢ t₂ ⇘ t₃ ∶ A) : Δ ⊢ t₁ ⇘ t₃ ∶ A :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

public theorem Reduces.confluent (h₁ : Δ ⊢ t ⇘ v ∶ A) (h₂ : Δ ⊢ t ⇘ u ∶ A) (hv : v.IsIntro) :
    Δ ⊢ u ⇘ v ∶ A :=
  ⟨h₁.1.confluent h₂.1 hv, h₂.2.symm.trans h₁.2⟩

public theorem Reduces.conv (h : Δ ⊢ t ⇘ v ∶ A) (hA : Δ ∣ ∅ ⊢ A ≡ B ∶ 𝓤 ℓ) : Δ ⊢ t ⇘ v ∶ B :=
  ⟨h.1, h.2.conv hA⟩

public theorem Reduces.cumul (h : Δ ⊢ t ⇘ v ∶ 𝓤 ℓ) (hl : ℓ ≤ ℓ') : Δ ⊢ t ⇘ v ∶ 𝓤 ℓ' :=
  ⟨h.1, h.2.cumul hl⟩

public theorem Reduces.app (h : Δ ⊢ f ⇘ f' ∶ Π̶ τ υ) (ha : Δ ∣ ∅ ⊢ a ∶ τ) :
    Δ ⊢ f a ⇘ f' a ∶ υ [/ a ] :=
  ⟨h.1.lift (Tm.app · a) fun _ _ => .appFun, .app h.2 ha⟩

public theorem Reduces.fst (h : Δ ⊢ p ⇘ p' ∶ Σ̶ τ υ) : Δ ⊢ pr₁ p ⇘ pr₁ p' ∶ τ :=
  ⟨h.1.lift pr₁ fun _ _ => .fst, .fst h.2⟩

public theorem Reduces.snd (h : Δ ⊢ p ⇘ p' ∶ Σ̶ τ υ) : Δ ⊢ pr₂ p ⇘ pr₂ p' ∶ υ [/ pr₁ p ] :=
  ⟨h.1.lift pr₂ fun _ _ => .snd, .snd h.2⟩

public theorem Reduces.topElim (hC : Δ ∣ ∅ ∷ ⊤̶ ⊢ C ∶ 𝓤 ℓ) (hd : Δ ∣ ∅ ⊢ d ∶ C [/ ⋆ ])
    (h : Δ ⊢ t ⇘ t' ∶ ⊤̶) : Δ ⊢ Tm.topElim d t ⇘ Tm.topElim d t' ∶ C [/ t ] :=
  ⟨h.1.lift (Tm.topElim d) fun _ _ => .topElimTarget, .topElim hC hd h.2⟩

public theorem Reduces.j (hC : Δ ∣ ∅ ∷ τ ∷ Id ⇡ τ ⇡ a # 0 ⊢ C ∶ 𝓤 ℓ)
    (hd : Δ ∣ ∅ ⊢ d ∶ C [/ a , refl ]) (h : Δ ⊢ p ⇘ p' ∶ Id τ a b) :
    Δ ⊢ J d p ⇘ J d p' ∶ C [/ b , p ] :=
  ⟨h.1.lift (J d) fun _ _ => .jPath, .j hC hd h.2⟩

public theorem Reduces.elim (hP : Δ ∣ ∅ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ ∅ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ e k ∶ Δ[c].methodTy k P)
    (hi : Δ ∣ ∅ ⊢ i ∶ Δ[c].indexTy) (h : Δ ⊢ t ⇘ t' ∶ μ c i) :
    Δ ⊢ Tm.elim c Δ[c].arity e i t ⇘ Tm.elim c Δ[c].arity e i t' ∶ P [/ i , t ] :=
  ⟨h.1.lift (Tm.elim c Δ[c].arity e i) fun _ _ => .elimTarget, .elim hP he hi h.2⟩

public structure Saturated (Δ : Sig s) (A : Tm s 0) (R : PER (Tm s 0)) : Prop where
  escape : x ~ y ∈ₚ R → Δ ∣ ∅ ⊢ x ≡ y ∶ A
  expand : (Δ ⊢ x ⇘ x' ∶ A) → x' ~ y ∈ₚ R → x ~ y ∈ₚ R
  reduce : (Δ ⊢ x ⇘ x' ∶ A) → x ~ y ∈ₚ R → x' ~ y ∈ₚ R

public theorem Saturated.conv (h : Saturated Δ A R) (hA : Δ ∣ ∅ ⊢ A ≡ B ∶ 𝓤 ℓ) :
    Saturated Δ B R :=
  ⟨fun r => (h.escape r).conv hA, fun hx => h.expand (hx.conv hA.symm),
    fun hx => h.reduce (hx.conv hA.symm)⟩

public theorem Saturated.expand₂ (h : Saturated Δ A R) (hx : Δ ⊢ x ⇘ x' ∶ A) (hy : Δ ⊢ y ⇘ y' ∶ A)
    (r : x' ~ y' ∈ₚ R) : x ~ y ∈ₚ R :=
  h.expand hx (R.symm (h.expand hy (R.symm r)))

@[expose]
public def ValRel (Δ : Sig s) (H : Tm s 0) (V : PER (Tm s 0)) : PER (Tm s 0) where
  rel x y := ∃ v w, (Δ ⊢ x ⇘ v ∶ H) ∧ (Δ ⊢ y ⇘ w ∶ H) ∧ v.IsIntro ∧ w.IsIntro ∧
    (Δ ∣ ∅ ⊢ v ≡ w ∶ H) ∧ v ~ w ∈ₚ V
  sym := ⟨fun _ _ ⟨v, w, hx, hy, iv, iw, h, r⟩ => ⟨w, v, hy, hx, iw, iv, h.symm, V.symm r⟩⟩
  tra := ⟨fun _ _ _ ⟨v, w, hx, hy, iv, iw, h, r⟩ ⟨_, w', hy', hz, iv', iw', h', r'⟩ => by
    obtain rfl := hy.1.intro_unique hy'.1 iw iv'
    exact ⟨v, w', hx, hz, iv, iw', h.trans h', V.trans r r'⟩⟩

@[expose]
public def PiRel (Δ : Sig s) (H : Tm s 0) (A : PER (Tm s 0)) (F : A →ₚ PER (Tm s 0)) :
    PER (Tm s 0) where
  rel f g := (Δ ∣ ∅ ⊢ f ≡ g ∶ H) ∧ ∀ a b, a ~ b ∈ₚ A → f a ~ g b ∈ₚ F a
  sym := ⟨fun _ _ ⟨h, r⟩ => ⟨h.symm, fun a b x =>
     F.congr (A.symm x) ▸ (F b).symm (r b a (A.symm x))⟩⟩
  tra := ⟨fun _ _ _ ⟨h, r⟩ ⟨h', r'⟩ => ⟨h.trans h', fun a b x =>
    (F a).trans (r a b x) (F.congr x ▸ r' b b (A.refl_right x))⟩⟩

@[expose]
public def SigmaRel (Δ : Sig s) (H : Tm s 0) (A : PER (Tm s 0)) (F : A →ₚ PER (Tm s 0)) :
    PER (Tm s 0) where
  rel p q := (Δ ∣ ∅ ⊢ p ≡ q ∶ H) ∧ pr₁ p ~ pr₁ q ∈ₚ A ∧ pr₂ p ~ pr₂ q ∈ₚ F (pr₁ p)
  sym := ⟨fun _ _ ⟨h, r₁, r₂⟩ => ⟨h.symm, A.symm r₁, F.congr r₁ ▸ (F _).symm r₂⟩⟩
  tra := ⟨fun _ _ _ ⟨h, r₁, r₂⟩ ⟨h', r₁', r₂'⟩ =>
    ⟨h.trans h', A.trans r₁ r₁', (F _).trans r₂ (F.congr r₁ ▸ r₂')⟩⟩

@[expose]
public def Single (v : Tm s 0) (p : Prop) : PER (Tm s 0) where
  rel x y := x = v ∧ y = v ∧ p
  sym := ⟨fun _ _ ⟨hx, hy, h⟩ => ⟨hy, hx, h⟩⟩
  tra := ⟨fun _ _ _ ⟨hx, _, h⟩ ⟨_, hy, _⟩ => ⟨hx, hy, h⟩⟩

public theorem ValRel.congr (h : Δ ∣ ∅ ⊢ H ≡ H' ∶ 𝓤 ℓ) : ValRel Δ H V = ValRel Δ H' V := by
  ext x y
  exact ⟨fun ⟨v, w, hx, hy, iv, iw, e, r⟩ => ⟨v, w, hx.conv h, hy.conv h, iv, iw, e.conv h, r⟩,
    fun ⟨v, w, hx, hy, iv, iw, e, r⟩ =>
      ⟨v, w, hx.conv h.symm, hy.conv h.symm, iv, iw, e.conv h.symm, r⟩⟩

public theorem PiRel.congr {A : PER (Tm s 0)} {F F' : A →ₚ PER (Tm s 0)}
    (h : Δ ∣ ∅ ⊢ H ≡ H' ∶ 𝓤 ℓ) (hF : ∀ a b, a ~ b ∈ₚ A → F a = F' a) :
    PiRel Δ H A F = PiRel Δ H' A F' := by
  ext f g
  exact ⟨fun ⟨e, r⟩ => ⟨e.conv h, fun a b x => hF a b x ▸ r a b x⟩,
    fun ⟨e, r⟩ => ⟨e.conv h.symm, fun a b x => hF a b x ▸ r a b x⟩⟩

public theorem SigmaRel.congr {A : PER (Tm s 0)} {F F' : A →ₚ PER (Tm s 0)}
    (h : Δ ∣ ∅ ⊢ H ≡ H' ∶ 𝓤 ℓ) (hF : ∀ a b, a ~ b ∈ₚ A → F a = F' a) :
    SigmaRel Δ H A F = SigmaRel Δ H' A F' := by
  ext p q
  exact ⟨fun ⟨e, r₁, r₂⟩ => ⟨e.conv h, r₁, hF _ _ r₁ ▸ r₂⟩,
    fun ⟨e, r₁, r₂⟩ => ⟨e.conv h.symm, r₁, hF _ _ r₁ ▸ r₂⟩⟩

public theorem ValRel.saturated : Saturated Δ H (ValRel Δ H V) where
  escape := fun ⟨_, _, hx, hy, _, _, h, _⟩ => hx.2.trans (h.trans hy.2.symm)
  expand := fun hx ⟨v, w, hv, hw⟩ => ⟨v, w, hx.trans hv, hw⟩
  reduce := fun hx ⟨v, w, hv, hw, iv, h⟩ => ⟨v, w, hv.confluent hx iv, hw, iv, h⟩

public theorem PiRel.saturated {A : PER (Tm s 0)} {F : A →ₚ PER (Tm s 0)} (hA : Saturated Δ τ A)
    (hF : ∀ a b, a ~ b ∈ₚ A → Saturated Δ (υ [/ a ]) (F a)) :
    Saturated Δ (Π̶ τ υ) (PiRel Δ (Π̶ τ υ) A F) where
  escape r := r.1
  expand hx r := ⟨hx.2.trans r.1, fun a b x =>
    (hF a b x).expand (hx.app (hA.escape (A.refl_left x))) (r.2 a b x)⟩
  reduce hx r := ⟨hx.2.symm.trans r.1, fun a b x =>
    (hF a b x).reduce (hx.app (hA.escape (A.refl_left x))) (r.2 a b x)⟩

public theorem SigmaRel.saturated {A : PER (Tm s 0)} {F : A →ₚ PER (Tm s 0)} (hA : Saturated Δ τ A)
    (hF : ∀ a b, a ~ b ∈ₚ A → Saturated Δ (υ [/ a ]) (F a)) :
    Saturated Δ (Σ̶ τ υ) (SigmaRel Δ (Σ̶ τ υ) A F) where
  escape r := r.1
  expand hx r :=
    have r₁ := hA.expand hx.fst r.2.1
    ⟨hx.2.trans r.1, r₁, (hF _ _ r₁).expand hx.snd
      (F.congr (hA.expand hx.fst (A.refl_left r.2.1)) ▸ r.2.2)⟩
  reduce hx r :=
    have r₁ := hA.reduce hx.fst (A.refl_left r.2.1)
    ⟨hx.2.symm.trans r.1, hA.reduce hx.fst r.2.1,
      F.congr r₁ ▸ (hF _ _ r.2.1).reduce hx.snd r.2.2⟩

end Canonicity
