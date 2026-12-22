module

public import PositiveTT.Structure.PER
public import PositiveTT.Domains.Dinf

@[expose]
public def PiRel (ap : D∞ →ₛ D∞ →ₛ D∞) (A : PER D∞) (F : A →ₚ PER D∞) : PER D∞ where
  rel f g := ∀ d d', d ~ d' ∈ₚ A → ap f d ~ ap g d' ∈ₚ F d
  sym := by
    constructor
    intro _ _ h d d' r
    have e : F _ = F _ := F.respRelation _ _ (A.symm r)
    simpa [e] using (F d').symm (h d' d (A.symm r))
  tra := by
    constructor
    intro _ _ _ h₁ h₂ d d' r
    refine (F d).trans (h₁ d d' r) ?_
    have e : F _ = F _ := F.respRelation _ _ r
    simpa [e] using h₂ d' d' (A.refl_right r)

@[expose]
public def SigmaRel (p₁ p₂ : D∞ →ₛ D∞) (A : PER D∞) (F : A →ₚ PER D∞) : PER D∞ where
  rel p q := p₁ p ~ p₁ q ∈ₚ A ∧ p₂ p ~ p₂ q ∈ₚ F (p₁ p)
  sym := by
    constructor
    intro _ _ ⟨h₁, h₂⟩
    refine ⟨A.symm h₁, ?_⟩
    have e : F _ = F _ := F.respRelation _ _ h₁
    simpa [e] using (F _).symm h₂
  tra := by
    constructor
    intro _ _ _ ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
    refine ⟨A.trans h₁ h₃, (F _).trans h₂ ?_⟩
    have e : F _ = F _ := F.respRelation _ _ h₁
    simpa [e] using h₄

@[expose]
public def IdRel (T : PER D∞) (a b : D∞) : PER D∞ where
  rel p q := p = Dinf.refl ∧ q = Dinf.refl ∧ a ~ b ∈ₚ T
  sym := ⟨fun _ _ ⟨hp, hq, r⟩ => ⟨hq, hp, r⟩⟩
  tra := ⟨fun _ _ _ ⟨hp, _, r⟩ ⟨_, hq, _⟩ => ⟨hp, hq, r⟩⟩

@[expose]
public def TopRel : PER D∞ where
  rel p q := p = Dinf.star ∧ q = Dinf.star
  sym := ⟨fun _ _ ⟨hp, hq⟩ => ⟨hq, hp⟩⟩
  tra := ⟨fun _ _ _ ⟨hp, _⟩ ⟨_, hq⟩ => ⟨hp, hq⟩⟩

@[expose]
public def NeRel : PER D∞ where
  rel p q := p = Dinf.ne ∧ q = Dinf.ne
  sym := ⟨fun _ _ ⟨hp, hq⟩ => ⟨hq, hp⟩⟩
  tra := ⟨fun _ _ _ ⟨hp, _⟩ ⟨_, hq⟩ => ⟨hp, hq⟩⟩

@[expose]
public def PER.addNe (R : PER D∞) : PER D∞ where
  rel x y := x ~ y ∈ₚ R ∨ (x = Dinf.ne ∧ y = Dinf.ne)
  sym := ⟨fun _ _ h => h.imp R.symm fun ⟨hx, hy⟩ => ⟨hy, hx⟩⟩
  tra := by
    constructor
    rintro _ _ _ (h | ⟨rfl, rfl⟩) (h' | ⟨hy, rfl⟩)
    · exact .inl (R.trans h h')
    · exact .inl (hy ▸ h)
    · exact .inl h'
    · exact .inr ⟨rfl, rfl⟩

@[expose]
public def PER.mixNe (R : PER D∞) : PER D∞ where
  rel x y := (x ~ x ∈ₚ R ∨ x = Dinf.ne) ∧ (y ~ y ∈ₚ R ∨ y = Dinf.ne)
  sym := ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
  tra := ⟨fun _ _ _ h h' => ⟨h.1, h'.2⟩⟩

public theorem PiRel.congr (hfib : ∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → F a₁ = F' a₁) :
    PiRel ap A F = PiRel ap A F' := by
  ext f g
  constructor
  · intro h a₁ a₂ r
    simpa [← hfib a₁ a₂ r] using h a₁ a₂ r
  · intro h a₁ a₂ r
    simpa [hfib a₁ a₂ r] using h a₁ a₂ r

public theorem SigmaRel.congr (hfib : ∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → F a₁ = F' a₁) :
    SigmaRel p₁ p₂ A F = SigmaRel p₁ p₂ A F' := by
  ext p q
  constructor
  · rintro ⟨r, x⟩
    exact ⟨r, by simpa [← hfib _ _ r] using x⟩
  · rintro ⟨r, x⟩
    exact ⟨r, by simpa [hfib _ _ r] using x⟩

public theorem IdRel.congr (ha : a ~ a' ∈ₚ T) (hb : b ~ b' ∈ₚ T) :
    IdRel T a b = IdRel T a' b' := by
  ext p q
  constructor
  · rintro ⟨hp, hq, r⟩
    exact ⟨hp, hq, T.trans (T.symm ha) (T.trans r hb)⟩
  · rintro ⟨hp, hq, r⟩
    exact ⟨hp, hq, T.trans ha (T.trans r (T.symm hb))⟩

public structure Decoding where
  rel : Nat → D∞ → D∞ → PER D∞ → Prop
  symm : rel ℓ t₁ t₂ τ → rel ℓ t₂ t₁ τ
  left_eq : rel ℓ t₁ t₂ τ → rel ℓ' t₁ t₂' τ' → τ = τ'

@[expose]
public def Decoding.per (dec : Decoding) (t₁ t₂ : D∞) : PER D∞ where
  rel x y := ∃ ℓ τ, dec.rel ℓ t₁ t₂ τ ∧ x ~ y ∈ₚ τ
  sym := ⟨fun _ _ ⟨ℓ, τ, h, r⟩ => ⟨ℓ, τ, h, τ.symm r⟩⟩
  tra := ⟨fun _ _ _ ⟨ℓ, τ, h, r⟩ ⟨_, _, h', r'⟩ => by
    obtain rfl := dec.left_eq h h'
    exact ⟨ℓ, τ, h, τ.trans r r'⟩⟩

public theorem Decoding.per_eq (dec : Decoding) (h : dec.rel ℓ t₁ t₂ τ) : dec.per t₁ t₂ = τ := by
  ext x y
  constructor
  · rintro ⟨_, _, h', r⟩
    simpa [dec.left_eq h h'] using r
  · exact fun r => ⟨ℓ, τ, h, r⟩

public theorem Decoding.per_left (dec : Decoding) (h : dec.rel ℓ t₁ t₂ τ)
    (h' : dec.rel ℓ' t₁ t₂' τ') : dec.per t₁ t₂ = dec.per t₁ t₂' := by
  simp [dec.per_eq h, dec.per_eq h', dec.left_eq h h']

public theorem Decoding.per_right (dec : Decoding) (h : dec.rel ℓ t₁ t₂ τ)
    (h' : dec.rel ℓ' t₁' t₂ τ') : dec.per t₁ t₂ = dec.per t₁' t₂ := by
  simp [dec.per_eq h, dec.per_eq h', dec.left_eq (dec.symm h) (dec.symm h')]

@[expose]
public def Decoding.Decodes (dec : Decoding) (A : PER D∞) (U₁ U₂ : D∞ → D∞) : Prop :=
  ∀ a₁ a₂, a₁ ~ a₂ ∈ₚ A → ∃ ℓ τ, dec.rel ℓ (U₁ a₁) (U₂ a₂) τ

@[expose]
public def Decoding.Decodes.fam {dec : Decoding} (h : dec.Decodes A U₁ U₂) : A →ₚ PER D∞ where
  toFun a := dec.per (U₁ a) (U₂ a)
  respCarrier _ _ _ := rfl
  respRelation _ _ r := by
    obtain ⟨_, _, d₁⟩ := h _ _ (A.refl_left r)
    obtain ⟨_, _, d⟩ := h _ _ r
    obtain ⟨_, _, d₂⟩ := h _ _ (A.refl_right r)
    exact (dec.per_left d₁ d).trans (dec.per_right d d₂)

public theorem Decoding.Decodes.fib_eq {dec : Decoding} (h : dec.Decodes A U₁ U₂)
    (r : a₁ ~ a₂ ∈ₚ A) (d : dec.rel ℓ (U₁ a₁) (U₂ a₂) τ) : h.fam a₁ = τ := by
  obtain ⟨_, _, d'⟩ := h _ _ (A.refl_left r)
  exact (dec.per_left d' d).trans (dec.per_eq d)

public theorem Decoding.Decodes.shift {dec : Decoding} (h : dec.Decodes A U₁ U₂)
    (r : a₁ ~ a₂ ∈ₚ A) (r' : a₁ ~ a₂' ∈ₚ A) (r₀ : a₀ ~ a₂' ∈ₚ A) :
    dec.per (U₁ a₁) (U₂ a₂) = dec.per (U₁ a₀) (U₂ a₂') := by
  obtain ⟨_, _, d⟩ := h _ _ r
  obtain ⟨_, _, d'⟩ := h _ _ r'
  obtain ⟨_, _, d₀⟩ := h _ _ r₀
  simp [dec.per_left d d', dec.per_right d' d₀]

@[expose]
public def Decoding.recFam (dec : Decoding) {I : PER D∞} (Fx : I →ₚ PER D∞) (o : ι)
    (P r : ι → D∞ → D∞ → D∞)
    (hP : ∀ a b i i' v v', i ~ i' ∈ₚ I → v ~ v' ∈ₚ Fx i →
      ∃ k R, dec.rel k (P a i v) (P b i' v') R) :
    I →ₚ PER D∞ where
  toFun i :=
    { rel v v' := (v ~ v' ∈ₚ Fx i) ∧ ∀ a b i₀ i₁, i ~ i₀ ∈ₚ I → i ~ i₁ ∈ₚ I →
        r a i₀ v ~ r b i₁ v' ∈ₚ dec.per (P a i₀ v) (P b i₁ v')
      sym := ⟨fun v v' hv => ⟨(Fx i).symm hv.1, fun a b i₀ i₁ h₀ h₁ => by
        obtain ⟨_, _, d⟩ := hP b a i₁ i₀ _ _ (I.trans (I.symm h₁) h₀) (Fx.congr h₁ ▸ hv.1)
        simpa [dec.per_eq (dec.symm d)] using PER.symm _ (dec.per_eq d ▸ hv.2 b a i₁ i₀ h₁ h₀)⟩⟩
      tra := ⟨fun v v' v'' hv hv' => ⟨(Fx i).trans hv.1 hv'.1, fun a b i₀ i₁ h₀ h₁ => by
        obtain ⟨_, _, D₁⟩ := hP a o i₀ i _ _ (I.symm h₀) (Fx.congr h₀ ▸ hv.1)
        obtain ⟨_, _, D₂⟩ := hP o b i i₁ _ _ h₁ hv'.1
        obtain ⟨_, _, D₃⟩ := hP a b i₀ i₁ _ _ (I.trans (I.symm h₀) h₁)
          (Fx.congr h₀ ▸ (Fx i).trans hv.1 hv'.1)
        obtain rfl := dec.left_eq D₁ D₃
        obtain rfl := dec.left_eq (dec.symm D₁) D₂
        simpa [dec.per_eq D₃] using
          PER.trans _ (dec.per_eq D₁ ▸ hv.2 a o i₀ i h₀ (I.refl_left h₀))
            (dec.per_eq D₂ ▸ hv'.2 o b i i₁ (I.refl_left h₀) h₁)⟩⟩ }
  respCarrier _ _ _ := rfl
  respRelation _ _ hd := PER.ext <| funext₂ fun _ _ => propext
    ⟨fun ⟨x, y⟩ => ⟨by simpa [Fx.congr hd] using x,
      fun a b i₀ i₁ h₀ h₁ => y a b i₀ i₁ (I.trans hd h₀) (I.trans hd h₁)⟩,
    fun ⟨x, y⟩ => ⟨by simpa [Fx.congr hd] using x,
      fun a b i₀ i₁ h₀ h₁ => y a b i₀ i₁ (I.trans (I.symm hd) h₀) (I.trans (I.symm hd) h₁)⟩⟩

@[simp]
public theorem Polarity.mem_src_piRel (p : Polarity) {F₁ : A₁ →ₚ PER D∞} :
    x ~ y ∈ₚ p.src (PiRel ap A₀ F₀) (PiRel ap A₁ F₁) ↔
      ∀ z z', z ~ z' ∈ₚ p.src A₀ A₁ → ap x z ~ ap y z' ∈ₚ p.src (F₀ z) (F₁ z) := by
  cases p <;> rfl

@[simp]
public theorem Polarity.mem_src_sigmaRel (p : Polarity) {F₁ : A₁ →ₚ PER D∞} :
    x ~ y ∈ₚ p.src (SigmaRel π₁ π₂ A₀ F₀) (SigmaRel π₁ π₂ A₁ F₁) ↔
      π₁ x ~ π₁ y ∈ₚ p.src A₀ A₁ ∧ π₂ x ~ π₂ y ∈ₚ p.src (F₀ (π₁ x)) (F₁ (π₁ x)) := by
  cases p <;> rfl
