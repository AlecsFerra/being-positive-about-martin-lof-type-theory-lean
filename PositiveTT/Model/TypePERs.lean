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

@[expose]
public def Sig.mixFam {I : PER D∞} (T : I →ₚ PER D∞) (L : D∞ →ₛ D∞ →ₛ D∞) : I →ₚ PER D∞ where
  toFun d :=
    { rel x y := ∀ d₀ d₁, d ~ d₀ ∈ₚ I → d ~ d₁ ∈ₚ I → L d₀ x ~ L d₁ y ∈ₚ T d
      sym := ⟨fun _ _ h d₀ d₁ h₀ h₁ => (T d).symm (h d₁ d₀ h₁ h₀)⟩
      tra := ⟨fun _ _ _ h h' d₀ d₁ h₀ h₁ =>
        (T d).trans (h d₀ d h₀ (I.refl_left h₀)) (h' d d₁ (I.refl_left h₀) h₁)⟩ }
  respCarrier _ _ _ := rfl
  respRelation _ _ hd := by
    have e : T _ = T _ := T.respRelation _ _ hd
    show _ = _
    ext x y
    constructor
    · intro h d₀ d₁ h₀ h₁
      simpa [e] using h d₀ d₁ (I.trans hd h₀) (I.trans hd h₁)
    · intro h d₀ d₁ h₀ h₁
      simpa [e] using h d₀ d₁ (I.trans (I.symm hd) h₀) (I.trans (I.symm hd) h₁)
