module

public import PositiveTT.OperationalSemantics.HeadReduction
public import PositiveTT.Structure.PER
public import PositiveTT.Typing.Typing
import PositiveTT.Typing.TypingProperties

namespace WeakHeadNormalization

@[expose]
public def Reduces (Δ : Sig s) (Ψ : Ctx s m) (A t v : Tm s m) : Prop :=
  (Δ ⊢ t ⟶ₕ* v) ∧ Δ ∣ Ψ ⊢ t ≡ v ∶ A

scoped notation:40 Δ:41 "∣" Ψ:41 "⊢" t:41 "⇘" v:41 "∶" A:41 => Reduces Δ Ψ A t v

public theorem Reduces.rfl (h : Δ ∣ Ψ ⊢ t ∶ A) : Δ ∣ Ψ ⊢ t ⇘ t ∶ A := ⟨.refl, h⟩

public theorem Reduces.step (h : Δ ∣ Ψ ⊢ t ≡ v ∶ A) (hs : Δ ⊢ t ⟶ₕ v) : Δ ∣ Ψ ⊢ t ⇘ v ∶ A :=
  ⟨.single hs, h⟩

public theorem Reduces.trans (h₁ : Δ ∣ Ψ ⊢ t₁ ⇘ t₂ ∶ A) (h₂ : Δ ∣ Ψ ⊢ t₂ ⇘ t₃ ∶ A) :
    Δ ∣ Ψ ⊢ t₁ ⇘ t₃ ∶ A :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

public theorem Reduces.confluent (h₁ : Δ ∣ Ψ ⊢ t ⇘ v ∶ A) (h₂ : Δ ∣ Ψ ⊢ t ⇘ u ∶ A) (hv : v.IsWhnf) :
    Δ ∣ Ψ ⊢ u ⇘ v ∶ A :=
  ⟨h₁.1.confluent h₂.1 hv, h₂.2.symm.trans h₁.2⟩

public theorem Reduces.conv (h : Δ ∣ Ψ ⊢ t ⇘ v ∶ A) (hA : Δ ∣ Ψ ⊢ A ≡ B ∶ 𝓤 ℓ) :
    Δ ∣ Ψ ⊢ t ⇘ v ∶ B :=
  ⟨h.1, h.2.conv hA⟩

public theorem Reduces.cumul (h : Δ ∣ Ψ ⊢ t ⇘ v ∶ 𝓤 ℓ) (hl : ℓ ≤ ℓ') : Δ ∣ Ψ ⊢ t ⇘ v ∶ 𝓤 ℓ' :=
  ⟨h.1, h.2.cumul hl⟩

public theorem Reduces.app (h : Δ ∣ Ψ ⊢ f ⇘ f' ∶ Π̶ τ υ) (ha : Δ ∣ Ψ ⊢ a ∶ τ) :
    Δ ∣ Ψ ⊢ f a ⇘ f' a ∶ υ [/ a ] :=
  ⟨h.1.lift (Tm.app · a) fun _ _ => .appFun, .app h.2 ha⟩

public theorem Reduces.fst (h : Δ ∣ Ψ ⊢ p ⇘ p' ∶ Σ̶ τ υ) : Δ ∣ Ψ ⊢ pr₁ p ⇘ pr₁ p' ∶ τ :=
  ⟨h.1.lift pr₁ fun _ _ => .fst, .fst h.2⟩

public theorem Reduces.snd (h : Δ ∣ Ψ ⊢ p ⇘ p' ∶ Σ̶ τ υ) : Δ ∣ Ψ ⊢ pr₂ p ⇘ pr₂ p' ∶ υ [/ pr₁ p ] :=
  ⟨h.1.lift pr₂ fun _ _ => .snd, .snd h.2⟩

public theorem Reduces.topElim (hC : Δ ∣ Ψ ∷ ⊤̶ ⊢ C ∶ 𝓤 ℓ) (hd : Δ ∣ Ψ ⊢ d ∶ C [/ ⋆ ])
    (e : Δ ∣ Ψ ⊢ C [/ ⋆ ] ≡ C [/ t ] ∶ 𝓤 ℓ) (h : Δ ∣ Ψ ⊢ t ⇘ v ∶ ⊤̶) (hv : v = ⋆ ∨ v.Neutral) :
    Δ ∣ Ψ ⊢ Tm.topElim d t ⇘ d ∶ C [/ t ] := by
  refine ⟨.tail (h.1.lift (Tm.topElim d) fun _ _ => .topElimTarget) ?_,
    (DefEq.topElim hC hd (.topη h.2.wf_left)).trans ((DefEq.topβ hC hd).conv e)⟩
  rcases hv with rfl | hv
  · exact .topElimStar d
  · exact .topElimNe hv

public theorem Reduces.j (hC : Δ ∣ Ψ ∷ τ ∷ Id ⇡ τ ⇡ a # 0 ⊢ C ∶ 𝓤 ℓ)
    (hd : Δ ∣ Ψ ⊢ d ∶ C [/ a , refl ]) (h : Δ ∣ Ψ ⊢ p ⇘ p' ∶ Id τ a b) :
    Δ ∣ Ψ ⊢ J d p ⇘ J d p' ∶ C [/ b , p ] :=
  ⟨h.1.lift (J d) fun _ _ => .jPath, .j hC hd h.2⟩

public theorem Reduces.elim (hP : Δ ∣ Ψ ∷ Δ[c].indexTy ∷ μ c # 0 ⊢ P ∶ 𝓤 ℓ)
    (he : ∀ k, Δ ∣ Ψ ∷ Δ[c].indexTy ∷ (Δ[c].body k [/ ⇡ (Δ[c].total P) , # 0 ]) ⊢ e k ∶ Δ[c].methodTy k P)
    (hi : Δ ∣ Ψ ⊢ i ∶ Δ[c].indexTy) (h : Δ ∣ Ψ ⊢ t ⇘ t' ∶ μ c i) :
    Δ ∣ Ψ ⊢ Tm.elim c Δ[c].arity e i t ⇘ Tm.elim c Δ[c].arity e i t' ∶ P [/ i , t ] :=
  ⟨h.1.lift (Tm.elim c Δ[c].arity e i) fun _ _ => .elimTarget, .elim hP he hi h.2⟩

@[expose]
public def Whnf (Δ : Sig s) (Ψ : Ctx s m) (A t : Tm s m) : Prop :=
  ∃ v, (Δ ∣ Ψ ⊢ t ⇘ v ∶ A) ∧ v.IsWhnf

scoped notation:40 Δ:41 "∣" Ψ:41 "⊢" t:41 "⇓" "∶" A:41 => Whnf Δ Ψ A t

public theorem Whnf.intro (h : Δ ∣ Ψ ⊢ t ∶ A) (i : t.IsIntro) :
    Δ ∣ Ψ ⊢ t ⇓ ∶ A :=
  ⟨t, .rfl h, .inl i⟩

public theorem Whnf.neutral (h : Δ ∣ Ψ ⊢ t ∶ A) (n : t.Neutral) : Δ ∣ Ψ ⊢ t ⇓ ∶ A :=
  ⟨t, .rfl h, .inr n⟩

public theorem Whnf.conv (h : Δ ∣ Ψ ⊢ t ⇓ ∶ A) (hA : Δ ∣ Ψ ⊢ A ≡ B ∶ 𝓤 ℓ) : Δ ∣ Ψ ⊢ t ⇓ ∶ B :=
  h.imp fun _ h => ⟨h.1.conv hA, h.2⟩

public theorem Whnf.expand (hx : Δ ∣ Ψ ⊢ x ⇘ x' ∶ A) (h : Δ ∣ Ψ ⊢ x' ⇓ ∶ A) : Δ ∣ Ψ ⊢ x ⇓ ∶ A :=
  h.imp fun _ h => ⟨hx.trans h.1, h.2⟩

public theorem Whnf.reduce (hx : Δ ∣ Ψ ⊢ x ⇘ x' ∶ A) (h : Δ ∣ Ψ ⊢ x ⇓ ∶ A) : Δ ∣ Ψ ⊢ x' ⇓ ∶ A :=
  h.imp fun _ h => ⟨h.1.confluent hx h.2, h.2⟩

public structure WhnfEq (Δ : Sig s) (Ψ : Ctx s m) (A x y : Tm s m) : Prop where
  eq : Δ ∣ Ψ ⊢ x ≡ y ∶ A
  left : Δ ∣ Ψ ⊢ x ⇓ ∶ A
  right : Δ ∣ Ψ ⊢ y ⇓ ∶ A

scoped notation:40 Δ:41 "∣" Ψ:41 "⊢" x:41 "≡ₕ" y:41 "∶" A:41 => WhnfEq Δ Ψ A x y

public theorem WhnfEq.symm (h : Δ ∣ Ψ ⊢ x ≡ₕ y ∶ A) :
    Δ ∣ Ψ ⊢ y ≡ₕ x ∶ A :=
  ⟨h.eq.symm, h.right, h.left⟩

public theorem WhnfEq.trans (h : Δ ∣ Ψ ⊢ x ≡ₕ y ∶ A) (h' : Δ ∣ Ψ ⊢ y ≡ₕ z ∶ A) :
    Δ ∣ Ψ ⊢ x ≡ₕ z ∶ A :=
  ⟨h.eq.trans h'.eq, h.left, h'.right⟩

public theorem WhnfEq.conv (h : Δ ∣ Ψ ⊢ x ≡ₕ y ∶ A) (hA : Δ ∣ Ψ ⊢ A ≡ B ∶ 𝓤 ℓ) :
    Δ ∣ Ψ ⊢ x ≡ₕ y ∶ B :=
  ⟨h.eq.conv hA, h.left.conv hA, h.right.conv hA⟩

public theorem WhnfEq.expand (hx : Δ ∣ Ψ ⊢ x ⇘ x' ∶ A) (h : Δ ∣ Ψ ⊢ x' ≡ₕ y ∶ A) :
    Δ ∣ Ψ ⊢ x ≡ₕ y ∶ A :=
  ⟨hx.2.trans h.eq, h.left.expand hx, h.right⟩

public theorem WhnfEq.reduce (hx : Δ ∣ Ψ ⊢ x ⇘ x' ∶ A) (h : Δ ∣ Ψ ⊢ x ≡ₕ y ∶ A) :
    Δ ∣ Ψ ⊢ x' ≡ₕ y ∶ A :=
  ⟨hx.2.symm.trans h.eq, h.left.reduce hx, h.right⟩

public theorem WhnfEq.intro (h : Δ ∣ Ψ ⊢ x ≡ y ∶ A) (hx : x.IsIntro) (hy : y.IsIntro) :
    Δ ∣ Ψ ⊢ x ≡ₕ y ∶ A :=
  ⟨h, .intro h.wf_left hx, .intro h.wf_right hy⟩

public theorem WhnfEq.neutral (h : Δ ∣ Ψ ⊢ x ≡ y ∶ A) (hx : x.Neutral) (hy : y.Neutral) :
    Δ ∣ Ψ ⊢ x ≡ₕ y ∶ A :=
  ⟨h, .neutral h.wf_left hx, .neutral h.wf_right hy⟩

public structure Saturated (Δ : Sig s) (Ψ : Ctx s m) (A : Tm s m) (R : PER (Tm s m)) : Prop where
  escape : x ~ y ∈ₚ R → Δ ∣ Ψ ⊢ x ≡ y ∶ A
  expand : (Δ ∣ Ψ ⊢ x ⇘ x' ∶ A) → x' ~ y ∈ₚ R → x ~ y ∈ₚ R
  reduce : (Δ ∣ Ψ ⊢ x ⇘ x' ∶ A) → x ~ y ∈ₚ R → x' ~ y ∈ₚ R
  whnf : x ~ y ∈ₚ R → (Δ ∣ Ψ ⊢ x ⇓ ∶ A)
  neutral : (Δ ∣ Ψ ⊢ x ≡ y ∶ A) → x.Neutral → y.Neutral → x ~ y ∈ₚ R

public theorem Saturated.conv (h : Saturated Δ Ψ A R) (hA : Δ ∣ Ψ ⊢ A ≡ B ∶ 𝓤 ℓ) :
    Saturated Δ Ψ B R :=
  ⟨fun r => (h.escape r).conv hA, fun hx => h.expand (hx.conv hA.symm),
    fun hx => h.reduce (hx.conv hA.symm), fun r => (h.whnf r).conv hA,
    fun e => h.neutral (e.conv hA.symm)⟩

public theorem Saturated.expand₂ (h : Saturated Δ Ψ A R) (hx : Δ ∣ Ψ ⊢ x ⇘ x' ∶ A)
    (hy : Δ ∣ Ψ ⊢ y ⇘ y' ∶ A)
    (r : x' ~ y' ∈ₚ R) : x ~ y ∈ₚ R :=
  h.expand hx (R.symm (h.expand hy (R.symm r)))

@[expose]
public def ValRel (Δ : Sig s) (Ψ : Ctx s m) (H : Tm s m) (V : PER (Tm s m)) : PER (Tm s m) where
  rel x y := ∃ v w, (Δ ∣ Ψ ⊢ x ⇘ v ∶ H) ∧ (Δ ∣ Ψ ⊢ y ⇘ w ∶ H) ∧ (Δ ∣ Ψ ⊢ v ≡ w ∶ H) ∧
    (v.IsIntro ∧ w.IsIntro ∧ v ~ w ∈ₚ V ∨ v.Neutral ∧ w.Neutral)
  sym := ⟨fun _ _ ⟨v, w, hx, hy, h, r⟩ => ⟨w, v, hy, hx, h.symm,
    r.imp (fun ⟨iv, iw, r⟩ => ⟨iw, iv, V.symm r⟩) And.symm⟩⟩
  tra := ⟨fun _ _ _ ⟨v, w, hx, hy, h, r⟩ ⟨_, w', hy', hz, h', r'⟩ => by
    obtain rfl := hy.1.whnf_unique hy'.1 (r.imp (·.2.1) And.right) (r'.imp And.left And.left)
    refine ⟨v, w', hx, hz, h.trans h', ?_⟩
    rcases r with ⟨iv, iw, r⟩ | ⟨nv, nw⟩ <;> rcases r' with ⟨iw', iz, r'⟩ | ⟨nw', nz⟩
    · exact .inl ⟨iv, iz, V.trans r r'⟩
    · exact (nw'.not_intro iw).elim
    · exact (nw.not_intro iw').elim
    · exact .inr ⟨nv, nz⟩⟩

@[expose]
public def TopRel (Δ : Sig s) (Ψ : Ctx s m) : PER (Tm s m) where
  rel x y := (∃ v, (Δ ∣ Ψ ⊢ x ⇘ v ∶ ⊤̶) ∧ (v = ⋆ ∨ v.Neutral)) ∧
    ∃ w, (Δ ∣ Ψ ⊢ y ⇘ w ∶ ⊤̶) ∧ (w = ⋆ ∨ w.Neutral)
  sym := ⟨fun _ _ => And.symm⟩
  tra := ⟨fun _ _ _ h h' => ⟨h.1, h'.2⟩⟩

@[expose]
public def PiRel (Δ : Sig s) (Ψ : Ctx s m) (H : Tm s m) (A : PER (Tm s m)) (F : A →ₚ PER (Tm s m)) :
    PER (Tm s m) where
  rel f g := (Δ ∣ Ψ ⊢ f ≡ₕ g ∶ H) ∧ ∀ a b, a ~ b ∈ₚ A → f a ~ g b ∈ₚ F a
  sym := ⟨fun _ _ ⟨h, r⟩ => ⟨h.symm, fun a b x =>
     F.congr (A.symm x) ▸ (F b).symm (r b a (A.symm x))⟩⟩
  tra := ⟨fun _ _ _ ⟨h, r⟩ ⟨h', r'⟩ => ⟨h.trans h', fun a b x =>
    (F a).trans (r a b x) (F.congr x ▸ r' b b (A.refl_right x))⟩⟩

@[expose]
public def SigmaRel (Δ : Sig s) (Ψ : Ctx s m) (H : Tm s m) (A : PER (Tm s m))
    (F : A →ₚ PER (Tm s m)) :
    PER (Tm s m) where
  rel p q := (Δ ∣ Ψ ⊢ p ≡ₕ q ∶ H) ∧ pr₁ p ~ pr₁ q ∈ₚ A ∧ pr₂ p ~ pr₂ q ∈ₚ F (pr₁ p)
  sym := ⟨fun _ _ ⟨h, r₁, r₂⟩ => ⟨h.symm, A.symm r₁, F.congr r₁ ▸ (F _).symm r₂⟩⟩
  tra := ⟨fun _ _ _ ⟨h, r₁, r₂⟩ ⟨h', r₁', r₂'⟩ =>
    ⟨h.trans h', A.trans r₁ r₁', (F _).trans r₂ (F.congr r₁ ▸ r₂')⟩⟩

@[expose]
public def Single (v : Tm s m) (p : Prop) : PER (Tm s m) where
  rel x y := x = v ∧ y = v ∧ p
  sym := ⟨fun _ _ ⟨hx, hy, h⟩ => ⟨hy, hx, h⟩⟩
  tra := ⟨fun _ _ _ ⟨hx, _, h⟩ ⟨_, hy, _⟩ => ⟨hx, hy, h⟩⟩

public theorem ValRel.congr (h : Δ ∣ Ψ ⊢ H ≡ H' ∶ 𝓤 ℓ) : ValRel Δ Ψ H V = ValRel Δ Ψ H' V := by
  ext x y
  exact ⟨fun ⟨v, w, hx, hy, e, r⟩ => ⟨v, w, hx.conv h, hy.conv h, e.conv h, r⟩,
    fun ⟨v, w, hx, hy, e, r⟩ => ⟨v, w, hx.conv h.symm, hy.conv h.symm, e.conv h.symm, r⟩⟩

public theorem ValRel.mono (h : V ≤ V') : ValRel Δ Ψ H V ≤ ValRel Δ Ψ H V' :=
  fun _ _ ⟨v, w, hx, hy, e, r⟩ => ⟨v, w, hx, hy, e, r.imp_left fun ⟨iv, iw, r⟩ => ⟨iv, iw, h r⟩⟩

public theorem PiRel.congr {A : PER (Tm s m)} {F F' : A →ₚ PER (Tm s m)}
    (h : Δ ∣ Ψ ⊢ H ≡ H' ∶ 𝓤 ℓ) (hF : ∀ a b, a ~ b ∈ₚ A → F a = F' a) :
    PiRel Δ Ψ H A F = PiRel Δ Ψ H' A F' := by
  ext f g
  exact ⟨fun ⟨e, r⟩ => ⟨e.conv h, fun a b x => hF a b x ▸ r a b x⟩,
    fun ⟨e, r⟩ => ⟨e.conv h.symm, fun a b x => hF a b x ▸ r a b x⟩⟩

public theorem SigmaRel.congr {A : PER (Tm s m)} {F F' : A →ₚ PER (Tm s m)}
    (h : Δ ∣ Ψ ⊢ H ≡ H' ∶ 𝓤 ℓ) (hF : ∀ a b, a ~ b ∈ₚ A → F a = F' a) :
    SigmaRel Δ Ψ H A F = SigmaRel Δ Ψ H' A F' := by
  ext p q
  exact ⟨fun ⟨e, r₁, r₂⟩ => ⟨e.conv h, r₁, hF _ _ r₁ ▸ r₂⟩,
    fun ⟨e, r₁, r₂⟩ => ⟨e.conv h.symm, r₁, hF _ _ r₁ ▸ r₂⟩⟩

public theorem ValRel.saturated : Saturated Δ Ψ H (ValRel Δ Ψ H V) where
  escape := fun ⟨_, _, hx, hy, h, _⟩ => hx.2.trans (h.trans hy.2.symm)
  expand := fun hx ⟨v, w, hv, hw⟩ => ⟨v, w, hx.trans hv, hw⟩
  reduce := fun hx ⟨v, w, hv, hw, h, r⟩ =>
    ⟨v, w, hv.confluent hx (r.imp And.left And.left), hw, h, r⟩
  whnf := fun ⟨v, _, hv, _, _, r⟩ => ⟨v, hv, r.imp And.left And.left⟩
  neutral h nx ny := ⟨_, _, .rfl h.wf_left, .rfl h.wf_right, h, .inr ⟨nx, ny⟩⟩

public theorem TopRel.saturated : Saturated Δ Ψ ⊤̶ (TopRel Δ Ψ) where
  escape := fun ⟨⟨_, hx, _⟩, _, hy, _⟩ =>
    (DefEq.topη hx.2.wf_left).trans (.symm (.topη hy.2.wf_left))
  expand := fun hx ⟨⟨v, hv, i⟩, hy⟩ => ⟨⟨v, hx.trans hv, i⟩, hy⟩
  reduce := fun hx ⟨⟨v, hv, i⟩, hy⟩ =>
    ⟨⟨v, hv.confluent hx (i.imp_left (by rintro rfl; exact .star)), i⟩, hy⟩
  whnf := fun ⟨⟨v, hv, i⟩, _⟩ => ⟨v, hv, i.imp_left (by rintro rfl; exact .star)⟩
  neutral h nx ny := ⟨⟨_, .rfl h.wf_left, .inr nx⟩, _, .rfl h.wf_right, .inr ny⟩

public theorem PiRel.saturated {A : PER (Tm s m)} {F : A →ₚ PER (Tm s m)} (hA : Saturated Δ Ψ τ A)
    (hF : ∀ a b, a ~ b ∈ₚ A → Saturated Δ Ψ (υ [/ a ]) (F a)) :
    Saturated Δ Ψ (Π̶ τ υ) (PiRel Δ Ψ (Π̶ τ υ) A F) where
  escape r := r.1.eq
  expand hx r := ⟨r.1.expand hx, fun a b x =>
    (hF a b x).expand (hx.app (hA.escape (A.refl_left x))) (r.2 a b x)⟩
  reduce hx r := ⟨r.1.reduce hx, fun a b x =>
    (hF a b x).reduce (hx.app (hA.escape (A.refl_left x))) (r.2 a b x)⟩
  whnf r := r.1.left
  neutral h nx ny := ⟨.neutral h nx ny, fun a b x =>
    (hF a b x).neutral (.app h (hA.escape x)) nx.app ny.app⟩

public theorem SigmaRel.saturated {A : PER (Tm s m)} {F : A →ₚ PER (Tm s m)}
    (hA : Saturated Δ Ψ τ A)
    (hF : ∀ a b, a ~ b ∈ₚ A → Saturated Δ Ψ (υ [/ a ]) (F a)) :
    Saturated Δ Ψ (Σ̶ τ υ) (SigmaRel Δ Ψ (Σ̶ τ υ) A F) where
  escape r := r.1.eq
  expand hx r :=
    have r₁ := hA.expand hx.fst r.2.1
    ⟨r.1.expand hx, r₁, (hF _ _ r₁).expand hx.snd
      (F.congr (hA.expand hx.fst (A.refl_left r.2.1)) ▸ r.2.2)⟩
  reduce hx r :=
    have r₁ := hA.reduce hx.fst (A.refl_left r.2.1)
    ⟨r.1.reduce hx, hA.reduce hx.fst r.2.1,
      F.congr r₁ ▸ (hF _ _ r.2.1).reduce hx.snd r.2.2⟩
  whnf r := r.1.left
  neutral h nx ny :=
    have r₁ := hA.neutral (.fst h) nx.fst ny.fst
    ⟨.neutral h nx ny, r₁, (hF _ _ r₁).neutral (.snd h) nx.snd ny.snd⟩

end WeakHeadNormalization
