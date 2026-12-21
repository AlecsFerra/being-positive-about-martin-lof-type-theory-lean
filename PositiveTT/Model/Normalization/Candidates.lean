module

public import PositiveTT.Domains.Dinf
public import PositiveTT.OperationalSemantics.Reduction
import PositiveTT.OperationalSemantics.ReductionProperties

namespace Normalization

open Normalization

noncomputable section

@[expose]
public def Shape (R : Tm s m → D n → Prop) : Tm s m → D (n + 1) → Prop
  | .u ℓ, x => Approx.tag x = some (.univ ℓ)
  | .pi _ _, x => Approx.tag x = some .pi
  | .lam _ b, x => Approx.tag x = some .lam ∧
      ∀ a e, R a e → R (b [/ a ]) (Approx.getW .lam ⟨0, by decide⟩ x e)
  | .sigma _ _, x => Approx.tag x = some .sigma
  | .pair _ a b, x => Approx.tag x = some .pair ∧
      R a (Approx.getV .pair ⟨0, by decide⟩ x) ∧ R b (Approx.getV .pair ⟨1, by decide⟩ x)
  | .id _ _ _, x => Approx.tag x = some .id
  | .refl _ _, x => Approx.tag x = some .refl
  | .top, x => Approx.tag x = some .top
  | .star, x => Approx.tag x = some .star
  | .mu c _, x => Approx.tag x = some (.mu c)
  | .ctor c k _ u, x => Approx.tag x = some (.inj c k) ∧ R u (Approx.getV (.inj c k) ⟨0, Nat.one_pos⟩ x)
  | _, _ => True

@[expose]
public def CandAt (Δ : Sig s) : (n : Nat) → Tm s m → D n → Prop
  | 0, _, _ => True
  | n + 1, t, x => x = ⊥ ∨ SN Δ t ∧ ∀ t', Δ ⊢ t ⟶* t' → Shape (CandAt Δ n) t' x

@[expose]
public def Cand (Δ : Sig s) (t : Tm s m) (d : D∞) : Prop := ∀ n, CandAt Δ n t (d.approx n)

section
set_option hygiene false

scoped notation:40 Δ:41 "⊢" t:41 "⊩" d:41 => Cand Δ t d

end

@[expose]
public def Tm.ne : Tm s n := pr₁ ⋆

theorem Shape.of_not_intro {R : Tm s m → D n → Prop} (h : ¬ t.IsIntro) : Shape R t x := by
  cases t
  all_goals first | exact absurd (by constructor) h | exact True.intro

theorem Shape.imap {R : Tm s m → D n → Prop} {R' : Tm s m → D n' → Prop}
    (f : D n →ₛ D n') (g : D n' →ₛ D n) (hf : ∀ a e, R a e → R' a (f e))
    (hg : ∀ a e, R' a e → R a (g e)) (h : Shape R t x) : Shape R' t (Approx.imap f g x) := by
  cases x with
  | bot => cases t <;> simp_all [Shape, Approx.tag]
  | op τ v w =>
    cases t <;> simp [Shape, Approx.tag] at h ⊢
    case lam b =>
      obtain ⟨rfl, h⟩ := h
      exact ⟨rfl, fun a e hae => by simpa [List.Vector.get_map] using hf _ _ (h a _ (hg a e hae))⟩
    case pair υ a b =>
      obtain ⟨rfl, ha, hb⟩ := h
      exact ⟨rfl, by simpa [List.Vector.get_map] using hf _ _ ha,
        by simpa [List.Vector.get_map] using hf _ _ hb⟩
    case ctor k ix u =>
      obtain ⟨rfl, hu⟩ := h
      exact ⟨rfl, by simpa [List.Vector.get_map] using hf _ _ hu⟩
    all_goals exact h

theorem Shape.of_isLUB {R : Tm s m → D n → Prop}
    (hR : ∀ a (S : Set (D n)) y, DirectedOn (· ≤ ·) S → IsLUB S y → (∀ z ∈ S, R a z) → R a y)
    {S : Set (D (n + 1))} (hd : DirectedOn (· ≤ ·) S) (hx : IsLUB S (.op τ v w))
    (h₀ : Approx.op τ v₀ w₀ ∈ S) (h : ∀ v' w', Approx.op τ v' w' ∈ S → Shape R t (.op τ v' w')) :
    Shape R t (.op τ v w) := by
  have h₀' := h _ _ h₀
  cases t <;> simp [Shape, Approx.tag] at h₀' h ⊢
  case lam b =>
    obtain ⟨rfl, -⟩ := h₀'
    refine ⟨by simp, fun a e hae => ?_⟩
    simp [Approx.getW] at h ⊢
    refine hR _ _ _ (Approx.directedOn_proj_w hd _ _ e) (Approx.isLUB_proj_w hd hx _ e) ?_
    rintro _ ⟨v', w', hm, rfl⟩
    exact h v' w' hm a e hae
  case pair υ a b =>
    obtain ⟨rfl, -⟩ := h₀'
    simp [Approx.getV] at h ⊢
    refine ⟨?_, ?_⟩
    · refine hR _ _ _ (Approx.directedOn_proj_v hd _ _) (Approx.isLUB_proj_v hx _) ?_
      rintro _ ⟨v', w', hm, rfl⟩
      exact (h v' w' hm).1
    · refine hR _ _ _ (Approx.directedOn_proj_v hd _ _) (Approx.isLUB_proj_v hx _) ?_
      rintro _ ⟨v', w', hm, rfl⟩
      exact (h v' w' hm).2
  case ctor k ix u =>
    obtain ⟨rfl, -⟩ := h₀'
    simp [Approx.getV] at h ⊢
    refine hR _ _ _ (Approx.directedOn_proj_v hd _ _) (Approx.isLUB_proj_v hx _) ?_
    rintro _ ⟨v', w', hm, rfl⟩
    exact h v' w' hm
  all_goals exact h₀'

theorem CandAt.steps (h : CandAt Δ n t x) (ht : Δ ⊢ t ⟶* t') : CandAt Δ n t' x := by
  cases n with
  | zero => trivial
  | succ n => exact h.imp_right fun ⟨hsn, hs⟩ => ⟨hsn.steps ht, fun _ h' => hs _ (ht.trans h')⟩

theorem CandAt.expand (hi : ¬ t.IsIntro) (hsn : SN Δ t)
    (h : ∀ t', Δ ⊢ t ⟶ t' → CandAt Δ n t' x) : CandAt Δ n t x := by
  cases n with
  | zero => trivial
  | succ n =>
    by_cases hx : x = ⊥
    · exact .inl hx
    refine .inr ⟨hsn, fun t'' hs => ?_⟩
    rcases Steps.head_cases hs with rfl | ⟨t', h₁, h₂⟩
    · exact Shape.of_not_intro hi
    · exact ((h t' h₁).resolve_left hx).2 _ h₂

theorem CandAt.shift : (n m : Nat) → {t : Tm s k} → {x : D n} → CandAt Δ n t x →
    CandAt Δ m t (D.shift n m x)
  | _, 0, _, _, _ => trivial
  | 0, m + 1, _, _, _ => .inl (by rw [D.shift]; rfl)
  | n + 1, m + 1, _, x, h => by
    rcases h with h | ⟨hsn, hs⟩
    · exact .inl (h ▸ D.shift_bot)
    rw [D.shift]
    exact .inr ⟨hsn, fun t' ht' => (hs t' ht').imap _ _ (fun _ _ => CandAt.shift n m)
      (fun _ _ => CandAt.shift m n)⟩
termination_by n m => n + m

theorem CandAt.of_isLUB : {n : Nat} → {t : Tm s k} → {S : Set (D n)} → {x : D n} →
    DirectedOn (· ≤ ·) S → IsLUB S x → (∀ y ∈ S, CandAt Δ n t y) → CandAt Δ n t x
  | 0, _, _, _, _, _, _ => trivial
  | n + 1, t, S, x, hd, hx, h => by
    cases x with
    | bot => exact .inl rfl
    | op τ v w =>
      obtain ⟨v₀, w₀, h₀⟩ := Approx.exists_op_of_isLUB hx
      have hsn := ((h _ h₀).resolve_left nofun).1
      refine .inr ⟨hsn, fun t' ht' => ?_⟩
      exact Shape.of_isLUB (fun _ _ _ hd hx h => CandAt.of_isLUB hd hx h) hd hx h₀
        fun v' w' hm => ((h _ hm).resolve_left nofun).2 t' ht'

public theorem Cand.bot : Δ ⊢ t ⊩ ⊥
  | 0 => trivial
  | _ + 1 => .inl rfl

public theorem Cand.sn (h : Δ ⊢ t ⊩ d) (hd : d ≠ ⊥) : SN Δ t :=
  ((h 1).resolve_left (Dinf.approx_ne_bot hd 0)).1

public theorem Cand.steps (h : Δ ⊢ t ⊩ d) (ht : Δ ⊢ t ⟶* t') : Δ ⊢ t' ⊩ d :=
  fun n => (h n).steps ht

public theorem Cand.shape (h : Δ ⊢ t ⊩ d) (hd : d ≠ ⊥) (ht : Δ ⊢ t ⟶* t') (n : Nat) :
    Shape (CandAt Δ n) t' (d.approx (n + 1)) :=
  ((h (n + 1)).resolve_left (Dinf.approx_ne_bot hd n)).2 _ ht

public theorem Cand.intro (hsn : SN Δ t)
    (h : ∀ t', Δ ⊢ t ⟶* t' → ∀ n, Shape (CandAt Δ n) t' (d.approx (n + 1))) : Δ ⊢ t ⊩ d
  | 0 => trivial
  | n + 1 => .inr ⟨hsn, fun t' ht' => h t' ht' n⟩

public theorem Cand.expand (hi : ¬ t.IsIntro) (h : ∀ t', Δ ⊢ t ⟶ t' → Δ ⊢ t' ⊩ d) :
    Δ ⊢ t ⊩ d := by
  by_cases hd : d = ⊥
  · exact hd ▸ Cand.bot
  have hsn : SN Δ t := SN.intro fun t' h' => (h t' h').sn hd
  exact fun n => CandAt.expand hi hsn fun t' h' => h t' h' n

public theorem Cand.seq (h : Δ ⊢ t ⊩ y) (x : D∞) : Δ ⊢ t ⊩ x ⨾ y := by
  by_cases hx : x = ⊥
  · simpa [hx] using Cand.bot
  · simpa [Dinf.seq_of_ne_bot hx] using h

public theorem Cand.emb {e : D n} (h : CandAt Δ n t e) : Δ ⊢ t ⊩ Dinf.emb e :=
  fun m => CandAt.shift n m h

public theorem Cand.of_isLUB {S : Set D∞} (hd : DirectedOn (· ≤ ·) S) (hx : IsLUB S d)
    (h : ∀ x ∈ S, Δ ⊢ t ⊩ x) : Δ ⊢ t ⊩ d := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · obtain rfl : d = ⊥ := le_bot_iff.mp (hx.2 fun _ h => h.elim)
    exact Cand.bot
  intro n
  refine CandAt.of_isLUB (Dinf.directedOn_approx hd n) (Dinf.scottContinuous_approx n hne hd hx) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx n

public theorem Cand.neutral (hsn : SN Δ t) (h : ∀ t', Δ ⊢ t ⟶* t' → ¬ t'.IsIntro) :
    Δ ⊢ t ⊩ Dinf.ne :=
  Cand.intro hsn fun t' ht' _ => Shape.of_not_intro (h t' ht')

public theorem Cand.of_stuck (hs : Δ ⊢ t ↛) (hi : ¬ t.IsIntro) : Δ ⊢ t ⊩ Dinf.ne :=
  Cand.neutral (SN.of_stuck hs) fun _ ht' => Steps.eq_of_stuck hs ht' ▸ hi

public theorem Cand.var {Δ : Sig s} (i : Fin n) : Δ ⊢ (# i : Tm s n) ⊩ Dinf.ne :=
  Cand.of_stuck (fun _ h => nomatch h) nofun

public theorem Tm.ne_stuck {Δ : Sig s} : Δ ⊢ (Tm.ne : Tm s n) ↛ :=
  fun _ h => by cases h with | fst h => nomatch h

public theorem Cand.ne {Δ : Sig s} : Δ ⊢ (Tm.ne : Tm s n) ⊩ Dinf.ne :=
  Cand.of_stuck Tm.ne_stuck nofun

public theorem Cand.app_lam (hf : Δ ⊢ ƛ τ b ⊩ F) (ha : Δ ⊢ a ⊩ A) :
    Δ ⊢ b [/ a ] ⊩ Dinf.appNe F A := by
  by_cases hF : F = ⊥
  · simpa [hF] using Cand.bot
  have sh := hf.shape hF (Steps.refl _)
  have tag : F.tagOf = some .lam := (sh 0).1
  rw [Dinf.appNe_apply, Dinf.guard_of_tagOf tag nofun]
  refine Cand.of_isLUB (directedOn_range_of_monotone (Dinf.appAt_monotone _ _ F A))
    (directedOn_range_of_monotone (Dinf.appAt_monotone _ _ F A)).isLUB_sSup ?_
  rintro _ ⟨n, rfl⟩
  exact Cand.emb ((sh n).2 a _ (ha n))

public theorem Cand.fst_pair (hp : Δ ⊢ ⸨ a , b ⸩[ υ ] ⊩ P) : Δ ⊢ a ⊩ Dinf.fstNe P := by
  by_cases hP : P = ⊥
  · simpa [hP] using Cand.bot
  have sh := hp.shape hP (Steps.refl _)
  have tag : P.tagOf = some .pair := (sh 0).1
  rw [Dinf.fstNe_apply, Dinf.guardInj_of_tagOf tag nofun nofun]
  exact fun n => (sh n).2.1

public theorem Cand.snd_pair (hp : Δ ⊢ ⸨ a , b ⸩[ υ ] ⊩ P) : Δ ⊢ b ⊩ Dinf.sndNe P := by
  by_cases hP : P = ⊥
  · simpa [hP] using Cand.bot
  have sh := hp.shape hP (Steps.refl _)
  have tag : P.tagOf = some .pair := (sh 0).1
  rw [Dinf.sndNe_apply, Dinf.guard_of_tagOf tag nofun]
  exact fun n => (sh n).2.2

public theorem Cand.refl_inv (hp : Δ ⊢ refl τ a ⊩ P) (hP : P ≠ ⊥) :
    P.tagOf = some .refl := by
  exact hp.shape hP (Steps.refl _) 0

public theorem Cand.ctor_inv (ht : Δ ⊢ Tm.ctor c k i u ⊩ X) (hX : X ≠ ⊥) :
    X.tagOf = some (.inj c k) ∧ Δ ⊢ u ⊩ Dinf.projV (.inj c k) ⟨0, Nat.one_pos⟩ X := by
  have sh := ht.shape hX (Steps.refl _)
  exact ⟨(sh 0).1, fun n => (sh n).2⟩

public theorem Cand.lam_of_sn {g : D∞ →ₛ D∞} (hτ : SN Δ τ) (hb : SN Δ b)
    (h : ∀ a d, Δ ⊢ a ⊩ d → Δ ⊢ b [/ a ] ⊩ g d) : Δ ⊢ ƛ τ b ⊩ Dinf.lam g := by
  refine Cand.intro (SN.lam hτ hb) fun t' ht' n => ?_
  obtain ⟨_, b', rfl, -, hbb⟩ := Steps.lam_inv ht'
  refine ⟨rfl, fun a e hae => ?_⟩
  rw [Dinf.lam_getW]
  exact ((h a _ (Cand.emb hae)).steps (Steps.subst hbb _)) n

public theorem Cand.lam {g : D∞ →ₛ D∞} (hτ : Δ ⊢ τ ⊩ A)
    (h : ∀ a d, Δ ⊢ a ⊩ d → Δ ⊢ b [/ a ] ⊩ g d) : Δ ⊢ ƛ τ b ⊩ A ⨾ g Dinf.ne ⨾ Dinf.lam g := by
  by_cases hA : A = ⊥
  · simpa [hA] using Cand.bot
  by_cases hg : g Dinf.ne = ⊥
  · simpa [hg] using Cand.bot
  rw [Dinf.seq_of_ne_bot hA]
  exact (Cand.lam_of_sn (hτ.sn hA) (SN.of_subst ((h _ _ Cand.ne).sn hg)) h).seq _

public theorem Cand.pi {F : D∞ →ₛ D∞} (hτ : Δ ⊢ τ ⊩ A)
    (hυ : ∀ a d, Δ ⊢ a ⊩ d → Δ ⊢ υ [/ a ] ⊩ F d) : Δ ⊢ Π̶ τ υ ⊩ A ⨾ F Dinf.ne ⨾ Dinf.pi A F := by
  by_cases hA : A = ⊥
  · simpa [hA] using Cand.bot
  by_cases hF : F Dinf.ne = ⊥
  · simpa [hF] using Cand.bot
  rw [Dinf.seq_of_ne_bot hA, Dinf.seq_of_ne_bot hF]
  refine Cand.intro (SN.pi (hτ.sn hA) (SN.of_subst ((hυ _ _ Cand.ne).sn hF))) fun t' ht' n => ?_
  obtain ⟨_, _, rfl, -, -⟩ := Steps.pi_inv ht'
  rfl

public theorem Cand.sigma {F : D∞ →ₛ D∞} (hτ : Δ ⊢ τ ⊩ A)
    (hυ : ∀ a d, Δ ⊢ a ⊩ d → Δ ⊢ υ [/ a ] ⊩ F d) :
    Δ ⊢ Σ̶ τ υ ⊩ A ⨾ F Dinf.ne ⨾ Dinf.sigma A F := by
  by_cases hA : A = ⊥
  · simpa [hA] using Cand.bot
  by_cases hF : F Dinf.ne = ⊥
  · simpa [hF] using Cand.bot
  rw [Dinf.seq_of_ne_bot hA, Dinf.seq_of_ne_bot hF]
  refine Cand.intro (SN.sigma (hτ.sn hA) (SN.of_subst ((hυ _ _ Cand.ne).sn hF))) fun t' ht' n => ?_
  obtain ⟨_, _, rfl, -, -⟩ := Steps.sigma_inv ht'
  rfl

public theorem Cand.pair {F : D∞ →ₛ D∞} (hυ : ∀ a d, Δ ⊢ a ⊩ d → Δ ⊢ υ [/ a ] ⊩ F d)
    (ha : Δ ⊢ a ⊩ p) (hb : Δ ⊢ b ⊩ q) :
    Δ ⊢ ⸨ a , b ⸩[ υ ] ⊩ F Dinf.ne ⨾ p ⨾ q ⨾ Dinf.pair p q := by
  by_cases hF : F Dinf.ne = ⊥
  · simpa [hF] using Cand.bot
  by_cases hp : p = ⊥
  · simpa [hp] using Cand.bot
  by_cases hq : q = ⊥
  · simpa [hq] using Cand.bot
  rw [Dinf.seq_of_ne_bot hF, Dinf.seq_of_ne_bot hp, Dinf.seq_of_ne_bot hq]
  refine Cand.intro (SN.pair (SN.of_subst ((hυ _ _ Cand.ne).sn hF)) (ha.sn hp) (hb.sn hq))
    fun t' ht' n => ?_
  obtain ⟨-, a', b', rfl, -, h₁, h₂⟩ := Steps.pair_inv ht'
  refine ⟨rfl, ?_, ?_⟩
  · rw [(Dinf.pair_getV p q n).1]
    exact (ha.steps h₁) n
  · rw [(Dinf.pair_getV p q n).2]
    exact (hb.steps h₂) n

public theorem Cand.id (hτ : Δ ⊢ τ ⊩ T) (ha : Δ ⊢ a ⊩ x) (hb : Δ ⊢ b ⊩ y) :
    Δ ⊢ Id τ a b ⊩ T ⨾ x ⨾ y ⨾ Dinf.id T x y := by
  by_cases hT : T = ⊥
  · simpa [hT] using Cand.bot
  by_cases hx : x = ⊥
  · simpa [hx] using Cand.bot
  by_cases hy : y = ⊥
  · simpa [hy] using Cand.bot
  rw [Dinf.seq_of_ne_bot hT, Dinf.seq_of_ne_bot hx, Dinf.seq_of_ne_bot hy]
  refine Cand.intro (SN.id (hτ.sn hT) (ha.sn hx) (hb.sn hy)) fun t' ht' n => ?_
  obtain ⟨_, _, _, rfl, -⟩ := Steps.id_inv ht'
  rfl

public theorem Cand.mu (ha : Δ ⊢ a ⊩ x) : Δ ⊢ μ c a ⊩ x ⨾ Dinf.mu c x := by
  by_cases hx : x = ⊥
  · simpa [hx] using Cand.bot
  rw [Dinf.seq_of_ne_bot hx]
  refine Cand.intro (SN.mu (ha.sn hx)) fun t' ht' n => ?_
  obtain ⟨_, rfl, -⟩ := Steps.mu_inv ht'
  rfl

public theorem Cand.ctor (hi : Δ ⊢ i ⊩ x) (hu : Δ ⊢ u ⊩ v) :
    Δ ⊢ Tm.ctor c k i u ⊩ x ⨾ v ⨾ Dinf.inj c k v := by
  by_cases hx : x = ⊥
  · simpa [hx] using Cand.bot
  by_cases hv : v = ⊥
  · simpa [hv] using Cand.bot
  rw [Dinf.seq_of_ne_bot hx, Dinf.seq_of_ne_bot hv]
  refine Cand.intro (SN.ctor (hi.sn hx) (hu.sn hv)) fun t' ht' n => ?_
  obtain ⟨-, u', rfl, -, h⟩ := Steps.ctor_inv ht'
  exact ⟨rfl, by rw [Dinf.inj_getV]; exact (hu.steps h) n⟩

theorem Cand.const (hs : Δ ⊢ t ↛) (h : ∀ n, Shape (CandAt Δ n) t (d.approx (n + 1))) :
    Δ ⊢ t ⊩ d :=
  Cand.intro (SN.of_stuck hs) fun _ ht' => Steps.eq_of_stuck hs ht' ▸ h

public theorem Cand.univ {Δ : Sig s} (ℓ : Nat) : Δ ⊢ (𝓤 ℓ : Tm s n) ⊩ Dinf.univ ℓ :=
  Cand.const (fun _ h => nomatch h) fun _ => rfl

public theorem Cand.top {Δ : Sig s} : Δ ⊢ (⊤̶ : Tm s n) ⊩ Dinf.top :=
  Cand.const (fun _ h => nomatch h) fun _ => rfl

public theorem Cand.star {Δ : Sig s} : Δ ⊢ (⋆ : Tm s n) ⊩ Dinf.star :=
  Cand.const (fun _ h => nomatch h) fun _ => rfl

public theorem Cand.refl (hτ : Δ ⊢ τ ⊩ T) (ha : Δ ⊢ a ⊩ x) :
    Δ ⊢ refl τ a ⊩ T ⨾ x ⨾ Dinf.refl := by
  by_cases hT : T = ⊥
  · simpa [hT] using Cand.bot
  by_cases hx : x = ⊥
  · simpa [hx] using Cand.bot
  rw [Dinf.seq_of_ne_bot hT, Dinf.seq_of_ne_bot hx]
  refine Cand.intro (SN.idRefl (hτ.sn hT) (ha.sn hx)) fun t' ht' n => ?_
  obtain ⟨_, _, rfl, -⟩ := Steps.idRefl_inv ht'
  rfl

public theorem Cand.app (hf : Δ ⊢ f ⊩ F) (ha : Δ ⊢ a ⊩ A) :
    Δ ⊢ Tm.app f a ⊩ A ⨾ Dinf.appNe F A := by
  by_cases hv : A ⨾ Dinf.appNe F A = ⊥
  · exact hv ▸ Cand.bot
  obtain ⟨hA, hFA⟩ := Dinf.seq_ne_bot hv
  have hF : F ≠ ⊥ := fun e => hFA (by simp [e])
  refine SN.induction₂
    (P := fun f a => Δ ⊢ f ⊩ F → Δ ⊢ a ⊩ A → Δ ⊢ Tm.app f a ⊩ A ⨾ Dinf.appNe F A)
    ?_ (hf.sn hF) (ha.sn hA) hf ha
  intro f a _ _ ihf iha hf ha
  refine Cand.expand nofun fun t' hs => ?_
  cases hs with
  | appLam b a => exact (Cand.app_lam hf ha).seq A
  | appFun h => exact ihf _ h (hf.steps h.steps) ha
  | appArg h => exact iha _ h hf (ha.steps h.steps)

public theorem Cand.fst (hp : Δ ⊢ p ⊩ P) : Δ ⊢ pr₁ p ⊩ Dinf.fstNe P := by
  by_cases hP : P = ⊥
  · simpa [hP] using Cand.bot
  induction hp.sn hP with
  | intro p _ ih =>
    refine Cand.expand nofun fun t' hs => ?_
    cases hs with
    | fstPair => exact Cand.fst_pair hp
    | fst h => exact ih _ h (hp.steps h.steps)

public theorem Cand.snd (hp : Δ ⊢ p ⊩ P) : Δ ⊢ pr₂ p ⊩ Dinf.sndNe P := by
  by_cases hP : P = ⊥
  · simpa [hP] using Cand.bot
  induction hp.sn hP with
  | intro p _ ih =>
    refine Cand.expand nofun fun t' hs => ?_
    cases hs with
    | sndPair => exact Cand.snd_pair hp
    | snd h => exact ih _ h (hp.steps h.steps)

public theorem Cand.j (hC : SN Δ C) (hd : Δ ⊢ d ⊩ x) (hp : Δ ⊢ p ⊩ P) :
    Δ ⊢ J C d p ⊩ x ⨾ Dinf.whenRefl P x := by
  by_cases hv : x ⨾ Dinf.whenRefl P x = ⊥
  · exact hv ▸ Cand.bot
  obtain ⟨hx, hW⟩ := Dinf.seq_ne_bot hv
  have hP : P ≠ ⊥ := fun e => hW (by simp [e])
  induction hC generalizing d p with
  | intro C _ ihC =>
    refine SN.induction₂
      (P := fun d p => Δ ⊢ d ⊩ x → Δ ⊢ p ⊩ P → Δ ⊢ J C d p ⊩ x ⨾ Dinf.whenRefl P x)
      ?_ (hd.sn hx) (hp.sn hP) hd hp
    intro d p _ _ ihd ihp hd hp
    refine Cand.expand nofun fun t' hs => ?_
    cases hs with
    | jRefl =>
      rw [show Dinf.whenRefl P x = x by simp [Dinf.whenRefl, Cand.refl_inv hp hP],
        Dinf.seq_of_ne_bot hx]
      exact hd
    | jMotive h => exact ihC _ h hd hp
    | jBase h => exact ihd _ h (hd.steps h.steps) hp
    | jPath h => exact ihp _ h hd (hp.steps h.steps)

public theorem Cand.topElim (hC : SN Δ C) (hd : Δ ⊢ d ⊩ x) (ht : Δ ⊢ t ⊩ T) :
    Δ ⊢ Tm.topElim C d t ⊩ Dinf.whenStar T x := by
  by_cases hv : Dinf.whenStar T x = ⊥
  · exact hv ▸ Cand.bot
  obtain ⟨hT, hw⟩ := Dinf.whenStar_ne_bot hv
  have hx : x ≠ ⊥ := hw ▸ hv
  rw [hw]
  induction hC generalizing d t with
  | intro C _ ihC =>
    refine SN.induction₂
      (P := fun d t => Δ ⊢ d ⊩ x → Δ ⊢ t ⊩ T → Δ ⊢ Tm.topElim C d t ⊩ x)
      ?_ (hd.sn hx) (ht.sn hT) hd ht
    intro d t _ _ ihd iht hd ht
    refine Cand.expand nofun fun t' hs => ?_
    cases hs with
    | topElimStar C d => exact hd
    | topElimMotive h => exact ihC _ h hd ht
    | topElimBase h => exact ihd _ h (hd.steps h.steps) ht
    | topElimTarget h => exact iht _ h hd (ht.steps h.steps)

end

end Normalization
