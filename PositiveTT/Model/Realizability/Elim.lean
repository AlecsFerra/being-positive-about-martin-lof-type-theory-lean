module

public import PositiveTT.Model.Realizability.Body
import PositiveTT.Model.Realizability.Valid
import PositiveTT.Syntax.PolarityProperties
import PositiveTT.Syntax.SignatureProperties
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Typing.TypingProperties

namespace Realizability

open Realizability

mutual

@[simp]
noncomputable def Tm.normDen (Δ : DescEnv s) (L : D∞ →ₛ D∞ →ₛ D∞) :
    Tm s m → Fin m → ValEnv m →ₛ D∞ →ₛ D∞
  | .app # x a, i => if x = i
    then ƛₛ ρ y ↦ L (⟦ Δ ∣ a ⟧ᵈ ρ) y
    else ƛₛ _ y ↦ y
  | Π̶ τ υ, i => ƛₛ ρ f ↦ Dinf.lam (ƛₛ k ↦
    Tm.normDen Δ L υ i.succ (ρ ∷ Tm.extDen Δ L τ i ρ k) (Dinf.app f (Tm.extDen Δ L τ i ρ k)))
  | Σ̶ τ υ, i => ƛₛ ρ p ↦
    Dinf.pair (Tm.normDen Δ L τ i ρ (Dinf.fst p))
      (Tm.normDen Δ L υ i.succ (ρ ∷ Tm.normDen Δ L τ i ρ (Dinf.fst p)) (Dinf.snd p))
  | _, _ => ƛₛ _ y ↦ y

@[simp]
noncomputable def Tm.extDen (Δ : DescEnv s) (L : D∞ →ₛ D∞ →ₛ D∞) :
    Tm s m → Fin m → ValEnv m →ₛ D∞ →ₛ D∞
  | Π̶ τ υ, i => ƛₛ ρ f ↦ Dinf.lam (ƛₛ a ↦
    Tm.extDen Δ L υ i.succ (ρ ∷ Tm.normDen Δ L τ i ρ a) (Dinf.app f (Tm.normDen Δ L τ i ρ a)))
  | Σ̶ τ υ, i => ƛₛ ρ p ↦
    Dinf.pair (Tm.extDen Δ L τ i ρ (Dinf.fst p))
      (Tm.extDen Δ L υ i.succ (ρ ∷ Tm.extDen Δ L τ i ρ (Dinf.fst p)) (Dinf.snd p))
  | _, _ => ƛₛ _ y ↦ y

end

theorem Tm.mapDen_app_absent {f a : Tm s m} (h : (f a).VarAbsent i) (ρ : ValEnv m)
    (g : D∞ →ₛ D∞ →ₛ D∞) (y : D∞) : ⟦ Δ ∣ f a ∣ i ⟧⁺ ρ g y = y ∧ ⟦ Δ ∣ f a ∣ i ⟧⁻ ρ g y = y := by
  cases f with
  | var x =>
    by_cases hx : x = i
    · subst hx
      simp [Tm.VarAbsent] at h
      split_ifs at h
    · simp [hx]
  | _ => simp

theorem Tm.normDen_app_absent {f a : Tm s m} (h : (f a).VarAbsent i) (ρ : ValEnv m)
    (y : D∞) :
    Tm.normDen Δ L (f a) i ρ y = y ∧ Tm.extDen Δ L (f a) i ρ y = y := by
  cases f with
  | var x =>
    by_cases hx : x = i
    · subst hx
      simp [Tm.VarAbsent] at h
      split_ifs at h
    · simp [hx]
  | _ => simp

theorem Tm.normDen_mapDen (hL : ∀ d a b, L d (Dinf.pair a b) = Dinf.pair a b)
    (A : Tm s' m) : ∀ (i : Fin m) (ρ ρ' : ValEnv m) (g : D∞ →ₛ D∞ →ₛ D∞) (y : D∞),
      Tm.normDen Δ L A i ρ' (⟦ Δ ∣ A ∣ i ⟧⁺ ρ g y) = ⟦ Δ ∣ A ∣ i ⟧⁺ ρ g y ∧
      ⟦ Δ ∣ A ∣ i ⟧⁻ ρ g (Tm.extDen Δ L A i ρ' y) = ⟦ Δ ∣ A ∣ i ⟧⁻ ρ g y := by
  induction A with
  | app f a _ _ =>
    intro i ρ ρ' g y
    cases f with
    | var x =>
      by_cases hx : x = i
      · subst hx
        simp [hL]
      · simp [hx]
    | _ => simp
  | pi τ υ ihτ ihυ =>
    intro i ρ ρ' g y
    constructor
    · simp
      apply congrArg Dinf.lam
      apply ScottContinuousF.ext; intro k
      simp [(ihτ i ρ ρ' g k).2]
      exact (ihυ i.succ _ _ g _).1
    · simp
      apply congrArg Dinf.lam
      apply ScottContinuousF.ext; intro a
      simp [(ihτ i ρ ρ' g a).1]
      exact (ihυ i.succ _ _ g _).2
  | sigma τ υ ihτ ihυ =>
    intro i ρ ρ' g y
    constructor
    · simp [(ihτ i ρ ρ' g (Dinf.fst y)).1]
      exact congrArg _ (ihυ i.succ _ _ g _).1
    · simp [(ihτ i ρ ρ' g (Dinf.fst y)).2]
      exact congrArg _ (ihυ i.succ _ _ g _).2
  | _ =>
    intro i ρ ρ' g y
    simp

theorem Tm.normDen_agree (A : Tm s' m) (hA : A.VarPolar i) (ag : Env.Agree i ρ ρ') :
    Tm.normDen Δ L A i ρ = Tm.normDen Δ L A i ρ' ∧ Tm.extDen Δ L A i ρ = Tm.extDen Δ L A i ρ' := by
  induction A with
  | app f a _ _ =>
    rcases Tm.app_varPolar hA with ⟨rfl, hab, -⟩ | hab
    · simp [Tm.eval_varAbsent a hab ag]
    · cases f with
      | var x =>
        by_cases hx : x = i
        · subst hx
          simp [Tm.VarAbsent] at hab
          split_ifs at hab
        · simp [hx]
      | _ => simp
  | pi τ υ ihτ ihυ =>
    obtain ⟨pτ, pυ⟩ := Tm.pi_varPolar hA
    refine ⟨?_, ?_⟩ <;> apply ScottContinuousF.ext <;> intro x <;>
      simp [(ihτ pτ ag).1, (ihτ pτ ag).2, (ihυ pυ (ag.cons _)).1, (ihυ pυ (ag.cons _)).2]
  | sigma τ υ ihτ ihυ =>
    obtain ⟨pτ, pυ⟩ := Tm.sigma_varPolar hA
    refine ⟨?_, ?_⟩ <;> apply ScottContinuousF.ext <;> intro x <;>
      simp [(ihτ pτ ag).1, (ihτ pτ ag).2, (ihυ pυ (ag.cons _)).1, (ihυ pυ (ag.cons _)).2]
  | _ => exact ⟨rfl, rfl⟩

theorem Tm.comap_map (A : Tm s' m) (i : Fin m) (ρ ρ' : ValEnv m) (g g' : D∞ →ₛ D∞ →ₛ D∞)
    (h : ⊨[W] ⟦ Δ ∣ A ⟧ᵈ σ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ σ₂ ∈[k] R) (r : x ~ y ∈ₚ R) :
    ⟦ Δ ∣ A ∣ i ⟧⁻ ρ' g' (⟦ Δ ∣ A ∣ i ⟧⁺ ρ g x) ~ y ∈ₚ R := by
  induction A generalizing g g' R x y with
  | app f a _ _ =>
    cases f with
    | var x' => by_cases hx : x' = i <;> simpa [hx] using r
    | _ => simpa using r
  | pi τ υ ihτ ihυ =>
    obtain ⟨A, F, dom, cod, rfl⟩ :=
      Decode.pi_inv (by simpa using h : ⊨[W] Dinf.pi _ _ ∼ Dinf.pi _ _ ∈[_] R)
    intro a b rab
    have rc := ihτ i ρ' ρ g' g dom rab
    simpa using ihυ i.succ (ρ ∷ ⟦ Δ ∣ τ ∣ i ⟧⁻ ρ g (⟦ Δ ∣ τ ∣ i ⟧⁺ ρ' g' a)) (ρ' ∷ a) g g'
      (cod a b rab) (F.congr (A.trans rc (A.symm rab)) ▸ r _ _ rc)
  | sigma τ υ ihτ ihυ =>
    obtain ⟨A, F, dom, cod, rfl⟩ :=
      Decode.sigma_inv (by simpa using h : ⊨[W] Dinf.sigma _ _ ∼ Dinf.sigma _ _ ∈[_] R)
    have rc := ihτ i ρ ρ' g g' dom r.1
    refine ⟨?_, ?_⟩
    · simpa using rc
    · simpa [F.congr (A.trans rc (A.symm r.1))] using ihυ i.succ (ρ ∷ Dinf.fst x)
        (ρ' ∷ ⟦ Δ ∣ τ ∣ i ⟧⁻ ρ' g' (⟦ Δ ∣ τ ∣ i ⟧⁺ ρ g (Dinf.fst x))) g g' (cod _ _ r.1) r.2
  | _ => simpa using r

theorem Decode.absent_eq (A : Tm s' m) (habs : A.VarAbsent i) (ag : Env.Agree i ρ σ)
    (hS : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ ρ ∼ u ∈[k] S) (hC : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ σ ∼ v ∈[k'] C) : S = C := by
  rw [Tm.eval_varAbsent _ habs ag] at hS
  exact Decode.left_eq hS hC

theorem Tm.decode_graph (A : Tm s' m) (hX : V a = some ⟨l, I, X⟩)
    (hΓ : V b = some ⟨l, I, Γ⟩)
    (hleaf : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ X d → x ~ Dinf.pair y (g d' y) ∈ₚ Γ d)
    (hρ₁ : ρ₁.get i = Dinf.fam a) (hρ₂ : ρ₂.get i = Dinf.fam a) (hρ₁' : ρ₁'.get i = Dinf.fam b)
    (ag : Env.Agree i ρ₁ ρ₁') (hS : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ ρ₂ ∈[k] S)
    (hC : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ ρ₁' ∼ ⟦ Δ ∣ A ⟧ᵈ ρ₂' ∈[k] C) :
    (A.VarPositive i → ∀ x y, x ~ y ∈ₚ S → x ~ ⟦ Δ ∣ A ∣ i ⟧⁺ ρ₂ g y ∈ₚ C) ∧
    (A.VarNegative i → ∀ x y, x ~ y ∈ₚ C → x ~ ⟦ Δ ∣ A ∣ i ⟧⁻ ρ₂ g y ∈ₚ S) := by
  induction A generalizing S C with
  | var x =>
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain rfl := Decode.absent_eq _ (Tm.varAbsent_of_var (.inl hp)) ag hS hC
      intro _ _ r
      simpa using r
    · obtain rfl := Decode.absent_eq _ (Tm.varAbsent_of_var (.inr hn)) ag hS hC
      intro _ _ r
      simpa using r
  | app f a' _ _ =>
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · rcases Tm.app_varPolar (.inl hp) with ⟨rfl, habs, -⟩ | habs
      · have e := Tm.eval_varAbsent (Δ := Δ) a' habs ag
        simp [hρ₁, hρ₂] at hS
        simp [hρ₁', ← e] at hC
        obtain ⟨_, _, _, _, entry, -, index, e', rfl⟩ := DecodeAt.mu_left hS
        obtain ⟨-, rfl⟩ := Dinf.mu_inj.mp e'
        obtain ⟨_, _, _, _, entry', -, -, -, rfl⟩ := DecodeAt.mu_left hC
        cases hX.symm.trans entry
        cases hΓ.symm.trans entry'
        intro x y r
        simpa using hleaf _ _ x y index r
      · obtain rfl := Decode.absent_eq _ habs ag hS hC
        intro _ y r
        rw [(Tm.mapDen_app_absent habs ρ₂ g y).1]
        exact r
    · rcases Tm.app_varPolar (.inr hn) with ⟨rfl, -, hneg⟩ | habs
      · exact absurd hn hneg
      · obtain rfl := Decode.absent_eq _ habs ag hS hC
        intro _ y r
        rw [(Tm.mapDen_app_absent habs ρ₂ g y).2]
        exact r
  | pi τ υ ihτ ihυ =>
    obtain ⟨AS, FS, domS, codS, rfl⟩ :=
      Decode.pi_inv (by simpa using hS : ⊨[V] Dinf.pi _ _ ∼ Dinf.pi _ _ ∈[_] S)
    obtain ⟨AC, FC, domC, codC, rfl⟩ :=
      Decode.pi_inv (by simpa using hC : ⊨[V] Dinf.pi _ _ ∼ Dinf.pi _ _ ∈[_] C)
    have iτ := ihτ hρ₁ hρ₂ hρ₁' ag domS domC
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain ⟨nτ, pυ⟩ := Tm.varPolarity_pi_le.mp hp
      intro x y r b b' rb
      have rc := iτ.2 nτ b b' rb
      have iυ := ihυ (ρ₂ := ρ₂ ∷ ⟦ Δ ∣ τ ∣ i ⟧⁻ ρ₂ g b')
        (by simpa using hρ₁) (by simpa using hρ₂) (by simpa using hρ₁')
        (ag.cons b) (by simpa using codS _ _ rc) (by simpa using codC _ _ rb)
      simpa using iυ.1 pυ _ _ (r _ _ rc)
    · obtain ⟨pτ, nυ⟩ := Tm.varPolarity_pi_le.mp hn
      intro x y r a₁ a₂ ra
      have rc := iτ.1 pτ a₁ a₂ ra
      have iυ := ihυ (ρ₂ := ρ₂ ∷ a₂)
        (by simpa using hρ₁) (by simpa using hρ₂)
        (by simpa using hρ₁') (ag.cons a₁) (by simpa using codS _ _ ra) (by simpa using codC _ _ rc)
      simpa using iυ.2 nυ _ _ (r _ _ rc)
  | sigma τ υ ihτ ihυ =>
    obtain ⟨AS, FS, domS, codS, rfl⟩ :=
      Decode.sigma_inv (by simpa using hS : ⊨[V] Dinf.sigma _ _ ∼ Dinf.sigma _ _ ∈[_] S)
    obtain ⟨AC, FC, domC, codC, rfl⟩ :=
      Decode.sigma_inv (by simpa using hC : ⊨[V] Dinf.sigma _ _ ∼ Dinf.sigma _ _ ∈[_] C)
    have iτ := ihτ hρ₁ hρ₂ hρ₁' ag domS domC
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain ⟨pτ, pυ⟩ := Tm.varPolarity_sigma_le.mp hp
      intro x y r
      have rc := iτ.1 pτ _ _ r.1
      have iυ := ihυ (ρ₂ := ρ₂ ∷ Dinf.fst y)
        (by simpa using hρ₁) (by simpa using hρ₂)
        (by simpa using hρ₁') (ag.cons _) (by simpa using codS _ _ r.1)
        (by simpa using codC _ _ rc)
      constructor
      · simpa using rc
      · simpa using iυ.1 pυ _ _ r.2
    · obtain ⟨nτ, nυ⟩ := Tm.varPolarity_sigma_le.mp hn
      intro x y r
      have rc := iτ.2 nτ _ _ r.1
      have iυ := ihυ (ρ₂ := ρ₂ ∷ ⟦ Δ ∣ τ ∣ i ⟧⁻ ρ₂ g (Dinf.fst y))
        (by simpa using hρ₁)
        (by simpa using hρ₂) (by simpa using hρ₁') (ag.cons _) (by simpa using codS _ _ rc)
        (by simpa using codC _ _ r.1)
      constructor
      · simpa using rc
      · simpa using iυ.2 nυ _ _ r.2
  | lam => exact (Decode.not_lam hS).elim
  | pair => exact (Decode.not_pair hS).elim
  | top | star | «refl» | u =>
    obtain rfl := Decode.absent_eq _ (by simp [Tm.VarAbsent]) ag hS hC
    refine ⟨fun _ _ _ r => ?_, fun _ _ _ r => ?_⟩ <;> simpa using r
  | fst | snd | id | j | topElim | mu | ctor | elim =>
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain rfl := Decode.absent_eq _ (Tm.varAbsent_of_rigid rfl (.inl hp)) ag hS hC
      intro _ _ r
      simpa using r
    · obtain rfl := Decode.absent_eq _ (Tm.varAbsent_of_rigid rfl (.inr hn)) ag hS hC
      intro _ _ r
      simpa using r

theorem Tm.decode_graph_set (A : Tm s' 2) {S : World} {X Y : I →ₚ PER D∞} (ha : S a = none)
    (hb : S b = none) (hab : a ≠ b)
    (hleaf : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ X d → x ~ Dinf.pair y (g d' y) ∈ₚ Y d)
    (pos : A.VarPositive 1)
    (hS : ⊨[S.set a l I X]
      ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.fam a ∷ i₁) ∼ ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.fam a ∷ i₂) ∈[l] R)
    (hC : ⊨[S.set b l I Y]
      ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.fam b ∷ i₁) ∼ ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.fam b ∷ i₂) ∈[l] C)
    (r : x ~ y ∈ₚ R) : x ~ ⟦ Δ ∣ A ∣ 1 ⟧⁺ (∅ ∷ Dinf.fam a ∷ i₂) g y ∈ₚ C := by
  refine (Tm.decode_graph (l := l) A ?_ ?_ hleaf rfl rfl rfl (by simp)
    (Decode.set_left hb hab hS) (Decode.set_right ha hab hC)).1 pos _ _ r
  all_goals simp [World.set_apply, hab]

theorem Tm.decode_norm_self (A : Tm s' m) (hX : V a = some ⟨l, I, X⟩)
    (hleaf : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ X d → x ~ L d' y ∈ₚ X d)
    (hρ₁ : ρ₁.get i = Dinf.fam a) (hρ₂ : ρ₂.get i = Dinf.fam a)
    (hS : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ ρ₂ ∈[k] S) :
    (A.VarPositive i → ∀ x y, x ~ y ∈ₚ S → x ~ Tm.normDen Δ L A i ρ₂ y ∈ₚ S) ∧
    (A.VarNegative i → ∀ x y, x ~ y ∈ₚ S → x ~ Tm.extDen Δ L A i ρ₂ y ∈ₚ S) := by
  induction A generalizing S with
  | var x => exact ⟨fun _ _ _ r => by simpa using r, fun _ _ _ r => by simpa using r⟩
  | app f a' _ _ =>
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · rcases Tm.app_varPolar (.inl hp) with ⟨rfl, -, -⟩ | habs
      · simp [hρ₁, hρ₂] at hS
        obtain ⟨_, _, _, _, entry, -, index, e', rfl⟩ := DecodeAt.mu_left hS
        obtain ⟨-, rfl⟩ := Dinf.mu_inj.mp e'
        cases hX.symm.trans entry
        intro x y r
        simpa using hleaf _ _ x y index r
      · intro _ y r
        rw [(Tm.normDen_app_absent habs ρ₂ y).1]
        exact r
    · rcases Tm.app_varPolar (.inr hn) with ⟨rfl, -, hneg⟩ | habs
      · exact absurd hn hneg
      · intro _ y r
        rw [(Tm.normDen_app_absent habs ρ₂ y).2]
        exact r
  | pi τ υ ihτ ihυ =>
    obtain ⟨AS, FS, domS, codS, rfl⟩ :=
      Decode.pi_inv (by simpa using hS : ⊨[V] Dinf.pi _ _ ∼ Dinf.pi _ _ ∈[_] S)
    have iτ := ihτ hρ₁ hρ₂ domS
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain ⟨nτ, pυ⟩ := Tm.varPolarity_pi_le.mp hp
      intro x y r b b' rb
      have rc := iτ.2 nτ b b' rb
      have iυ := ihυ (i := i.succ) (ρ₁ := ρ₁ ∷ b) (ρ₂ := ρ₂ ∷ Tm.extDen Δ L τ i ρ₂ b')
          (by simpa using hρ₁)
        (by simpa using hρ₂) (by simpa using codS _ _ rc)
      simpa using iυ.1 pυ _ _ (r _ _ rc)
    · obtain ⟨pτ, nυ⟩ := Tm.varPolarity_pi_le.mp hn
      intro x y r a₁ a₂ ra
      have rc := iτ.1 pτ a₁ a₂ ra
      have iυ := ihυ (i := i.succ) (ρ₁ := ρ₁ ∷ a₁) (ρ₂ := ρ₂ ∷ Tm.normDen Δ L τ i ρ₂ a₂)
          (by simpa using hρ₁)
        (by simpa using hρ₂) (by simpa using codS _ _ rc)
      simpa using iυ.2 nυ _ _ (r _ _ rc)
  | sigma τ υ ihτ ihυ =>
    obtain ⟨AS, FS, domS, codS, rfl⟩ :=
      Decode.sigma_inv (by simpa using hS : ⊨[V] Dinf.sigma _ _ ∼ Dinf.sigma _ _ ∈[_] S)
    have iτ := ihτ hρ₁ hρ₂ domS
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain ⟨pτ, pυ⟩ := Tm.varPolarity_sigma_le.mp hp
      intro x y r
      have rc := iτ.1 pτ _ _ r.1
      have iυ := ihυ (i := i.succ) (ρ₁ := ρ₁ ∷ Dinf.fst x)
        (ρ₂ := ρ₂ ∷ Tm.normDen Δ L τ i ρ₂ (Dinf.fst y)) (by simpa using hρ₁) (by simpa using hρ₂)
        (by simpa using codS _ _ rc)
      constructor
      · simpa using rc
      · simpa using iυ.1 pυ _ _ r.2
    · obtain ⟨nτ, nυ⟩ := Tm.varPolarity_sigma_le.mp hn
      intro x y r
      have rc := iτ.2 nτ _ _ r.1
      have iυ := ihυ (i := i.succ) (ρ₁ := ρ₁ ∷ Dinf.fst x)
        (ρ₂ := ρ₂ ∷ Tm.extDen Δ L τ i ρ₂ (Dinf.fst y)) (by simpa using hρ₁) (by simpa using hρ₂)
        (by simpa using codS _ _ rc)
      constructor
      · simpa using rc
      · simpa using iυ.2 nυ _ _ r.2
  | lam => exact (Decode.not_lam hS).elim
  | pair => exact (Decode.not_pair hS).elim
  | _ => exact ⟨fun _ _ _ r => by simpa using r, fun _ _ _ r => by simpa using r⟩

theorem Tm.decode_norm (A : Tm s' m) (hX : V a = some ⟨l, I, X⟩)
    (hT : V b = some ⟨l, I, T⟩)
    (hleaf : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ X d → L d x ~ L d' y ∈ₚ T d)
    (hX' : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ X d → x ~ L d' y ∈ₚ X d)
    (hT' : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ T d → x ~ L d' y ∈ₚ T d)
    (hρ₁ : ρ₁.get i = Dinf.fam a) (hρ₂ : ρ₂.get i = Dinf.fam a)
    (hσ₁ : σ₁.get i = Dinf.fam b) (hσ₂ : σ₂.get i = Dinf.fam b)
    (ag₁ : Env.Agree i ρ₁ σ₁) (ag₂ : Env.Agree i ρ₂ σ₂)
    (hS : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ ρ₂ ∈[k] S)
    (hC : ⊨[V] ⟦ Δ ∣ A ⟧ᵈ σ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ σ₂ ∈[k] C) :
    (A.VarPositive i → ∀ x y, x ~ y ∈ₚ S →
      Tm.normDen Δ L A i ρ₁ x ~ Tm.normDen Δ L A i ρ₂ y ∈ₚ C) ∧
    (A.VarNegative i → ∀ x y, x ~ y ∈ₚ C →
      Tm.extDen Δ L A i ρ₁ x ~ Tm.extDen Δ L A i ρ₂ y ∈ₚ S) := by
  induction A generalizing S C with
  | var x =>
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain rfl := Decode.absent_eq _ (Tm.varAbsent_of_var (.inl hp)) ag₁ hS hC
      intro _ _ r
      simpa using r
    · obtain rfl := Decode.absent_eq _ (Tm.varAbsent_of_var (.inr hn)) ag₁ hS hC
      intro _ _ r
      simpa using r
  | app f a' _ _ =>
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · rcases Tm.app_varPolar (.inl hp) with ⟨rfl, habs, -⟩ | habs
      · have e := Tm.eval_varAbsent (Δ := Δ) a' habs ag₁
        simp [hρ₁, hρ₂] at hS
        simp [hσ₁, ← e] at hC
        obtain ⟨_, _, _, _, entry, -, index, e', rfl⟩ := DecodeAt.mu_left hS
        obtain ⟨-, rfl⟩ := Dinf.mu_inj.mp e'
        obtain ⟨_, _, _, _, entry', -, -, -, rfl⟩ := DecodeAt.mu_left hC
        cases hX.symm.trans entry
        cases hT.symm.trans entry'
        intro x y r
        simpa using hleaf _ _ x y index r
      · obtain rfl := Decode.absent_eq _ habs ag₁ hS hC
        intro x y r
        rw [(Tm.normDen_app_absent habs ρ₁ x).1, (Tm.normDen_app_absent habs ρ₂ y).1]
        exact r
    · rcases Tm.app_varPolar (.inr hn) with ⟨rfl, -, hneg⟩ | habs
      · exact absurd hn hneg
      · obtain rfl := Decode.absent_eq _ habs ag₁ hS hC
        intro x y r
        rw [(Tm.normDen_app_absent habs ρ₁ x).2, (Tm.normDen_app_absent habs ρ₂ y).2]
        exact r
  | pi τ υ ihτ ihυ =>
    obtain ⟨AS, FS, domS, codS, rfl⟩ :=
      Decode.pi_inv (by simpa using hS : ⊨[V] Dinf.pi _ _ ∼ Dinf.pi _ _ ∈[_] S)
    obtain ⟨AC, FC, domC, codC, rfl⟩ :=
      Decode.pi_inv (by simpa using hC : ⊨[V] Dinf.pi _ _ ∼ Dinf.pi _ _ ∈[_] C)
    have iτ := ihτ hρ₁ hρ₂ hσ₁ hσ₂ ag₁ ag₂ domS domC
    have selfS := Tm.decode_norm_self τ hX hX' hρ₁ hρ₂ domS
    have selfS' := Tm.decode_norm_self τ hX hX' hρ₂ hρ₁ (Decode.symm domS)
    have selfC := Tm.decode_norm_self τ hT hT' hσ₁ hσ₂ domC
    have selfC' := Tm.decode_norm_self τ hT hT' hσ₂ hσ₁ (Decode.symm domC)
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain ⟨nτ, pυ⟩ := Tm.varPolarity_pi_le.mp hp
      have e₁ := (Tm.normDen_agree (Δ := Δ) (L := L) τ (.inr nτ) ag₁).2
      have e₂ := (Tm.normDen_agree (Δ := Δ) (L := L) τ (.inr nτ) ag₂).2
      intro x y r k k' rk
      have ke : k' ~ Tm.extDen Δ L τ i ρ₁ k ∈ₚ AC := e₁ ▸ selfC'.2 nτ _ _ (AC.symm rk)
      have ke' : k ~ Tm.extDen Δ L τ i ρ₂ k' ∈ₚ AC := e₂ ▸ selfC.2 nτ _ _ rk
      have rc := iτ.2 nτ k k' rk
      have rce := AC.trans (AC.symm ke) (AC.trans (AC.symm rk) ke')
      have iυ := ihυ (by simpa using hρ₁) (by simpa using hρ₂)
        (by simpa using hσ₁) (by simpa using hσ₂) (ag₁.cons _) (ag₂.cons _)
        (by simpa using codS _ _ rc) (by simpa using codC _ _ rce)
      have e : FC _ = FC _ := FC.respRelation _ _ (AC.trans rk ke)
      rw [e]
      simpa using iυ.1 pυ _ _ (r _ _ rc)
    · obtain ⟨pτ, nυ⟩ := Tm.varPolarity_pi_le.mp hn
      intro x y r a₁ a₂ ra
      have an : a₂ ~ Tm.normDen Δ L τ i ρ₁ a₁ ∈ₚ AS := selfS'.1 pτ _ _ (AS.symm ra)
      have an' : a₁ ~ Tm.normDen Δ L τ i ρ₂ a₂ ∈ₚ AS := selfS.1 pτ _ _ ra
      have rn := iτ.1 pτ a₁ a₂ ra
      have rsn := AS.trans (AS.symm an) (AS.trans (AS.symm ra) an')
      have iυ := ihυ (by simpa using hρ₁) (by simpa using hρ₂)
        (by simpa using hσ₁) (by simpa using hσ₂) (ag₁.cons _) (ag₂.cons _)
        (by simpa using codS _ _ rsn) (by simpa using codC _ _ rn)
      have e : FS _ = FS _ := FS.respRelation _ _ (AS.trans ra an)
      rw [e]
      simpa using iυ.2 nυ _ _ (r _ _ rn)
  | sigma τ υ ihτ ihυ =>
    obtain ⟨AS, FS, domS, codS, rfl⟩ :=
      Decode.sigma_inv (by simpa using hS : ⊨[V] Dinf.sigma _ _ ∼ Dinf.sigma _ _ ∈[_] S)
    obtain ⟨AC, FC, domC, codC, rfl⟩ :=
      Decode.sigma_inv (by simpa using hC : ⊨[V] Dinf.sigma _ _ ∼ Dinf.sigma _ _ ∈[_] C)
    have iτ := ihτ hρ₁ hρ₂ hσ₁ hσ₂ ag₁ ag₂ domS domC
    have selfS := Tm.decode_norm_self τ hX hX' hρ₁ hρ₂ domS
    have selfS' := Tm.decode_norm_self τ hX hX' hρ₂ hρ₁ (Decode.symm domS)
    have selfC := Tm.decode_norm_self τ hT hT' hσ₁ hσ₂ domC
    have selfC' := Tm.decode_norm_self τ hT hT' hσ₂ hσ₁ (Decode.symm domC)
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain ⟨pτ, pυ⟩ := Tm.varPolarity_sigma_le.mp hp
      intro x y r
      have an : Dinf.fst y ~ Tm.normDen Δ L τ i ρ₁ (Dinf.fst x) ∈ₚ AS :=
        selfS'.1 pτ _ _ (AS.symm r.1)
      have an' : Dinf.fst x ~ Tm.normDen Δ L τ i ρ₂ (Dinf.fst y) ∈ₚ AS := selfS.1 pτ _ _ r.1
      have rn := iτ.1 pτ _ _ r.1
      have rsn := AS.trans (AS.symm an) (AS.trans (AS.symm r.1) an')
      have iυ := ihυ (by simpa using hρ₁) (by simpa using hρ₂)
        (by simpa using hσ₁) (by simpa using hσ₂) (ag₁.cons _) (ag₂.cons _)
        (by simpa using codS _ _ rsn) (by simpa using codC _ _ rn)
      have r₂ := r.2
      have e : FS _ = FS _ := FS.respRelation _ _ (AS.trans r.1 an)
      rw [e] at r₂
      constructor
      · simpa using rn
      · simpa using iυ.1 pυ _ _ r₂
    · obtain ⟨nτ, nυ⟩ := Tm.varPolarity_sigma_le.mp hn
      have e₁ := (Tm.normDen_agree (Δ := Δ) (L := L) τ (.inr nτ) ag₁).2
      have e₂ := (Tm.normDen_agree (Δ := Δ) (L := L) τ (.inr nτ) ag₂).2
      intro x y r
      have ke : Dinf.fst y ~ Tm.extDen Δ L τ i ρ₁ (Dinf.fst x) ∈ₚ AC :=
        e₁ ▸ selfC'.2 nτ _ _ (AC.symm r.1)
      have ke' : Dinf.fst x ~ Tm.extDen Δ L τ i ρ₂ (Dinf.fst y) ∈ₚ AC :=
        e₂ ▸ selfC.2 nτ _ _ r.1
      have rc := iτ.2 nτ _ _ r.1
      have rce := AC.trans (AC.symm ke) (AC.trans (AC.symm r.1) ke')
      have iυ := ihυ (by simpa using hρ₁) (by simpa using hρ₂)
        (by simpa using hσ₁) (by simpa using hσ₂) (ag₁.cons _) (ag₂.cons _)
        (by simpa using codS _ _ rc) (by simpa using codC _ _ rce)
      have r₂ := r.2
      have e : FC _ = FC _ := FC.respRelation _ _ (AC.trans r.1 ke)
      rw [e] at r₂
      constructor
      · simpa using rc
      · simpa using iυ.2 nυ _ _ r₂
  | lam => exact (Decode.not_lam hS).elim
  | pair => exact (Decode.not_pair hS).elim
  | top | star | «refl» | u =>
    obtain rfl := Decode.absent_eq _ (by simp [Tm.VarAbsent]) ag₁ hS hC
    refine ⟨fun _ _ _ r => ?_, fun _ _ _ r => ?_⟩ <;> simpa using r
  | fst | snd | id | j | topElim | mu | ctor | elim =>
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · obtain rfl := Decode.absent_eq _ (Tm.varAbsent_of_rigid rfl (.inl hp)) ag₁ hS hC
      intro _ _ r
      simpa using r
    · obtain rfl := Decode.absent_eq _ (Tm.varAbsent_of_rigid rfl (.inr hn)) ag₁ hS hC
      intro _ _ r
      simpa using r

theorem Tm.decode_norm_set (A : Tm s' 2) {S : World} {X Y : I →ₚ PER D∞} (ha : S a = none)
    (hb : S b = none) (hab : a ≠ b)
    (hleaf : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ X d → L d x ~ L d' y ∈ₚ Y d)
    (hX : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ X d → x ~ L d' y ∈ₚ X d)
    (hY : ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ Y d → x ~ L d' y ∈ₚ Y d)
    (pos : A.VarPositive 1)
    (hS : ⊨[S.set a l I X]
      ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.fam a ∷ i₁) ∼ ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.fam a ∷ i₂) ∈[l] R)
    (hC : ⊨[S.set b l I Y]
      ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.fam b ∷ i₁) ∼ ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.fam b ∷ i₂) ∈[l] C)
    (r : x ~ y ∈ₚ R) :
    Tm.normDen Δ L A 1 (∅ ∷ Dinf.fam a ∷ i₁) x ~
      Tm.normDen Δ L A 1 (∅ ∷ Dinf.fam a ∷ i₂) y ∈ₚ C := by
  refine (Tm.decode_norm (l := l) A ?_ ?_ hleaf hX hY rfl rfl rfl rfl (by simp) (by simp)
    (Decode.set_left hb hab hS) (Decode.set_right ha hab hC)).1 pos _ _ r
  all_goals simp [World.set_apply, hab]

theorem Tm.decode_absent_extend (A : Tm s' m) (habs : A.VarAbsent i)
    (hbdd : BddAbove ({W₁, W₂} : Set World)) (hag₁₂ : ∀ ℓ < k, World.Agree ℓ W₁ W₂)
    (hM : W₁ ⊓ W₂ = M) (hle : M ≤ W) (hag : ∀ ℓ < k, World.Agree ℓ M W) (hkK : k ≤ K)
    (e₁ : Env.Agree i ρ₁ ρ₁') (e₂ : Env.Agree i ρ₂ ρ₂')
    (f₁ : Env.Agree i ρ₁ σ₁) (f₂ : Env.Agree i ρ₂ σ₂)
    (h₁ : ⊨[W₁] ⟦ Δ ∣ A ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ ρ₂ ∈[k] R)
    (h₂ : ⊨[W₂] ⟦ Δ ∣ A ⟧ᵈ ρ₁' ∼ ⟦ Δ ∣ A ⟧ᵈ ρ₂' ∈[k] R') :
    ⊨[W] ⟦ Δ ∣ A ⟧ᵈ σ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ σ₂ ∈[K] R := by
  rw [← Tm.eval_varAbsent A habs e₁, ← Tm.eval_varAbsent A habs e₂] at h₂
  rw [← Tm.eval_varAbsent A habs f₁, ← Tm.eval_varAbsent A habs f₂]
  subst hM
  exact (Decode.extend hle hag (Decode.meet hbdd hag₁₂ h₁ h₂)).cumul hkK

theorem Tm.decode_transfer (A : Tm s' m) (hA : A.VarPolar i) (hle : M ≤ W)
    (hag : ∀ ℓ < k, World.Agree ℓ M W) (hkK : k ≤ K)
    (hF : ∀ d d', d ~ d' ∈ₚ I → ⊨[W] Dinf.app F₁ d ∼ Dinf.app F₂ d' ∈[K] T d)
    (hbdd : BddAbove ({W₁, W₂} : Set World)) (hag₁₂ : ∀ ℓ < k, World.Agree ℓ W₁ W₂)
    (hM : W₁ ⊓ W₂ = M) (hX₁ : W₁ a₁ = some ⟨l, I, T⟩) (hX₂ : W₂ a₂ = some ⟨l, I, T⟩)
    (e₁ : Env.Differ i ρ₁ ρ₁' (Dinf.fam a₁) (Dinf.fam a₂))
    (e₂ : Env.Differ i ρ₂ ρ₂' (Dinf.fam a₁) (Dinf.fam a₂))
    (f₁ : Env.Differ i ρ₁ σ₁ (Dinf.fam a₁) F₁) (f₂ : Env.Differ i ρ₂ σ₂ (Dinf.fam a₁) F₂)
    (h₁ : ⊨[W₁] ⟦ Δ ∣ A ⟧ᵈ ρ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ ρ₂ ∈[k] R)
    (h₂ : ⊨[W₂] ⟦ Δ ∣ A ⟧ᵈ ρ₁' ∼ ⟦ Δ ∣ A ⟧ᵈ ρ₂' ∈[k] R') :
    ⊨[W] ⟦ Δ ∣ A ⟧ᵈ σ₁ ∼ ⟦ Δ ∣ A ⟧ᵈ σ₂ ∈[K] R := by
  induction A generalizing W₁ W₂ a₁ a₂ R R' with
  | var x =>
    exact Tm.decode_absent_extend _ (Tm.varAbsent_of_var hA) hbdd hag₁₂ hM hle hag hkK
      e₁.agree e₂.agree f₁.agree f₂.agree h₁ h₂
  | app f a _ _ =>
    rcases Tm.app_varPolar hA with ⟨rfl, habs, -⟩ | habs
    · simp [e₁.left, e₂.left] at h₁
      obtain ⟨_, _, _, _, entry, -, index, e, rfl⟩ := DecodeAt.mu_left h₁
      obtain ⟨-, rfl⟩ := Dinf.mu_inj.mp e
      cases hX₁.symm.trans entry
      simp [f₁.right, f₂.right]
      rw [← Tm.eval_varAbsent a habs f₁.agree, ← Tm.eval_varAbsent a habs f₂.agree]
      exact hF _ _ index
    · exact Tm.decode_absent_extend _ habs hbdd hag₁₂ hM hle hag hkK
        e₁.agree e₂.agree f₁.agree f₂.agree h₁ h₂
  | pi τ υ ihτ ihυ =>
    obtain ⟨pτ, pυ⟩ := Tm.pi_varPolar hA
    obtain ⟨A₁, G₁, dom₁, cod₁, rfl⟩ :=
      Decode.pi_inv (by simpa using h₁ : ⊨[W₁] Dinf.pi _ _ ∼ Dinf.pi _ _ ∈[_] R)
    obtain ⟨A₂, G₂, dom₂, cod₂, rfl⟩ :=
      Decode.pi_inv (by simpa using h₂ : ⊨[W₂] Dinf.pi _ _ ∼ Dinf.pi _ _ ∈[_] R')
    have hbdd' : BddAbove ({W₂, W₁} : Set World) := by rwa [Set.pair_comm]
    have d := ihτ pτ hbdd hag₁₂ hM hX₁ hX₂ e₁ e₂ f₁ f₂ dom₁ dom₂
    have d' := ihτ pτ hbdd' (fun ℓ lt => (hag₁₂ ℓ lt).symm) ((inf_comm W₂ W₁).trans hM)
      hX₂ hX₁ e₁.symm e₂.symm (e₁.trans f₁) (e₂.trans f₂) dom₂ dom₁
    obtain rfl := Decode.left_eq d d'
    simp
    apply DecodeAt.pi d
    intro a a' r
    simp
    exact ihυ pυ hbdd hag₁₂ hM hX₁ hX₂ (e₁.cons a) (e₂.cons a') (f₁.cons a) (f₂.cons a')
      (by simpa using cod₁ a a' r) (by simpa using cod₂ a a' r)
  | sigma τ υ ihτ ihυ =>
    obtain ⟨pτ, pυ⟩ := Tm.sigma_varPolar hA
    obtain ⟨A₁, G₁, dom₁, cod₁, rfl⟩ :=
      Decode.sigma_inv (by simpa using h₁ : ⊨[W₁] Dinf.sigma _ _ ∼ Dinf.sigma _ _ ∈[_] R)
    obtain ⟨A₂, G₂, dom₂, cod₂, rfl⟩ :=
      Decode.sigma_inv (by simpa using h₂ : ⊨[W₂] Dinf.sigma _ _ ∼ Dinf.sigma _ _ ∈[_] R')
    have hbdd' : BddAbove ({W₂, W₁} : Set World) := by rwa [Set.pair_comm]
    have d := ihτ pτ hbdd hag₁₂ hM hX₁ hX₂ e₁ e₂ f₁ f₂ dom₁ dom₂
    have d' := ihτ pτ hbdd' (fun ℓ lt => (hag₁₂ ℓ lt).symm) ((inf_comm W₂ W₁).trans hM)
      hX₂ hX₁ e₁.symm e₂.symm (e₁.trans f₁) (e₂.trans f₂) dom₂ dom₁
    obtain rfl := Decode.left_eq d d'
    simp
    apply DecodeAt.sigma d
    intro a a' r
    simp
    exact ihυ pυ hbdd hag₁₂ hM hX₁ hX₂ (e₁.cons a) (e₂.cons a') (f₁.cons a) (f₂.cons a')
      (by simpa using cod₁ a a' r) (by simpa using cod₂ a a' r)
  | lam => exact (Decode.not_lam h₁).elim
  | pair => exact (Decode.not_pair h₁).elim
  | top | star | «refl» | u =>
    exact Tm.decode_absent_extend _ (by simp [Tm.VarAbsent]) hbdd hag₁₂ hM hle hag hkK
      e₁.agree e₂.agree f₁.agree f₂.agree h₁ h₂
  | fst | snd | id | j | topElim | mu | ctor | elim =>
    exact Tm.decode_absent_extend _ (Tm.varAbsent_of_rigid rfl hA) hbdd hag₁₂ hM hle hag hkK
      e₁.agree e₂.agree f₁.agree f₂.agree h₁ h₂

theorem Tm.decode_transfer_set (A : Tm s' 2) {S : World} (hA : A.VarPolar 1)
    (ha : S a = none) (hb : S b = none) (hab : a ≠ b) (hle : S ≤ W)
    (hag : ∀ ℓ < l, World.Agree ℓ S W)
    (hlK : l ≤ K) (hF : ∀ d d', d ~ d' ∈ₚ I → ⊨[W] Dinf.app F₁ d ∼ Dinf.app F₂ d' ∈[K] T d)
    (h₁ : ⊨[S.set a l I T]
      ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.fam a ∷ i₁) ∼ ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.fam a ∷ i₂) ∈[l] R)
    (h₂ : ⊨[S.set b l I T]
      ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.fam b ∷ i₁) ∼ ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ Dinf.fam b ∷ i₂) ∈[l] R') :
    ⊨[W] ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ F₁ ∷ i₁) ∼ ⟦ Δ ∣ A ⟧ᵈ (∅ ∷ F₂ ∷ i₂) ∈[K] R := by
  refine Tm.decode_transfer (l := l) A hA hle hag hlK hF (World.bddAbove_set ha hb hab I I T T) ?_
    (World.inf_set ha hb hab I I T T) ?_ ?_ ⟨rfl, rfl, by simp⟩ ⟨rfl, rfl, by simp⟩
    ⟨rfl, rfl, by simp⟩ ⟨rfl, rfl, by simp⟩ h₁ h₂
  · exact fun _ hℓ => (World.upTo_set ha hℓ I T).trans (World.upTo_set hb hℓ I T).symm
  all_goals simp [World.set_apply]

@[expose]
public noncomputable def Sig.recFam {I : PER D∞} (Fx : I →ₚ PER D∞) (W : World) (o : ι)
    (P r : ι → D∞ → D∞ → D∞)
    (hP : ∀ a b i i' v v', i ~ i' ∈ₚ I → v ~ v' ∈ₚ Fx i →
      ∃ k R, ⊨[W] P a i v ∼ P b i' v' ∈[k] R) :
    I →ₚ PER D∞ where
  toFun i :=
    { rel v v' := (v ~ v' ∈ₚ Fx i) ∧ ∀ a b i₀ i₁, i ~ i₀ ∈ₚ I → i ~ i₁ ∈ₚ I →
        r a i₀ v ~ r b i₁ v' ∈ₚ Decode.per W (P a i₀ v) (P b i₁ v')
      sym := by
        constructor
        intro v v' hv
        refine ⟨(Fx i).symm hv.1, fun a b i₀ i₁ h₀ h₁ => ?_⟩
        have e : Fx i = Fx i₁ := Fx.respRelation _ _ h₁
        have hv₁ := hv.1
        rw [e] at hv₁
        obtain ⟨_, _, D⟩ := hP b a i₁ i₀ _ _ (I.trans (I.symm h₁) h₀) hv₁
        have x := hv.2 b a i₁ i₀ h₁ h₀
        rw [Decode.per_eq D] at x
        rw [Decode.per_eq (Decode.symm D)]
        exact PER.symm _ x
      tra := by
        constructor
        intro v v' v'' hv hv'
        refine ⟨(Fx i).trans hv.1 hv'.1, fun a b i₀ i₁ h₀ h₁ => ?_⟩
        have hi := I.refl_left h₀
        have e : Fx i = Fx i₀ := Fx.respRelation _ _ h₀
        have hv₀ := hv.1
        have hv₀₂ := (Fx i).trans hv.1 hv'.1
        rw [e] at hv₀ hv₀₂
        obtain ⟨_, _, D₁⟩ := hP a o i₀ i _ _ (I.symm h₀) hv₀
        obtain ⟨_, _, D₂⟩ := hP o b i i₁ _ _ h₁ hv'.1
        obtain ⟨_, _, D₃⟩ := hP a b i₀ i₁ _ _ (I.trans (I.symm h₀) h₁) hv₀₂
        have x₁ := hv.2 a o i₀ i h₀ hi
        have x₂ := hv'.2 o b i i₁ hi h₁
        rw [Decode.per_eq D₁] at x₁
        rw [Decode.per_eq D₂, ← Decode.mid_eq D₁ D₂] at x₂
        rw [Decode.per_eq D₃, ← Decode.left_eq D₁ D₃]
        exact PER.trans _ x₁ x₂ }
  respCarrier _ _ _ := rfl
  respRelation _ _ hd := by
    have e : Fx _ = Fx _ := Fx.respRelation _ _ hd
    show _ = _
    ext v v'
    constructor
    · rintro ⟨x, y⟩
      refine ⟨by simpa [e] using x, fun a b i₀ i₁ h₀ h₁ => ?_⟩
      exact y a b i₀ i₁ (I.trans hd h₀) (I.trans hd h₁)
    · rintro ⟨x, y⟩
      refine ⟨by simpa [e] using x, fun a b i₀ i₁ h₀ h₁ => ?_⟩
      exact y a b i₀ i₁ (I.trans (I.symm hd) h₀) (I.trans (I.symm hd) h₁)

public structure Sig.ElimData (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (Γ : Ctx k n) (P : Tm k (n + 2))
    (ℓ : Nat) (e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)) (W : World)
    (ρ : Bool → ValEnv n) : Prop where
  wf : ⊢ Δ
  sound : Δ.Sound (Fin.castLE hk c) (le_of_lt (Fin.castLE hk c).isLt)
  adm : Δ.Admissible k W
  models : ∀ a b, Δ ⊨[W] ρ a ≡ ρ b ∶ Γ
  motive : Δ ∣ Γ ∷ (Δ.prefix hk)[c].indexTy ∷ μ c # 0 ⊨[W] P ≡ P ∶ 𝓤 ℓ
  methods : ∀ a b j, Δ ∣ Γ ∷ (Δ.prefix hk)[c].indexTy ∷
    ((Δ.prefix hk)[c].body j [/ ⇡ ((Δ.prefix hk)[c].total P) , # 0 ]) ⊨[W]
    e a j ≡ e b j ∶ (Δ.prefix hk)[c].methodTy j P

public theorem Sig.ElimData.index {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ) :
    ∃ ℓI ≤ Δ[Fin.castLE hk c].level, ⊨[W] Δ.indexVal (Fin.castLE hk c) ∼
      Δ.indexVal (Fin.castLE hk c) ∈[ℓI] Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) :=
  h.sound.index h.wf h.adm c.isLt

public theorem Sig.ElimData.motive_dec {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ)
    (a b : Bool) (r : i ~ i' ∈ₚ Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (x : v ~ v' ∈ₚ (Δ.fix (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) i) :
    ∃ R, ⊨[W] ⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ i ∷ v) ∼ ⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ i' ∷ v') ∈[ℓ] R := by
  obtain ⟨_, -, dI⟩ := h.index
  have dμ := Decode.mu (h.adm.fixed _ c.isLt) le_rfl r
  have hρ := ((h.models a b).cons (τ := (Δ.prefix hk)[c].indexTy)
    (by simpa [Sig.eval_indexTy] using dI) r).cons (τ := μ c # 0) (by simpa using dμ) x
  exact (h.motive.types hρ).1

public theorem Sig.ElimData.total {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ)
    (a b : Bool) (r : d ~ d' ∈ₚ Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) :
    ∃ R, (⊨[W] Dinf.app (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ a)) d ∼
      Dinf.app (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ b)) d' ∈[max Δ[Fin.castLE hk c].level ℓ] R) ∧
      ∀ x y p q, x ~ y ∈ₚ (Δ.fix (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) d →
        (Dinf.pair x p ~ Dinf.pair y q ∈ₚ R ↔
          p ~ q ∈ₚ Decode.per W (⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ d ∷ x)) (⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ d' ∷ y))) := by
  have dμ : ⊨[W] ⟦ Δ ∣ μ c # 0 ⟧ᵈ (ρ a ∷ d) ∼ ⟦ Δ ∣ μ c # 0 ⟧ᵈ (ρ b ∷ d')
      ∈[Δ[Fin.castLE hk c].level] (Δ.fix (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) d := by
    simpa using Decode.mu (h.adm.fixed _ c.isLt) le_rfl r
  obtain ⟨F, dS, hF⟩ := Decode.sigma_eval (dμ.cumul (le_max_left _ ℓ))
    fun x y rx => have ⟨R, e⟩ := h.motive_dec a b r rx; ⟨R, e.cumul (le_max_right _ ℓ)⟩
  refine ⟨_, by simpa [Decl.total] using dS, fun x y p q rx => ?_⟩
  obtain ⟨R, d⟩ := h.motive_dec a b r rx
  have e := hF x y _ _ rx d
  constructor
  · rintro ⟨-, hb⟩
    rw [Decode.per_eq d, ← e]
    simpa using hb
  · intro hb
    rw [Decode.per_eq d, ← e] at hb
    constructor
    · simpa using rx
    · simpa using hb

theorem Sig.ElimData.decodes {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ) :
    Decodes W (Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
      (Dinf.app (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ false)))
      (Dinf.app (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ false))) := by
  intro _ _ r
  obtain ⟨R, d, -⟩ := h.total false false r
  exact ⟨_, R, d⟩

noncomputable def Sig.ElimData.tot {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ) :
    ((Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) →ₚ PER D∞) :=
  h.decodes.fam

theorem Sig.ElimData.tot_dec {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ)
    (a b : Bool) (r : d ~ d' ∈ₚ Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) :
    ⊨[W] Dinf.app (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ a)) d ∼
      Dinf.app (⟦ Δ ∣ (Δ.prefix hk)[c].total P ⟧ᵈ (ρ b)) d' ∈[max Δ[Fin.castLE hk c].level ℓ]
        h.tot d := by
  have rd := PER.refl_left _ r
  obtain ⟨R, e, -⟩ := h.total a b r
  obtain ⟨R₀, e₀, -⟩ := h.total false a rd
  obtain ⟨R₁, e₁, -⟩ := h.total false false rd
  rw [Sig.ElimData.tot, Decodes.fib_eq h.decodes rd e₁, Decode.left_eq e₁ e₀, Decode.mid_eq e₀ e]
  exact e

theorem Sig.ElimData.tot_fib {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ)
    (a b : Bool) (r : d ~ d' ∈ₚ Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (hx : x ~ y ∈ₚ (Δ.fix (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) d) :
    Dinf.pair x p ~ Dinf.pair y q ∈ₚ h.tot d ↔
      p ~ q ∈ₚ Decode.per W (⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ d ∷ x)) (⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ d' ∷ y)) := by
  obtain ⟨R, e, hR⟩ := h.total a b r
  rw [Decode.left_eq (h.tot_dec a b r) e]
  exact hR x y p q hx

noncomputable def Sig.ElimData.pred {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ) :
    ((Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) →ₚ PER D∞) :=
  Sig.recFam (Δ.fix (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) W false
    (fun a i v => ⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ i ∷ v)) (fun a i v => Δ.recVal hk c (e a) (ρ a) i v)
    fun a b _ _ _ _ r x => have ⟨R, d⟩ := h.motive_dec a b r x; ⟨ℓ, R, d⟩

theorem Sig.ElimData.tot_leaf {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ)
    (hy : x ~ y ∈ₚ h.tot d) (r : D∞ →ₛ D∞ →ₛ D∞) (d' : D∞) : Dinf.graphLeaf r d' y = y := by
  obtain ⟨_, R, dd, xy⟩ := hy
  simp [Decl.total] at dd
  obtain ⟨A, F, dom, -, rfl⟩ := Decode.sigma_inv dd
  obtain ⟨_, _, _, _, entry, -, -, -, rfl⟩ := DecodeAt.mu_left dom
  cases (h.adm.fixed (Fin.castLE hk c) c.isLt).symm.trans entry
  obtain ⟨j, u, eu⟩ := Sig.fix_tagged (PER.symm _ xy.1)
  have hp := Dinf.tagOf_of_fst (eu ▸ Dinf.tagOf_inj j u : (Dinf.fst y).tagOf = some (.inj j))
  exact Dinf.graphLeaf_of_pair hp r d'

theorem Sig.ElimData.closed {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ) :
    Δ.Closed (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) h.pred := by
  have hΔ := h.wf
  have ih := h.sound
  have hW := h.adm
  have hc : (Fin.castLE hk c).val < k := c.isLt
  set c₀ := Fin.castLE hk c
  set S := Δ.stage c₀ W
  set lv := Δ[c₀].level
  set I := Δ.idx c₀ S
  set G := h.pred
  set T := h.tot
  set L := Dinf.graphLeaf (Δ.recVal hk c (e false) (ρ false))
  set M := Sig.mixFam T L
  intro i x y hr
  refine ⟨Sig.fix_closed hΔ ih hW hc i x y ?_, fun a b i₀ i₁ hi₀ hi₁ => ?_⟩
  · exact Sig.read_mono (X := G) hΔ ih hW hc (fun _ _ _ g => g.1) i x y hr
  obtain ⟨i', j, u, u', r, rfl, rfl, m⟩ := hr
  have := c₀.isLt
  have i₀₁ : i₀ ~ i₁ ∈ₚ I := I.trans (I.symm hi₀) hi₁
  have pos := Sig.body_varPositive hΔ c₀ j
  have hfin := hW.finite.stage Δ c₀
  have body : ∀ a' (Z : I →ₚ PER D∞), W.Fresh c₀ a' → c₀.val ≤ a' → ∀ d d', d ~ d' ∈ₚ I →
      ∃ ℓ₀ ≤ lv, ∃ R, ⊨[S.set a' lv I Z]
        Δ.bodyVal c₀ j (Dinf.fam a') d ∼ Δ.bodyVal c₀ j (Dinf.fam a') d' ∈[ℓ₀] R := by
    intro a' Z fresh ha d d' rd
    obtain ⟨sv, lev⟩ := Δ.stageLike_set hW.levels fresh I Z
    exact ih.body hΔ hW hc sv lev (hfin.set _ _ _ _) ha Z (by simp [World.set_apply, I, S]) j rd
  obtain ⟨N, hN⟩ := hW.finite
  have fG : W.Fresh c₀ c₀ := .inl rfl
  have fM : W.Fresh c₀ (max N s) := .inr ⟨le_max_right _ _, hN _ (le_max_left _ _)⟩
  have fT : W.Fresh c₀ (max N s + 1) := .inr ⟨by omega, hN _ (by omega)⟩
  have fT' : W.Fresh c₀ (max N s + 2) := .inr ⟨by omega, hN _ (by omega)⟩
  obtain ⟨ℓG, hℓG, RG, dG⟩ := body c₀ G fG le_rfl _ _ i₀₁
  obtain ⟨ℓG₀, hℓG₀, _, dG₀⟩ := body c₀ G fG le_rfl _ _ (I.refl_left i₀₁)
  obtain ⟨ℓM, hℓM, RM, dM⟩ := body _ M fM (by omega) _ _ i₀₁
  obtain ⟨ℓM₀, hℓM₀, _, dM₀⟩ := body _ M fM (by omega) _ _ (I.refl_left i₀₁)
  obtain ⟨ℓT, hℓT, RT, dT⟩ := body _ T fT (by omega) _ _ i₀₁
  obtain ⟨ℓT', hℓT', _, dT'⟩ := body _ T fT' (by omega) _ _ i₀₁
  obtain rfl := Decode.left_eq dG dG₀
  obtain rfl := Decode.left_eq dM dM₀
  have mG := m
  obtain ⟨svG, levG⟩ := Δ.stageLike_set hW.levels fG I G
  have shift := (ih.decodes hΔ hW hc svG levG (hfin.set _ _ _ _) le_rfl G
    (by simp [World.set_apply, I, S]) j).shift r hi₁ i₀₁
  rw [shift, Decode.per_eq dG] at mG
  have leaf : ∀ g : Bool, ∀ d d' x y, d ~ d' ∈ₚ I → x ~ y ∈ₚ G d →
      x ~ Dinf.pair y (Δ.recVal hk c (e g) (ρ g) d' y) ∈ₚ M d := by
    intro g d d' x y rd xy d₀ d₁ h₀ h₁
    obtain ⟨j', u₀, rfl⟩ := Sig.fix_tagged xy.1
    have eT : T _ = T _ := T.respRelation _ _ h₀
    have eF : Δ.fix c₀ S _ = Δ.fix c₀ S _ := (Δ.fix c₀ S).respRelation _ _ h₀
    have xF := xy.1
    rw [eF] at xF
    rw [Dinf.graphLeaf_pair, Dinf.graphLeaf_inj, eT]
    exact (h.tot_fib false g (I.trans (I.symm h₀) rd) xF).2 (xy.2 false g d₀ d' h₀ rd)
  have graph₁ := Tm.decode_graph_set _ (Δ.stage_none fG) (Δ.stage_none fM) (by omega) (leaf b)
    pos (dG.cumul hℓG) (dM.cumul hℓM) mG
  have graph₀ := Tm.decode_graph_set _ (Δ.stage_none fG) (Δ.stage_none fM) (by omega) (leaf a)
    pos (dG₀.cumul hℓG₀) (dM₀.cumul hℓM₀) (RG.refl_left mG)
  have norm := Tm.decode_norm_set _ (Δ.stage_none fM) (Δ.stage_none fT) (by omega)
    (X := M)
    (fun d d' x y rd xy => xy d d' (I.refl_left rd) rd)
    (fun d d' x y rd xy d₀ d₁ h₀ h₁ => by rw [Dinf.graphLeaf_idem]; exact xy d₀ d' h₀ rd)
    (fun d d' x y rd xy => by rw [h.tot_leaf xy]; exact xy)
    pos (dM.cumul hℓM) (dT.cumul hℓT) (RM.trans (RM.symm graph₀) graph₁)
  rw [(Tm.normDen_mapDen (fun _ _ _ => Dinf.graphLeaf_pair _ _ _ _) _ _ _ _ _ _).1,
    (Tm.normDen_mapDen (fun _ _ _ => Dinf.graphLeaf_pair _ _ _ _) _ _ _ _ _ _).1] at norm
  have dTot := Tm.decode_transfer_set _ (.inl pos) (Δ.stage_none fT) (Δ.stage_none fT')
    (by omega) (Δ.stage_le c₀ W) (Δ.stage_agree hW.levels c₀) (le_max_left lv ℓ)
    (fun _ _ rd => h.tot_dec a b rd) (dT.cumul hℓT) (dT'.cumul hℓT')
  obtain ⟨ℓI, -, dI⟩ := h.index
  have hρ := ((h.models a b).cons (τ := (Δ.prefix hk)[c].indexTy)
    (by simpa [Sig.eval_indexTy] using dI) i₀₁).cons
   
    (by rwa [Sig.eval_argTotal Δ hk c j P (ρ a), Sig.eval_argTotal Δ hk c j P (ρ b)]) norm
  obtain ⟨_, _, dm, xm⟩ := h.methods a b j _ _ hρ
  rw [Sig.eval_methodTy Δ hk c j P (ρ a), Sig.eval_methodTy Δ hk c j P (ρ b)] at dm
  obtain ⟨_, -, RB, dB, mB⟩ :=
    Sig.read_fix (X := G) hΔ ih hW hc (fun _ _ _ g => g.1) j r hi₁ i₀₁ m
  have t₁ := Sig.fix_intro hΔ ih hW hc j i₀₁ dB (Tm.comap_map _ 1 (∅ ∷ Dinf.fam c₀ ∷ i₀)
    (∅ ∷ Dinf.fam c₀ ∷ i₀) (Δ.recVal hk c (e a) (ρ a)) (Dinf.call Dinf.star) dB mB)
  have t₂ := Sig.fix_intro hΔ ih hW hc j i₀₁ dB (Tm.comap_map _ 1 (∅ ∷ Dinf.fam c₀ ∷ i₁)
    (∅ ∷ Dinf.fam c₀ ∷ i₁) (Δ.recVal hk c (e b) (ρ b)) (Dinf.call Dinf.star) dB (RB.symm mB))
  have t₃ := Sig.fix_intro hΔ ih hW hc j i₀₁ dB mB
  obtain ⟨_, dP₀⟩ := h.motive_dec a b i₀₁
    (PER.trans _ t₁ (PER.trans _ (PER.symm _ t₃) (PER.symm _ t₂)))
  obtain ⟨_, dP₁⟩ := h.motive_dec a b i₀₁ t₁
  obtain ⟨_, dP₃⟩ := h.motive_dec a b i₀₁ t₃
  beta_reduce
  rw [Sig.recVal_fix Δ hk c (e a) (ρ a) j, Sig.recVal_fix Δ hk c (e b) (ρ b) j,
    ← Decode.per_right dP₁ dP₃, ← Decode.per_left dP₀ dP₁, Decode.per_eq dP₀,
    Decode.left_eq dP₀ dm]
  exact xm

public theorem Sig.ElimData.induction {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e : Bool → Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (h : Δ.ElimData hk c Γ P ℓ e W ρ)
    (r : i ~ i' ∈ₚ Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W))
    (x : v ~ v' ∈ₚ (Δ.fix (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) i) (a b : Bool) :
    Δ.recVal hk c (e a) (ρ a) i v ~ Δ.recVal hk c (e b) (ρ b) i' v' ∈ₚ
      Decode.per W (⟦ Δ ∣ P ⟧ᵈ (ρ a ∷ i ∷ v)) (⟦ Δ ∣ P ⟧ᵈ (ρ b ∷ i' ∷ v')) :=
  (x h.pred h.closed).2 a b i i' (PER.refl_left _ r) r

@[expose]
public noncomputable def Sig.etaFam (Δ : Sig s) (hk : k ≤ s) (c : Fin k) (hW : Δ.Admissible k W)
    (ρ : Bool → ValEnv n) : ((Δ.idx (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) →ₚ PER D∞) :=
  Sig.recFam (Δ.fix (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) W none
    (fun _ i _ => Dinf.mu c i)
    (fun a i v => a.elim v fun b => Δ.recVal hk c
      (fun κ => Tm.ctor c κ ((Δ.prefix hk)[c].down κ # 1 # 0)) (ρ b) i v)
    fun _ _ _ _ _ _ r _ => ⟨_, _, Decode.mu (hW.fixed (Fin.castLE hk c) c.isLt) le_rfl r⟩

public theorem Sig.eta_closed {Δ : Sig s} {hk : k ≤ s} {c : Fin k} (hΔ : ⊢ Δ)
    (ih : Δ.Sound (Fin.castLE hk c) (le_of_lt (Fin.castLE hk c).isLt)) (hW : Δ.Admissible k W)
    (ρ : Bool → ValEnv n) :
    Δ.Closed (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W) (Δ.etaFam hk c hW ρ) := by
  have hc : (Fin.castLE hk c).val < k := c.isLt
  intro i x y hr
  refine ⟨Sig.fix_closed hΔ ih hW hc i x y ?_, fun a b i₀ i₁ hi₀ hi₁ => ?_⟩
  · exact Sig.read_mono (X := Δ.etaFam hk c hW ρ) hΔ ih hW hc (fun _ _ _ g => g.1) i x y hr
  obtain ⟨i', j, u, u', r, rfl, rfl, m⟩ := hr
  have i₀₁ := PER.trans _ (PER.symm _ hi₀) hi₁
  obtain ⟨_, -, RB, dB, mB⟩ :=
    Sig.read_fix (X := Δ.etaFam hk c hW ρ) hΔ ih hW hc (fun _ _ _ g => g.1) j r hi₁ i₀₁ m
  have t₃ := Sig.fix_intro hΔ ih hW hc j i₀₁ dB mB
  have dmu : ⊨[W] Dinf.mu c i₀ ∼ Dinf.mu c i₁ ∈[Δ[Fin.castLE hk c].level]
      (Δ.fix (Fin.castLE hk c) (Δ.stage (Fin.castLE hk c) W)) i₀ :=
    Decode.mu (hW.fixed (Fin.castLE hk c) c.isLt) le_rfl i₀₁
  beta_reduce
  rw [Decode.per_eq dmu]
  refine PER.trans _ ?_ (PER.trans _ (PER.symm _ t₃) ?_)
  · cases a with
    | none => exact t₃
    | some b =>
      rw [Option.elim_some, Sig.recVal_fix Δ hk c _ (ρ b) j]
      simp [Sig.eval_down Δ hk c j]
      exact Sig.fix_intro hΔ ih hW hc j i₀₁ dB (Tm.comap_map _ 1 (∅ ∷ Dinf.fam c ∷ i₀)
        (∅ ∷ Dinf.fam c ∷ i₀) _ (Dinf.call Dinf.star) dB mB)
  · cases b with
    | none => exact t₃
    | some b =>
      rw [Option.elim_some, Sig.recVal_fix Δ hk c _ (ρ b) j]
      simp [Sig.eval_down Δ hk c j]
      refine PER.symm _ (Sig.fix_intro hΔ ih hW hc j i₀₁ dB ?_)
      exact Tm.comap_map _ 1 (∅ ∷ Dinf.fam c ∷ i₁) (∅ ∷ Dinf.fam c ∷ i₁) _ (Dinf.call Dinf.star)
        dB (PER.symm _ mB)

public theorem Sig.ElimData.ofPair {Δ : Sig s} {hk : k ≤ s} {c : Fin k}
    {e₁ e₂ : Fin (Δ.prefix hk)[c].arity → Tm k (n + 2)} (hΔ : ⊢ Δ)
    (ih : Δ.Sound (Fin.castLE hk c) (le_of_lt (Fin.castLE hk c).isLt)) (hW : Δ.Admissible k W)
    (hρ : Δ ⊨[W] ρ₁ ≡ ρ₂ ∶ Γ)
    (vP : Δ ∣ Γ ∷ (Δ.prefix hk)[c].indexTy ∷ μ c # 0 ⊨[W] P ≡ P ∶ 𝓤 ℓ)
    (ve : ∀ j, Δ ∣ Γ ∷ (Δ.prefix hk)[c].indexTy ∷
      ((Δ.prefix hk)[c].body j [/ ⇡ ((Δ.prefix hk)[c].total P) , # 0 ]) ⊨[W]
      e₁ j ≡ e₂ j ∶ (Δ.prefix hk)[c].methodTy j P) :
    Δ.ElimData hk c Γ P ℓ (fun a => cond a e₂ e₁) W (fun a => cond a ρ₂ ρ₁) where
  wf := hΔ
  sound := ih
  adm := hW
  models a b := by
    cases a <;> cases b
    · exact hρ.refl_left
    · exact hρ
    · exact hρ.symm
    · exact hρ.symm.refl_left
  motive := vP
  methods a b j := by
    cases a <;> cases b
    · exact (ve j).trans (ve j).symm
    · exact ve j
    · exact (ve j).symm
    · exact (ve j).symm.trans (ve j)


end Realizability
