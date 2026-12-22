module

public import PositiveTT.OperationalSemantics.Reduction

section

set_option hygiene false

notation:40 Δ:41 "⊢" t:41 "⟶ₕ" u:41 => HeadStep Δ t u

public inductive HeadStep (Δ : Sig s) : Tm s n → Tm s n → Prop where
  | appLam (b : Tm s (n + 1)) (a : Tm s n) : Δ ⊢ Tm.app (ƛ b) a ⟶ₕ b [/ a ]
  | fstPair (a b : Tm s n) : Δ ⊢ pr₁ ⸨ a , b ⸩ ⟶ₕ a
  | sndPair (a b : Tm s n) : Δ ⊢ pr₂ ⸨ a , b ⸩ ⟶ₕ b
  | jRefl (d : Tm s n) : Δ ⊢ J d refl ⟶ₕ d
  | topElimStar (d : Tm s n) : Δ ⊢ Tm.topElim d ⋆ ⟶ₕ d
  | elimCtor (k : Fin a) (e : Fin a → Tm s (n + 2)) (j u : Tm s n) :
      Δ ⊢ Tm.elim c a e j (Tm.ctor c₂ k u) ⟶ₕ e k [/ j , Δ.elimArg c a k e j u ]
  | appFun : Δ ⊢ f ⟶ₕ f' → Δ ⊢ Tm.app f a ⟶ₕ Tm.app f' a
  | fst : Δ ⊢ p ⟶ₕ p' → Δ ⊢ pr₁ p ⟶ₕ pr₁ p'
  | snd : Δ ⊢ p ⟶ₕ p' → Δ ⊢ pr₂ p ⟶ₕ pr₂ p'
  | jPath : Δ ⊢ p ⟶ₕ p' → Δ ⊢ J d p ⟶ₕ J d p'
  | topElimTarget : Δ ⊢ t ⟶ₕ t' → Δ ⊢ Tm.topElim d t ⟶ₕ Tm.topElim d t'
  | elimTarget : Δ ⊢ t ⟶ₕ t' → Δ ⊢ Tm.elim c a e j t ⟶ₕ Tm.elim c a e j t'

end

public abbrev HeadSteps (Δ : Sig s) : Tm s n → Tm s n → Prop :=
  Relation.ReflTransGen (HeadStep Δ)

notation:40 Δ:41 "⊢" t:41 "⟶ₕ*" u:41 => HeadSteps Δ t u

public theorem HeadStep.step (h : Δ ⊢ t ⟶ₕ u) : Δ ⊢ t ⟶ u := by
  induction h <;> constructor <;> assumption

public theorem HeadSteps.steps (h : Δ ⊢ t ⟶ₕ* u) : Δ ⊢ t ⟶* u :=
  h.lift id fun _ _ => HeadStep.step

public theorem HeadStep.det (h₁ : Δ ⊢ t ⟶ₕ u₁) (h₂ : Δ ⊢ t ⟶ₕ u₂) : u₁ = u₂ := by
  induction h₁ with
  | appFun h ih => cases h₂ with
    | appFun h' => rw [ih h']
    | appLam => cases h
  | fst h ih => cases h₂ with
    | fst h' => rw [ih h']
    | fstPair => cases h
  | snd h ih => cases h₂ with
    | snd h' => rw [ih h']
    | sndPair => cases h
  | jPath h ih => cases h₂ with
    | jPath h' => rw [ih h']
    | jRefl => cases h
  | topElimTarget h ih => cases h₂ with
    | topElimTarget h' => rw [ih h']
    | topElimStar => cases h
  | elimTarget h ih => cases h₂ with
    | elimTarget h' => rw [ih h']
    | elimCtor => cases h
  | elimCtor k e j u =>
    generalize hT : Tm.ctor _ (k : Nat) u = T at h₂
    cases h₂ with
    | elimCtor k' =>
      obtain ⟨-, hk, rfl⟩ := Tm.ctor.inj hT
      obtain rfl := Fin.ext hk
      rfl
    | elimTarget h => subst hT; cases h
  | _ => cases h₂ <;> first | rfl | (rename_i h; cases h)

public theorem HeadStep.of_eq (h : Δ ⊢ t ⟶ₕ u) (e : u = u') : Δ ⊢ t ⟶ₕ u' := e ▸ h

public theorem Tm.IsIntro.stuck (h : t.IsIntro) (hs : Δ ⊢ t ⟶ₕ v) : False := by
  cases h <;> cases hs

public theorem HeadSteps.confluent (h₁ : Δ ⊢ t ⟶ₕ* v) (h₂ : Δ ⊢ t ⟶ₕ* u) (iv : v.IsIntro) :
    Δ ⊢ u ⟶ₕ* v := by
  induction h₂ with
  | «refl» => exact h₁
  | tail _ s ih =>
    rcases ih.cases_head with rfl | ⟨_, s', r⟩
    · exact (iv.stuck s).elim
    · exact s'.det s ▸ r

public theorem HeadSteps.intro_unique (h₁ : Δ ⊢ t ⟶ₕ* v₁) (h₂ : Δ ⊢ t ⟶ₕ* v₂) (i₁ : v₁.IsIntro)
    (i₂ : v₂.IsIntro) : v₁ = v₂ :=
  (h₂.confluent h₁ i₂).cases_head.resolve_right fun ⟨_, s, _⟩ => i₁.stuck s
