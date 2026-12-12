module

public import Mathlib.Computability.PartrecCode

-- Y. Fu, Recursive Models of General Inductive Types,
-- Fundamenta Informaticae 26(2), 115–131, 1996.
-- https://basics.sjtu.edu.cn/~yuxi/papers/FI-1996.pdf
--
-- Fu reads the argument types of a constructor with the recursive variable replaced by the
-- total per ω × ω (eq. (2), p. 5, and Formation, p. 8). He justifies the eliminator by
-- induction on the resulting rule set (p. 9). We take his own example of §5 (p. 10),
-- µX.[Π x:φ(X). X, X] with φ(X) = Π y:(X → A). X. Its constructor intro₁ takes an argument
-- t : (µ → A) → µ, and its constructor ⊥ is nullary. The case of intro₁ is f₁ = λ x y. y w,
-- with a constant motive, in the context w : µ → A, and we interpret w by a function z.
--
-- * intro_mem: the rule set contains an element intro₁ t.
-- * z_mem: z is an element of µ → A for every per µ on the rule set.
-- * realizer_exists: Fu's realizer exists, by the recursion theorem.
-- * realizer_diverges: every such realizer diverges on intro₁ t.
-- * induction_fails: so termination is not provable by induction on the rule set.
-- * not_mem_pi: the realizer is not an element of Π x:µ. P x when µ contains intro₁ t.
--
-- The rules check t only on the functions of ω × ω → A, which are defined on every number,
-- but the eliminator applies t to every function of µ → A.

namespace Fu

open Nat.Partrec Nat.Partrec.Code Denumerable Encodable Primrec Computable

@[expose]
public def app (e x : ℕ) : Part ℕ := (ofNat Code e).eval x

-- p. 5: the per π(A, B), with a constant B
@[expose]
public def Pi (A B : ℕ → ℕ → Prop) (f g : ℕ) : Prop :=
  ∀ a b, A a b → ∃ u ∈ app f a, ∃ v ∈ app g b, B u v

-- p. 6: the terminal per ω × ω, named ⟨0,1⟩
@[expose]
public def Tot : ℕ → ℕ → Prop := fun _ _ => True

-- p. 10: the constructor ⊥, coded ⟨intro₂, 0⟩
@[expose]
public def bot : ℕ := Nat.pair 2 0

-- p. 10: the constructor intro₁ : ((µ → A) → µ) → µ, coded ⟨intro₁, 1, t⟩
@[expose]
public def intro₁ (t : ℕ) : ℕ := Nat.pair 1 (Nat.pair 1 t)

variable (A : ℕ → ℕ → Prop)

-- pp. 5–7: the rule set Ṙ of µX.[Π x:φ(X). X, X], with φ(X) = Π y:(X → A). X,
-- read at X := ω × ω, with premises range(t) = {t · a | a ∈ π(ω × ω, A)}
inductive Rule : ℕ → Prop
  | bot : Rule bot
  | intro (t : ℕ) (ht : Pi (Pi Tot A) Tot t t)
      (hrange : ∀ a, Pi Tot A a a → ∀ v ∈ app t a, Rule v) : Rule (intro₁ t)

def shape (x : ℕ) : Bool :=
  decide (x = bot) ||
    (decide ((Nat.unpair x).1 = 1) && decide ((Nat.unpair (Nat.unpair x).2).1 = 1))

theorem shape_intro (t : ℕ) : shape (intro₁ t) = true := by
  simp [shape, intro₁]

theorem shape_bot : shape bot = true := by
  simp [shape]

theorem shape_zero : shape 0 = false := by
  simp [shape, bot, Nat.pair]

theorem Rule.shape (h : Rule A x) : shape x = true := by
  cases h
  · exact shape_bot
  · exact shape_intro _

local infixr:90 " ∘ₚ " => Primrec.comp
local infixr:90 " ∘ᶜ " => Computable.comp
local macro:90 hf:term:91 " ⊚₂ " "(" hg:term ", " hh:term ")" : term =>
  `(($hf).comp $hg $hh)

theorem tag_primrec : PrimrecPred fun x : ℕ => (Nat.unpair x).1 = 1 :=
  Primrec.eq ⊚₂ (fst ∘ₚ unpair, const 1)

theorem arity_primrec : PrimrecPred fun x : ℕ => (Nat.unpair (Nat.unpair x).2).1 = 1 :=
  Primrec.eq ⊚₂ (fst ∘ₚ unpair ∘ₚ snd ∘ₚ unpair, const 1)

theorem shape_primrec : Primrec shape :=
  Primrec.or ⊚₂ ((Primrec.eq ⊚₂ (Primrec.id, const bot)).decide,
    Primrec.and ⊚₂ (tag_primrec.decide, arity_primrec.decide))

-- z · x = a₀ on constructor values, and diverges elsewhere
def zFun (a₀ : ℕ) : ℕ →. ℕ := fun x => ((cond (shape x) (some a₀) none : Option ℕ) : Part ℕ)

theorem zFun_partrec (a₀ : ℕ) : Nat.Partrec (zFun a₀) :=
  Partrec.nat_iff.1 <| ofOption <| cond shape_primrec.to_comp (const _) (const _)

-- t · w runs w on 0, which is not a constructor value, and returns ⊥
def tFun : ℕ →. ℕ := fun w => (app w 0).map fun _ => bot

theorem tFun_partrec : Nat.Partrec tFun :=
  Partrec.nat_iff.1 <| (eval_part ⊚₂ (Computable.ofNat Code, const 0)).map (Computable.const bot).to₂

public noncomputable def z (a₀ : ℕ) : ℕ := encode (Classical.choose (exists_code.1 (zFun_partrec a₀)))

public noncomputable def t : ℕ := encode (Classical.choose (exists_code.1 tFun_partrec))

theorem app_z (a₀ x : ℕ) : app (z a₀) x = zFun a₀ x := by
  simp only [app, z, ofNat_encode]
  rw [Classical.choose_spec (exists_code.1 (zFun_partrec a₀))]

theorem app_t (w : ℕ) : app t w = (app w 0).map fun _ => bot := by
  simp only [app, t, ofNat_encode]
  rw [Classical.choose_spec (exists_code.1 tFun_partrec)]
  rfl

theorem app_t_of_dom (hu : u ∈ app w 0) : bot ∈ app t w := by
  rw [app_t]
  exact Part.mem_map _ hu

-- intro₁ t is in the rule set: the rules check t only on functions defined everywhere
theorem intro_mem : Rule A (intro₁ t) := by
  refine Rule.intro t ?_ ?_
  · intro a b hab
    obtain ⟨u, hu, -⟩ := hab 0 0 trivial
    obtain ⟨-, -, v, hv, -⟩ := hab 0 0 trivial
    exact ⟨bot, app_t_of_dom hu, bot, app_t_of_dom hv, trivial⟩
  · intro a _ v hv
    rw [app_t] at hv
    obtain ⟨_, _, rfl⟩ := (Part.mem_map_iff _).1 hv
    exact Rule.bot

-- p. 5: z ∈ µ → A for every per µ on the rule set, since P^α ⊂ I(Ṙ) × I(Ṙ)
theorem z_mem (ha₀ : A a₀ a₀) (M : ℕ → ℕ → Prop)
    (hM : ∀ x y, M x y → Rule A x ∧ Rule A y) : Pi M A (z a₀) (z a₀) := by
  intro x y hxy
  obtain ⟨hx, hy⟩ := hM x y hxy
  refine ⟨a₀, ?_, a₀, ?_, ha₀⟩
  · rw [app_z, zFun, hx.shape]; exact Part.mem_some _
  · rw [app_z, zFun, hy.shape]; exact Part.mem_some _

theorem app_t_z (a₀ : ℕ) : ¬ (app t (z a₀)).Dom := by
  rw [app_t, app_z, zFun, shape_zero]
  simp

-- p. 9: the realizer of rec(f₀, f₁) with f₀ = b₀ and f₁ = λ x y. y w, where w is z:
-- r · intro₁(t') ≃ (Λ x. r · (t' · x)) · z ≃ r · (t' · z) and r · ⊥ ≃ b₀
@[expose]
public def Realizer (a₀ b₀ r : ℕ) : Prop :=
  (∀ t', app r (intro₁ t') = (app t' (z a₀)).bind (app r)) ∧ app r bot = Part.some b₀

-- p. 9: the realizer exists by the recursion theorem
theorem realizer_exists (a₀ b₀ : ℕ) : ∃ r, Realizer a₀ b₀ r := by
  let isIntro : ℕ → ℕ := fun x =>
    if (Nat.unpair x).1 = 1 ∧ (Nat.unpair (Nat.unpair x).2).1 = 1 then 1 else 0
  let F : Code → ℕ →. ℕ := fun c x =>
    Nat.casesOn (motive := fun _ => Part ℕ) (isIntro x) (Part.some b₀) fun _ =>
      ((ofNat Code (Nat.unpair (Nat.unpair x).2).2).eval (z a₀)).bind c.eval
  have hIntro : Primrec isIntro :=
    Primrec.ite (tag_primrec.and arity_primrec) (Primrec.const 1) (Primrec.const 0)
  have hh : Partrec₂ fun (p : Code × ℕ) (_ : ℕ) =>
      ((ofNat Code (Nat.unpair (Nat.unpair p.2).2).2).eval (z a₀)).bind p.1.eval :=
    ((eval_part ⊚₂ (Computable.ofNat Code ∘ᶜ snd ∘ᶜ unpair ∘ᶜ snd ∘ᶜ unpair ∘ᶜ snd ∘ᶜ fst,
        const (z a₀))).bind
      (eval_part ⊚₂ (fst ∘ᶜ fst ∘ᶜ fst, snd)).to₂).to₂
  have hF : Partrec₂ F :=
    (Partrec.nat_casesOn_right (hIntro.to_comp ∘ᶜ Computable.snd)
      (Computable.const b₀) hh).of_eq fun p => by
        simp only [F]
  obtain ⟨c, hc⟩ := fixed_point₂ hF
  have happ : app (encode c) = c.eval := by
    funext x; simp [app]
  refine ⟨encode c, ?_, ?_⟩
  · intro t'
    rw [happ]
    conv_lhs => rw [hc]
    simp [F, isIntro, intro₁, app]
  · rw [happ, hc]
    simp [F, isIntro, bot]

theorem realizer_diverges (hr : Realizer a₀ b₀ r) :
    ¬ (app r (intro₁ t)).Dom := by
  rw [hr.1]
  intro h
  exact app_t_z a₀ h.1

-- p. 9: the induction on the rule set fails, since the realizer terminates
-- on the premises range(t) = {⊥} but not on the conclusion intro₁ t
public theorem induction_fails (hr : Realizer a₀ b₀ r) :
    (∀ a, Pi Tot A a a → ∀ v ∈ app t a, (app r v).Dom) ∧ ¬ (app r (intro₁ t)).Dom := by
  refine ⟨?_, realizer_diverges hr⟩
  intro a _ v hv
  rw [app_t] at hv
  obtain ⟨_, _, rfl⟩ := (Part.mem_map_iff _).1 hv
  rw [hr.2]
  trivial

-- p. 9: the realizer is not in Π x:µ. P x when µ contains intro₁ t
public theorem not_mem_pi (hr : Realizer a₀ b₀ r) (M P : ℕ → ℕ → Prop)
    (hM : M (intro₁ t) (intro₁ t)) : ¬ Pi M P r r := by
  intro h
  obtain ⟨u, hu, -⟩ := h _ _ hM
  exact realizer_diverges hr (Part.dom_iff_mem.2 ⟨u, hu⟩)

end Fu
