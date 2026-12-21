module

public import PositiveTT.Typing.Typing
import PositiveTT.Syntax.SyntaxProperties
import PositiveTT.Syntax.SignatureProperties

@[expose]
public def Ctx.embed (h : k ≤ s) (Γ : Ctx k n) : Ctx s n := fun i => (Γ i).embed h

@[simp]
public theorem Ctx.embed_nil (h : k ≤ s) : Ctx.embed (n := 0) h ∅ = ∅ :=
  funext fun i => Fin.elim0 i

@[simp]
public theorem Ctx.embed_cons (h : k ≤ s) (Γ : Ctx k n) (τ : Tm k n) :
    Ctx.embed h (Γ ∷ τ) = Ctx.embed h Γ ∷ τ.embed h := by
  funext i
  induction i using Fin.lastCases <;> simp [Ctx.embed]

public theorem LookupCtx.embed (h : k ≤ s) : Γ ∋ x ∶ τ → Ctx.embed h Γ ∋ x ∶ τ.embed h
  | .here => by simpa using LookupCtx.here
  | .there hx => by simpa using (LookupCtx.embed h hx).there

@[simp]
public theorem Tm.embed_embed (h₁ : k ≤ s) (h₂ : s ≤ s') (t : Tm k n) :
    (t.embed h₁).embed h₂ = t.embed (Nat.le_trans h₁ h₂) := by
  induction t <;> simp_all

@[simp]
public theorem Tm.embed_subst1 (h : k ≤ s) (t : Tm k (n + 1)) (u : Tm k n) :
    (t [/ u ]).embed h = t.embed h [/ u.embed h ] := by
  simp [Tm.subst1, Subst.single]

@[simp]
public theorem Tm.embed_subst2 (h : k ≤ s) (t : Tm k (n + 2)) (a b : Tm k n) :
    (t [/ a , b ]).embed h = t.embed h [/ a.embed h , b.embed h ] := by
  simp [Tm.subst2, Subst.double]

@[simp]
public theorem Tm.embed_ofClosed (h : k ≤ s) (t : Tm k 0) :
    (t.ofClosed : Tm k n).embed h = (t.embed h).ofClosed := by
  simp [Tm.ofClosed]

@[simp]
public theorem Sig.prefix_decl_indexTy (Δ : Sig s) (h : k ≤ s) (c : Fin k) :
    ((Δ.prefix h)[c].indexTy : Tm k n).embed h = Δ[c.castLE h].indexTy := by
  simp [Sig.decl, Decl.indexTy]

@[simp]
public theorem Sig.prefix_decl_body (Δ : Sig s) (h : k ≤ s) (c : Fin k) (j : Fin (Δ.prefix h)[c].arity) :
    ((Δ.prefix h)[c].body j : Tm k (n + 2)).embed h = Δ[c.castLE h].body j := by
  simp [Sig.decl]

@[simp]
public theorem Sig.prefix_decl_level (Δ : Sig s) (h : k ≤ s) (c : Fin k) :
    (Δ.prefix h)[c].level = Δ[c.castLE h].level := rfl

@[simp]
public theorem Subst.embed_nil (h : k ≤ s) : (Subst.nil : Subst 0 n k).embed h = Subst.nil :=
  funext fun i => Fin.elim0 i

@[simp]
public theorem Tm.embed_weakenUnder2 (h : k ≤ s) (t : Tm k (n + 2)) :
    t.weakenUnder2.embed h = (t.embed h).weakenUnder2 := by
  simp [Tm.weakenUnder2]

@[simp]
public theorem Sig.prefix_decl_total (Δ : Sig s) (h : k ≤ s) (c : Fin k) (P : Tm k (n + 2)) :
    ((Δ.prefix h)[c].total P).embed h = Δ[c.castLE h].total (P.embed h) := by
  simp [Decl.total, Sig.decl]

@[simp]
public theorem Sig.prefix_decl_recursor (Δ : Sig s) (h : k ≤ s) (c : Fin k)
    (e : Fin (Δ.prefix h)[c].arity → Tm k (n + 2)) :
    ((Δ.prefix h)[c].recursor e).embed h = Δ[c.castLE h].recursor (fun j => (e j).embed h) := by
  simp [Decl.recursor, Sig.decl]

@[simp]
public theorem Sig.prefix_decl_map (Δ : Sig s) (h : k ≤ s) (c : Fin k) (j : Fin (Δ.prefix h)[c].arity)
    (e : Fin (Δ.prefix h)[c].arity → Tm k (n + 2)) (a t : Tm k n) :
    ((Δ.prefix h)[c].map j e a t).embed h = Δ[c.castLE h].map j (fun i => (e i).embed h) (a.embed h) (t.embed h) := by
  simp [Decl.map, Subst.pair, Tm.embed_weaken]

@[simp]
public theorem Sig.prefix_decl_comap (Δ : Sig s) (h : k ≤ s) (c : Fin k) (j : Fin (Δ.prefix h)[c].arity)
    (a t : Tm k n) :
    ((Δ.prefix h)[c].comap j a t).embed h = Δ[c.castLE h].comap j (a.embed h) (t.embed h) := by
  simp [Decl.comap, Subst.pair]

@[simp]
public theorem Sig.prefix_decl_etaMethods (Δ : Sig s) (h : k ≤ s) (c : Fin k)
    (j : Fin (Δ.prefix h)[c].arity) :
    ((Δ.prefix h)[c].etaMethods j : Tm k (n + 2)).embed h = Δ[c.castLE h].etaMethods j := by
  simp [Decl.etaMethods]

@[simp]
public theorem Sig.prefix_decl_methodTy (Δ : Sig s) (h : k ≤ s) (c : Fin k) (j : Fin (Δ.prefix h)[c].arity)
    (P : Tm k (n + 2)) :
    ((Δ.prefix h)[c].methodTy j P).embed h = Δ[c.castLE h].methodTy j (P.embed h) := by
  simp [Decl.methodTy]

theorem DefEq.embed_of (h : k ≤ s) (e : Δ₀ = Δ.prefix h) (hd : Δ₀ ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ) :
    Δ ∣ Ctx.embed h Γ ⊢ t₁.embed h ≡ t₂.embed h ∶ τ.embed h := by
  induction hd with
  | symm _ ih => exact (ih e).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ e).trans (ih₂ e)
  | conv _ _ ih₁ ih₂ => exact (ih₁ e).conv (ih₂ e)
  | cumul _ hl ih => exact (ih e).cumul hl
  | var hx => exact DefEq.var (hx.embed h)
  | u => exact DefEq.u
  | top => exact DefEq.top
  | star => exact DefEq.star
  | topElim _ _ _ ihC ihd iht => simpa [-Sig.prefix] using DefEq.topElim (by simpa [-Sig.prefix] using ihC e) (by simpa [-Sig.prefix] using ihd e) (iht e)
  | topβ _ _ ihC ihd => simpa [-Sig.prefix] using DefEq.topβ (by simpa [-Sig.prefix] using ihC e) (by simpa [-Sig.prefix] using ihd e)
  | topη _ ih => exact DefEq.topη (ih e)
  | pi _ _ ih₁ ih₂ => exact DefEq.pi (ih₁ e) (by simpa [-Sig.prefix] using ih₂ e)
  | lam _ _ _ ih₁ ih₂ ih₃ => exact DefEq.lam (by simpa [-Sig.prefix] using ih₁ e) (ih₂ e) (by simpa [-Sig.prefix] using ih₃ e)
  | app _ _ ih₁ ih₂ => simpa [-Sig.prefix] using DefEq.app (ih₁ e) (ih₂ e)
  | lamβ _ _ ih₁ ih₂ => simpa [-Sig.prefix] using DefEq.lamβ (by simpa [-Sig.prefix] using ih₁ e) (ih₂ e)
  | lamη _ ih => simpa [-Sig.prefix] using DefEq.lamη (ih e)
  | sigma _ _ ih₁ ih₂ => exact DefEq.sigma (ih₁ e) (by simpa [-Sig.prefix] using ih₂ e)
  | pair _ _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    exact DefEq.pair (ih₁ e) (by simpa [-Sig.prefix] using ih₂ e) (ih₃ e) (by simpa [-Sig.prefix] using ih₄ e)
  | fst _ ih => exact DefEq.fst (ih e)
  | snd _ ih => simpa [-Sig.prefix] using DefEq.snd (ih e)
  | fstβ _ _ ih₁ ih₂ => exact DefEq.fstβ (ih₁ e) (by simpa [-Sig.prefix] using ih₂ e)
  | sndβ _ _ ih₁ ih₂ => simpa [-Sig.prefix] using DefEq.sndβ (ih₁ e) (by simpa [-Sig.prefix] using ih₂ e)
  | pairη _ ih => exact DefEq.pairη (ih e)
  | id _ _ _ ih₁ ih₂ ih₃ => exact DefEq.id (ih₁ e) (ih₂ e) (ih₃ e)
  | «refl» _ _ ih₁ ih₂ => exact DefEq.refl (ih₁ e) (ih₂ e)
  | j _ _ _ ihC ihd ihp => simpa [-Sig.prefix] using DefEq.j (by simpa [-Sig.prefix] using ihC e) (by simpa [-Sig.prefix] using ihd e) (ihp e)
  | jβ _ _ _ _ ih₁ ih₂ ihC ihd =>
    simpa [-Sig.prefix] using DefEq.jβ (ih₁ e) (ih₂ e) (by simpa [-Sig.prefix] using ihC e) (by simpa [-Sig.prefix] using ihd e)
  | mu _ ih => subst e; simpa [-Sig.prefix] using DefEq.mu (by simpa [-Sig.prefix] using ih rfl)
  | ctor _ _ ihj iht => subst e; simpa [-Sig.prefix] using DefEq.ctor (by simpa [-Sig.prefix] using ihj rfl) (by simpa [-Sig.prefix] using iht rfl)
  | elim _ _ _ _ ihP ihe ihj iht =>
    subst e
    simp [-Sig.prefix]
    exact DefEq.elim (by simpa [-Sig.prefix] using ihP rfl) (fun (k : Fin (Δ.prefix h)[_].arity) => by simpa [-Sig.prefix] using ihe k rfl)
      (by simpa [-Sig.prefix] using ihj rfl) (by simpa [-Sig.prefix] using iht rfl)
  | ctorβ _ _ _ _ ihP ihe ihj ihu =>
    subst e
    simp [-Sig.prefix]
    exact DefEq.ctorβ (by simpa [-Sig.prefix] using ihP rfl) (fun (k : Fin (Δ.prefix h)[_].arity) => by simpa [-Sig.prefix] using ihe k rfl)
      (by simpa [-Sig.prefix] using ihj rfl) (by simpa [-Sig.prefix] using ihu rfl)
  | elimη _ iht =>
    subst e
    simp [-Sig.prefix]
    exact DefEq.elimη (by simpa [-Sig.prefix] using iht rfl)

public theorem DefEq.embed (h : k ≤ s) (hd : Δ.prefix h ∣ Γ ⊢ t₁ ≡ t₂ ∶ τ) :
    Δ ∣ Ctx.embed h Γ ⊢ t₁.embed h ≡ t₂.embed h ∶ τ.embed h :=
  DefEq.embed_of h rfl hd
