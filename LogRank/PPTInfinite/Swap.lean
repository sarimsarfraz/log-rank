module
public import LogRank.PPTInfinite.Factor

/-! One independent extra site may be exchanged with each retained position. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Site
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B : Type} [Fintype A] [Fintype B]
    {R S U : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U]


def replace (s : Finset R) (x z : R → B) : R → B :=
  fun r => if r ∈ s then z r else x r

omit [Fintype R] [Fintype A] [Fintype B] in
lemma exchange_adjoin (a : A) (x z : R → B) {s : Finset R} {i : R} (hi : i ∉ s) :
    reorder (Equiv.swap none (some i)) (adjoin A B R ((a,replace s x z),z i)) =
      adjoin A B R ((a,replace (insert i s) x z),x i) := by
  refine Prod.ext rfl ?_
  funext j
  change Option.elim (Equiv.swap none (some i) j) (z i) (replace s x z) =
    Option.elim j (x i) (replace (insert i s) x z)
  cases j with
  | none => simp [replace,Option.elim,hi]
  | some j =>
    by_cases he : j = i
    · subst j
      simp [replace,Option.elim]
    · simp [replace,Option.elim,he,Equiv.swap_apply_of_ne_of_ne]

variable {M : Mat (A × (R → B))} {G : State (A × (Option R → B))} {β : State B}

lemma swap_all (h : Symmetric G) (he : (G.pull (adjoin A B R)).A = M ⊗ₖ β.A)
    (a a' : A) (x y z w : R → B) (s : Finset R) :
    M (a,x) (a',y) * ∏ i ∈ s, β.A (z i) (w i) =
      M (a,replace s x z) (a',replace s y w) * ∏ i ∈ s, β.A (x i) (y i) := by
  induction s using Finset.induction_on with
  | empty =>
    have hr (v t : R → B) : replace ∅ v t = v := funext fun _ => by simp [replace]
    simp only [hr,prod_empty]
  | @insert i s hi ih =>
    have hs := h (Equiv.swap none (some i)) (adjoin A B R ((a,replace s x z),z i))
      (adjoin A B R ((a',replace s y w),w i))
    rw [exchange_adjoin _ _ _ hi,exchange_adjoin _ _ _ hi] at hs
    have hk (p q : (A × (R → B)) × B) :
        G.A (adjoin A B R p) (adjoin A B R q) = M p.1 q.1 * β.A p.2 q.2 :=
      congrArg (fun P => P p q) he
    rw [hk,hk] at hs
    rw [prod_insert hi,prod_insert hi,mul_comm (β.A (z i) _),← mul_assoc,ih]
    dsimp only at hs
    rw [← mul_assoc,hs]
    ring

def power (R : Type) [Fintype R] (α : State A) (β : State B) : Mat (A × (R → B)) :=
  Matrix.of fun x y => α.A x.1 y.1 * ∏ r, β.A (x.2 r) (y.2 r)

lemma factor_all (h : Symmetric G) (he : (G.pull (adjoin A B R)).A = M ⊗ₖ β.A)
    (ρ : State (A × (R → B))) (hρ : ρ.A = M) :
    M = power R ρ.leftMarg β := by
  ext ⟨a,x⟩ ⟨b,y⟩
  have hh := sum_congr (s₁ := univ) (s₂ := univ) rfl
    (fun z _ => swap_all h he a b x y z z univ)
  have ht : (∑ z : R → B, ∏ i, β.A (z i) (z i)) = 1 := by
    rw [← Fintype.prod_sum (fun _ i => β.A i i)]
    have hs : ∑ i, β.A i i = 1 := β.tr
    simp only [hs,prod_const_one]
  have hr (x z : R → B) : replace univ x z = z := funext fun _ => by simp [replace]
  simp only [hr,← Finset.mul_sum,ht,mul_one,← Finset.sum_mul] at hh
  rw [power,of_apply,State.leftMarg_apply,hρ]
  exact hh

end LogRank.PPT.Site
