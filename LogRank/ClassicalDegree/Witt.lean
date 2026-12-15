module
public import LogRank.ClassicalDegree.Plane
public import LogRank.ClassicalDegree.FormsSpec

/-!
# A Witt decomposition over finite fields

The coordinate equivalence preserves the quadratic form itself.
No division by two is used. The final anisotropic tail has at most
two coordinates.
-/

@[expose] public section
noncomputable section
namespace LogRank.ClassicalDegree
open Module QuadraticMap
open scoped Classical

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]


abbrev Coord (n t : ℕ) := Index (Fin n) (Fin t)

variable {n t : ℕ}

def tailEquiv : (Coord 0 t → F) ≃ₗ[F] (Fin t → F) where
  toFun := tail
  invFun z := Sum.elim (Sum.elim Fin.elim0 Fin.elim0) z
  left_inv _ := by
    funext i
    rcases i with (i|i)|i
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def dropIndex : Coord n t → Coord (n+1) t
  | .inl (.inl i) => .inl (.inl i.succ)
  | .inl (.inr i) => .inl (.inr i.succ)
  | .inr i => .inr i

def peel : (Coord (n+1) t → F) ≃ₗ[F] (F × F) × (Coord n t → F) where
  toFun x := ((left x 0,right x 0),x ∘ dropIndex)
  invFun u := Sum.elim
    (Sum.elim (Fin.cases u.1.1 (left u.2)) (Fin.cases u.1.2 (right u.2))) (tail u.2)
  left_inv x := by
    funext i
    rcases i with (i|i)|i
    · cases i using Fin.cases <;> rfl
    · cases i using Fin.cases <;> rfl
    rfl
  right_inv u := by
    refine Prod.ext rfl ?_
    funext i
    rcases i with (i|i)|i <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma peel_form (q : (Fin t → F) → F) (x : Coord (n+1) t → F) :
    quadratic q x = left x 0 * right x 0 + quadratic q (x ∘ dropIndex) := by
  unfold quadratic dotProduct
  rw [Fin.sum_univ_succ,add_assoc]
  rfl

def HasDecomposition (Q : QuadraticForm F V) : Prop :=
  ∃ (n t : ℕ) (q : QuadraticForm F (Fin t → F)) (e : (Coord n t → F) ≃ₗ[F] V),
    2*n+t = finrank F V ∧ t ≤ 2 ∧ q.Anisotropic ∧ ∀ x, Q (e x) = quadratic q x

variable [FiniteDimensional F V] [Finite F] {Q : QuadraticForm F V}

lemma anisotropic_decomposition (h : Q.Anisotropic) : HasDecomposition Q := by
  let e := (finBasis F V).equivFun.symm
  refine ⟨0,finrank F V,Q.comp e.toLinearMap,tailEquiv.trans e,by simp,?_,?_,?_⟩
  · by_contra! h₃
    obtain ⟨x,hx,hy⟩ := isotropic Q h₃
    exact hx (h x hy)
  · intro v hv
    exact e.injective ((h (e v) hv).trans (_root_.map_zero e).symm)
  intro x
  simp only [quadratic,dotProduct,Finset.univ_eq_empty,Finset.sum_empty,zero_add]
  rfl

omit [Finite F] in
lemma Plane.extend (p : Plane Q) (h : HasDecomposition p.residual) : HasDecomposition Q := by
  obtain ⟨n,t,q,e,hd,ht,ha,hq⟩ := h
  let f := (peel.trans ((LinearEquiv.refl F (F × F)).prodCongr e)).trans p.equiv
  refine ⟨n+1,t,q,f,?_,ht,ha,?_⟩
  · have := p.dimension
    omega
  intro x
  change Q (p.equiv ((left x 0,right x 0),e (x ∘ dropIndex))) = quadratic q x
  rw [p.formula,hq,peel_form q x]

/-- Splitting hyperbolic planes terminates by the strict dimension drop. -/
theorem witt (hq : Nonsingular Q) : HasDecomposition Q := by
  suffices ∀ k : ℕ, finrank F V = k → HasDecomposition Q by exact this _ rfl
  intro k
  induction k using Nat.strong_induction_on generalizing V with
  | ind k ih =>
    intro hd
    by_cases ha : Q.Anisotropic
    · exact anisotropic_decomposition ha
    obtain ⟨p⟩ := hq.plane_of_isotropic ha
    apply p.extend
    have hh := p.dimension
    exact ih (finrank F p.W) (by omega) (p.nonsingular hq) rfl

end LogRank.ClassicalDegree
