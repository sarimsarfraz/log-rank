module
public import LogRank.PPTUniversal

/-!
# Real unit vectors and their projector distances
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Packing
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {I J X : Type} [Fintype I] [Fintype J]

/-- Vector in a real mark space, represented by its coordinates. -/
def UnitVec (u : I → ℝ) := ∑ i, u i ^ 2 = 1

/-- Half the squared distance between rank-one projectors. -/
def gap (u v : I → ℝ) := 1 - (∑ i, u i * v i)^2

def ray (u : I → ℝ) : Mat I :=
  vecMulVec (fun i => (u i : ℂ)) (star fun i => (u i : ℂ))

omit [Fintype I] in
lemma ray_apply (u : I → ℝ) (i j : I) : ray u i j = u i * (u j : ℂ) := by
  simp [ray,vecMulVec_apply]

lemma ray_trace (u : I → ℝ) : (ray u).trace = ↑(∑ i, u i ^ 2) := by
  simp only [Matrix.trace,diag_apply,ray_apply,Complex.ofReal_sum,Complex.ofReal_mul,sq]

omit [Fintype I] in
lemma ray_psd (u : I → ℝ) : (ray u).PosSemidef :=
  posSemidef_vecMulVec_self_star _

def form (T : Mat (I × J)) (A : Mat I) (B : Mat J) :=
  (T * (A ⊗ₖ B)).trace.re

/-- Lower bound on secants in the projector family. -/
def Secants (u : X → I → ℝ) (γ : ℝ) :=
  ∃ T : Mat (I × I), Test T ∧ ∀ x y, 2 * γ * gap (u x) (u y) ≤
    form T (ray (u x) - ray (u y)) (ray (u x) - ray (u y))

/-- Interpolation of the squared inner products after scaling by γ. -/
def Interpolates (u : X → I → ℝ) (γ : ℝ) :=
  ∃ T : Mat (I × I), Test T ∧ ∀ x y,
    form T (ray (u x)) (ray (u y)) = γ * (∑ i, u x i * u y i)^2

lemma form_sub (T : Mat (I × J)) (A C : Mat I) (B D : Mat J) :
    form T (A - C) (B - D) = form T A B + form T C D - form T C B - form T A D := by
  have e : (A - C) ⊗ₖ (B - D) = A ⊗ₖ B + C ⊗ₖ D - C ⊗ₖ B - A ⊗ₖ D := by
    ext i j
    simp only [kroneckerMap_apply,Matrix.sub_apply,Matrix.add_apply]
    ring
  simp only [form,e,Matrix.mul_sub,trace_sub,Complex.sub_re,Matrix.mul_add,trace_add,Complex.add_re]

variable {u v w : I → ℝ}

lemma UnitVec.inner (h : UnitVec u) : ∑ i, u i * u i = 1 := by
  simpa only [UnitVec,sq] using h

lemma UnitVec.gap_self (h : UnitVec u) : gap u u = 0 := by
  rw [gap,h.inner,one_pow,sub_self]

lemma gap_comm (u v : I → ℝ) : gap u v = gap v u := by
  rw [gap,gap]
  simp only [mul_comm]

lemma gap_upper (u v : I → ℝ) : gap u v ≤ 1 :=
  sub_le_self _ (sq_nonneg _)

lemma gap_eq (hu : UnitVec u) (hv : UnitVec v) :
    2 * gap u v = ∑ i, ∑ j, (u i * u j - v i * v j)^2 := by
  have he (i j : I) : (u i * u j - v i * v j)^2 =
      (u i * u i) * (u j * u j) + (v i * v i) * (v j * v j) -
      2 * (u i * v i) * (u j * v j) := by ring
  simp only [he,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
    hu.inner,hv.inner,gap]
  ring

lemma gap_triangle (hu : UnitVec u) (hv : UnitVec v) (hw : UnitVec w) :
    gap u v ≤ 2 * gap u w + 2 * gap v w := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [gap_eq hu hv,gap_eq hu hw,gap_eq hv hw,mul_add]
  simp only [Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  nlinarith [sq_nonneg (u i * u j + v i * v j - 2 * w i * w j)]

lemma Interpolates.secants {γ : ℝ} {v : X → I → ℝ} (h : Interpolates v γ)
    (hv : ∀ x, UnitVec (v x)) : Secants v γ := by
  obtain ⟨T,ht,hi⟩ := h
  refine ⟨T,ht,fun x y => ?_⟩
  rw [form_sub,hi,hi,hi,hi,(hv x).inner,(hv y).inner,gap]
  rw [show ∑ i, v y i * v x i = ∑ i, v x i * v y i by simp only [mul_comm]]
  exact le_of_eq (by ring)

end LogRank.PPT.Packing

