module
public import LogRank.PowersEntropy.DPI.Overlap

/-!
# The finite variational formula behind data processing

In the two eigenbases, maximizing this trace expression is a separate
scalar quadratic problem in each matrix entry. The formula permits
singular input and reference states.
-/
@[expose] public section
noncomputable section
namespace LogRank.PowersEntropy.DPI
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] (ρ σ : State ι)

def den (t a b : ℝ) := (1-t)*a + t*b

def resolvent (t : ℝ) : ℝ :=
  ∑ i, ∑ j, weight ρ σ i j * ρ.eigen i / den t (ρ.eigen i) (σ.eigen j)

def value (t : ℝ) (X : Mat ι) : ℝ :=
  2 * (X * ρ.A).trace - (1-t) * (Xᵀ * X * ρ.A).trace - t * (X * Xᵀ * σ.A).trace

def coords (X : Mat ι) : Mat ι := σ.Uᵀ * X * ρ.U

lemma coords_one : coords ρ σ 1 = overlap ρ σ := by
  rw [coords,Matrix.mul_one,overlap]

lemma coords_transpose (X : Mat ι) : coords σ ρ Xᵀ = (coords ρ σ X)ᵀ := by
  rw [coords,coords,transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc]

lemma coords_surj : Function.Surjective (coords ρ σ) := by
  intro T
  refine ⟨σ.U * T * ρ.Uᵀ,?_⟩
  rw [coords,← Matrix.mul_assoc,← Matrix.mul_assoc,σ.U_left,
    one_mul,Matrix.mul_assoc,ρ.U_left,Matrix.mul_one]

lemma tr_pair (X Y : Mat ι) :
    (Xᵀ * Y * ρ.A).trace =
      ∑ i, ∑ j, ρ.eigen i * coords ρ σ X j i * coords ρ σ Y j i := by
  have he : (coords ρ σ X)ᵀ * coords ρ σ Y = ρ.Uᵀ * (Xᵀ * Y) * ρ.U := by
    rw [coords,coords,transpose_mul,transpose_mul,transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc σ.U,σ.U_right,one_mul]
  rw [ρ.resolution.trace_test]
  change (∑ i, (ρ.Uᵀ * (Xᵀ * Y) * ρ.U) i i * ρ.eigen i) = _
  rw [← he]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply,Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [transpose_apply]
  ring

lemma tr_linear (X : Mat ι) :
    (X * ρ.A).trace =
      ∑ i, ∑ j, ρ.eigen i * overlap ρ σ j i * coords ρ σ X j i := by
  simpa only [transpose_one,one_mul,coords_one] using tr_pair ρ σ 1 X

lemma tr_right (X : Mat ι) :
    (X * Xᵀ * σ.A).trace =
      ∑ i, ∑ j, σ.eigen j * coords ρ σ X j i * coords ρ σ X j i := by
  rw [Finset.sum_comm]
  simpa only [transpose_transpose,coords_transpose,transpose_apply] using tr_pair σ ρ Xᵀ Xᵀ

def term (t a b u x : ℝ) : ℝ := 2*(a*u*x) - (1-t)*(a*x*x) - t*(b*x*x)

lemma value_eq (t : ℝ) (X : Mat ι) :
    value ρ σ t X = ∑ i, ∑ j,
      term t (ρ.eigen i) (σ.eigen j) (overlap ρ σ j i) (coords ρ σ X j i) := by
  rw [value,tr_linear ρ σ,tr_pair ρ σ,tr_right ρ σ]
  simp only [term,Finset.mul_sum,← Finset.sum_sub_distrib]

variable {t a b : ℝ}

lemma den_nn (ht : 0 < t) (ht' : t < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ den t a b := add_nonneg (mul_nonneg (by linarith) ha) (mul_nonneg ht.le hb)

lemma den_ne (ht : 0 < t) (ht' : t < 1) (ha : 0 < a) (hb : 0 ≤ b) :
    0 < den t a b := add_pos_of_pos_of_nonneg (mul_pos (by linarith) ha) (mul_nonneg ht.le hb)

lemma term_le (ht : 0 < t) (ht' : t < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (u x : ℝ) :
    term t a b u x ≤ a * u^2 * a / den t a b := by
  rcases ha.eq_or_lt with rfl|ha
  · simp only [term,zero_mul,zero_div]
    nlinarith only [mul_nonneg ht.le (mul_nonneg hb (sq_nonneg x))]
  apply (le_div_iff₀ (den_ne ht ht' ha hb)).mpr
  unfold term
  nlinarith only [sq_nonneg (a*u - den t a b*x),
    show ((1-t)*(a*x*x) + t*(b*x*x)) * den t a b = (den t a b)^2*x^2 by
      unfold den; ring]

lemma term_eq (ht : 0 < t) (ht' : t < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (u : ℝ) :
    term t a b u (a*u/den t a b) = a * u^2 * a / den t a b := by
  rcases ha.eq_or_lt with rfl|ha
  · simp [term]
  have hd := (den_ne ht ht' ha hb).ne'
  unfold term
  field_simp
  unfold den
  ring

lemma value_le (ht : 0 < t) (ht' : t < 1) (X : Mat ι) :
    value ρ σ t X ≤ resolvent ρ σ t := by
  rw [value_eq,resolvent]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    term_le ht ht' (ρ.eigen_nonneg i) (σ.eigen_nonneg j) _ _

lemma attained (ht : 0 < t) (ht' : t < 1) :
    ∃ X : Mat ι, value ρ σ t X = resolvent ρ σ t := by
  let T : Mat ι := Matrix.of fun j i =>
    ρ.eigen i * overlap ρ σ j i / den t (ρ.eigen i) (σ.eigen j)
  obtain ⟨X,hX⟩ := coords_surj ρ σ T
  refine ⟨X,?_⟩
  rw [value_eq,resolvent,hX]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    term_eq ht ht' (ρ.eigen_nonneg i) (σ.eigen_nonneg j) _

end LogRank.PowersEntropy.DPI
