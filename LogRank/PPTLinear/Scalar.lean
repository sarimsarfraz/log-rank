module
public import LogRank.PPTLinear.Spec

/-!
# Quadratic upper bounds for scalar relative entropy
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Linear
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

lemma scalar_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a*(log a-log b) - a + b ≤ (a-b)^2 / b := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos ha hb)) ha.le
  rw [log_div ha.ne' hb.ne'] at h
  calc
    _ ≤ a*(a/b-1) - a + b := add_le_add (sub_le_sub h le_rfl) le_rfl
    _ = _ := by field_simp; ring
  
lemma log_center {x : ℝ} (hx : 1 ≤ x) : log x ≤ (x - x⁻¹)/2 := by
  let f (t : ℝ) := (t - t⁻¹)/2 - log t
  have hder (t : ℝ) (ht : 0 < t) : HasDerivAt f ((1-t⁻¹)^2/2) t := by
    have h := (((hasDerivAt_id' t).sub ((hasDerivAt_id' t).inv ht.ne')).div_const 2).sub
      (Real.hasDerivAt_log ht.ne')
    have he : (1 - -1 / t^2) / 2 - t⁻¹ = (1 - t⁻¹)^2/2 := by
      field_simp
      ring
    rw [← he]
    exact h
  have hm : MonotoneOn f (Set.Ioi 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (f':=fun t => (1-t⁻¹)^2/2)
    · exact fun t ht => (hder t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hder t (interior_subset ht)).hasDerivWithinAt
    · exact fun t _ => by positivity
  have h := hm (show (1:ℝ) ∈ Set.Ioi 0 from zero_lt_one)
    (show x ∈ Set.Ioi 0 from zero_lt_one.trans_le hx) hx
  simp only [f,inv_one,log_one,sub_self,zero_div] at h
  exact sub_nonneg.mp h

lemma log_bound_dir {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hle : b ≤ a) :
    (a-b)*(log a-log b) ≤ ((a-b)^2 / b + (a-b)^2 / a)/2 := by
  have h := log_center ((one_le_div hb).mpr hle)
  rw [log_div ha.ne' hb.ne'] at h
  exact (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hle)).trans_eq
    (by field_simp; ring)

lemma log_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a-b)*(log a-log b) ≤ ((a-b)^2 / b + (a-b)^2 / a)/2 := by
  rcases le_total b a with h|h
  · exact log_bound_dir ha hb h
  rw [← neg_sub b a,← neg_sub (log b) (log a),neg_mul_neg,neg_sq, add_comm]
  exact log_bound_dir hb ha h

end LogRank.PPT.Linear
