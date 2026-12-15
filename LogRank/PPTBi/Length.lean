module
public import LogRank.PPTBi.Spec

/-! A telescoping bound for the cost of all length increases. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Bi
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Mirror Real

/-- The inequality 2 + 11√(2/3) ≤ 11 gives a finite bound without a limit of sums. -/
lemma length_cost {k l : ℕ} (hk : 0 < k) (hl : 3*k ≤ 2*l) {D : ℝ} (hD : 0 ≤ D) :
    2 * √(D / k) + 11 * √(D / l) ≤ 11 * √(D / k) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hl' : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hp : (121:ℝ) * k ≤ 81 * l := by
    exact_mod_cast (show 121*k ≤ 81*l by omega)
  have he : 11 * √(D / l) ≤ 9 * √(D / k) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),← mul_div_assoc,
      ← mul_div_assoc,div_le_div_iff₀ hl' hk']
    nlinarith only [mul_le_mul_of_nonneg_left hp hD]
  linarith only [he]

end LogRank.PPT.Bi
