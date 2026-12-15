module
public import LogRank.ScaleBridge.Accuracy

/-! Selecting the degree without rounding the exponent of the rank. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleBridge
open ScaleBalance ScaleNuclear ScaleTransfer ScaleAlgebra Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


variable {α C c u t : ℝ}

def coefficient (C : ℝ) := 1/(100*C)
def onset (α c : ℝ) := max 16 (log (12 + 1/α) / c)
def degree (α c u : ℝ) := 9 + ⌈exp (c*u) / α⌉₊

lemma coefficient_range (h : 1 ≤ C) : 0 < coefficient C ∧ coefficient C ≤ 1 := by
  have : 0 < C := by linarith
  exact ⟨by unfold coefficient; positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

lemma degree_ge (α c u : ℝ) : 9 ≤ degree α c u := Nat.le_add_right _ _

lemma capacity (hα : 0 < α) (c u : ℝ) :
    exp (c*u) ≤ α * degree α c u := by
  rw [mul_comm α,← div_le_iff₀ hα]
  refine (Nat.le_ceil _).trans (Nat.cast_le.mpr ?_)
  exact Nat.le_add_left _ _

lemma log_degree (hα : 0 < α) (hc : 0 < c) (hu : onset α c ≤ u) :
    log (2+degree α c u:ℝ) ≤ 2*(c*u) := by
  have hu' : 16 ≤ u := (le_max_left _ _).trans hu
  have hu₀ : 0 ≤ u := by linarith
  have hh : 12+1/α ≤ exp (c*u) := by
    rw [← log_le_iff_le_exp (by positivity),mul_comm]
    exact (div_le_iff₀ hc).mp ((le_max_right _ _).trans hu)
  have hp : 1 ≤ exp (c*u) := one_le_exp_iff.mpr (mul_nonneg hc.le hu₀)
  rw [log_le_iff_le_exp (by positivity),two_mul,exp_add]
  calc
    _ ≤ (12 + 1/α) * exp (c*u) := by
      unfold degree
      push_cast
      have he := Nat.ceil_lt_add_one (by positivity : 0 ≤ exp (c*u)/α)
      linarith only [he,hp,show 1/α * exp (c*u) = exp (c*u)/α by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (exp_pos _).le

lemma degree_cost (hα : 0 < α) (hC : 1 ≤ C) (hu : onset α (coefficient C) ≤ u) :
    required C (degree α (coefficient C) u) ≤ exp (u^2/4) := by
  have h₀ : 0 < C := by linarith
  have h := log_degree hα (coefficient_range hC).1 hu
  apply (required_le hC (degree_ge _ _ _) h).trans
  rw [exp_le_exp,coefficient]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hC (sq_nonneg u),sq_nonneg u]

lemma dimension (hα : 0 < α) (ht : 0 ≤ t) (c u : ℝ) :
    exp t ≤ (exp (t * exp (-(c*u))) ^ α) ^ degree α c u := by
  have h := mul_le_mul_of_nonneg_left (capacity hα c u)
    (mul_nonneg ht (exp_pos (-(c*u))).le)
  rw [mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one] at h
  rw [← rpow_mul_natCast (exp_pos _).le,rpow_def_of_pos (exp_pos _),log_exp,exp_le_exp]
  exact h

/-- At large ranks the logarithm of the budget dominates both the accuracy
cost and the logarithm of the original rank's logarithm. -/
lemma growth (hc : 0 < c) (hc' : c ≤ 1) (hu : 16 ≤ u) (he : exp (u^2) = 2+t) :
    16 * exp (u^2/4) ≤ t * exp (-(c*u)) := by
  have hu₀ : 0 ≤ u := by linarith
  have hh : 32 * exp (u^2/4) * exp (c*u) ≤ exp (u^2) := by
    calc
      _ ≤ exp 31 * exp (u^2/4) * exp (c*u) := by
        gcongr
        linarith only [add_one_le_exp 31]
      _ ≤ _ := by
        rw [← exp_add,← exp_add,exp_le_exp]
        nlinarith only [hu,mul_le_mul_of_nonneg_right hc' hu₀]
  have h₁ : 1 ≤ exp (u^2/4) := one_le_exp_iff.mpr (by positivity)
  have h₂ : 1 ≤ exp (c*u) := one_le_exp_iff.mpr (mul_nonneg hc.le hu₀)
  rw [he] at hh
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  linarith only [hh,one_le_mul_of_one_le_of_one_le h₁ h₂]

end LogRank.ScaleBridge
