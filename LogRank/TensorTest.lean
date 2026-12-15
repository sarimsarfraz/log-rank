module

public import LogRank.TensorTest.Family

/-!
# Finite tensor tests independent of dimension

Use the same sequence of finite random vectors for every fixed number of
factors and every error tolerance. The energy is the sum of squared norms
of all tensor entries. The expected squared length of a contraction is
at most its energy. For positive energy the probability of squared length
at most `δ` times the energy is at most `ε`, once `n` is large enough.
The positive threshold and starting index are independent of dimensions.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace LogRank

open TensorTest

/-- An explicit quantitative estimate at every level `j ≤ n`. -/
theorem tensor_block_estimate (k j n : ℕ) (hj : 0 < j) (hn : j ≤ n)
    (I : Type) [Fintype I] [DecidableEq I] (J : I → Type)
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] (hk : Fintype.card I ≤ k) :
    Good (family (fun i => probes (J i) n)) (threshold j ^ k / 2) (k * err j) := by
  have h := family_good (fun i => probes (J i) n) (threshold_pos hj).le (err_nn j)
    (fun i => probes_good (J i) hj hn)
  exact h.mono
    (div_le_div_of_nonneg_right
      (pow_le_pow_of_le_one (threshold_pos hj).le (threshold_le hj) hk) (by norm_num))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (err_nn j))

/-- Finite replacement for the Gaussian estimates, valid for arbitrary
Hilbert-valued inputs in the chosen bases. -/
theorem finite_tensor_tests (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ j : ℕ, 0 < j ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ n : ℕ, j ≤ n → ∀ (I : Type) [Fintype I] [DecidableEq I] (J : I → Type)
      [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)], Fintype.card I ≤ k →
      Good (family (fun i => probes (J i) n)) δ ε := by
  obtain ⟨j, hj, he⟩ := choose_block k hε
  refine ⟨j, hj, threshold j ^ k / 2, div_pos (pow_pos (threshold_pos hj) k) (by norm_num), ?_⟩
  intro n hn I _ _ J _ _ hk
  exact (tensor_block_estimate k j n hj hn I J hk).mono le_rfl he

end LogRank
