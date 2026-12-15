module
public import LogRank.PPTWedge.AmplifyIdentity

/-! Multiplication of product-state upper bounds under like-party regrouping. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C D I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J]

lemma normalized {P : Mat A} (hp : P.PosSemidef) (hne : P ≠ 0) :
    ∃ α : State A, P = P.trace.re • α.A := by
  have ht : (P.trace.re : ℂ) = P.trace := Complex.ext rfl (Complex.nonneg_iff.mp hp.trace_nonneg).2
  have hr : P.trace.re ≠ 0 := fun h => hne (hp.trace_eq_zero_iff.mp (by
    rw [← ht, h, Complex.ofReal_zero]))
  have hn := (Complex.nonneg_iff.mp hp.trace_nonneg).1
  refine ⟨⟨P.trace.re⁻¹ • P, hp.smul (inv_nonneg.mpr hn), ?_⟩, ?_⟩
  · rw [trace_smul, Complex.real_smul, Complex.ofReal_inv, ht]
    exact inv_mul_cancel₀ (mt hp.trace_eq_zero_iff.mp hne)
  · exact (smul_inv_smul₀ hr P).symm

lemma homogeneous {N : Mat (C × D)} {n : ℝ} (hs : ∀ γ δ, score N γ δ ≤ n)
    {P : Mat C} {Q : Mat D} (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    (N * (P ⊗ₖ Q)).trace.re ≤ (P.trace.re * Q.trace.re) * n := by
  by_cases h : P = 0
  · simp [h]
  by_cases g : Q = 0
  · simp [g]
  obtain ⟨γ, hγ⟩ := normalized hp h
  obtain ⟨δ, hδ⟩ := normalized hq g
  conv_lhs => rw [hγ, hδ, smul_kronecker, kronecker_smul, Matrix.mul_smul, Matrix.mul_smul,
    trace_smul, trace_smul, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hs γ δ)
    (mul_nonneg (Complex.nonneg_iff.mp hp.trace_nonneg).1 (Complex.nonneg_iff.mp hq.trace_nonneg).1)

lemma positive_term {P : Mat A} {Q : Mat B} {N : Mat (C × D)} {n : ℝ}
    (hp : P.PosSemidef) (hq : Q.PosSemidef) (hs : ∀ γ δ, score N γ δ ≤ n)
    (α : State (A × C)) (β : State (B × D)) :
    score (paired (P ⊗ₖ Q) N) α β ≤ score (P ⊗ₖ Q) α.leftMarg β.leftMarg * n := by
  rw [score, paired_condition, ← conditioned_trace _ _ _ _ hp]
  exact homogeneous hs (cond_psd hp α) (cond_psd hq β)

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
lemma sum_paired (f : I → Mat (A × B)) (N : Mat (C × D)) :
    paired (∑ i, f i) N = ∑ i, paired (f i) N := by
  ext
  simp only [paired, submatrix_apply, kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
lemma paired_sum (M : Mat (A × B)) (f : I → Mat (C × D)) :
    paired M (∑ i, f i) = ∑ i, paired M (f i) := by
  ext
  simp only [paired, submatrix_apply, kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

lemma score_sum (f : I → Mat (A × B)) (α : State A) (β : State B) :
    score (∑ i, f i) α β = ∑ i, score (f i) α β := by
  simp only [score, Matrix.sum_mul, trace_sum, Complex.re_sum]

/-- The second test needs a nonnegative upper bound. Its accepting effect
need not be separable. -/
theorem paired_bound {M : Mat (A × B)} {N : Mat (C × D)} {m n : ℝ}
    (hM : SepPositive M) (hm : ∀ α β, score M α β ≤ m) (hn : ∀ γ δ, score N γ δ ≤ n)
    (hn0 : 0 ≤ n) (α : State (A × C)) (β : State (B × D)) :
    score (paired M N) α β ≤ m * n := by
  obtain ⟨R, _, P, Q, hpq, rfl⟩ := hM
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hm α.leftMarg β.leftMarg) hn0)
  rw [sum_paired, score_sum, score_sum, Finset.sum_mul]
  exact sum_le_sum fun i _ => positive_term (hpq i).1 (hpq i).2 hn α β

end LogRank.PPT.Wedge
