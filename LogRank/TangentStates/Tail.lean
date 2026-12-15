module
public import LogRank.TangentStates.Mixed

/-! Upper tail of the spectral log-likelihood ratio under the overlap law. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R Z : State ι} {M α : ℝ}

lemma tail_term (x y p v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 0 < M) :
    (if M^2*y < x then x*p^2 else 0) ≤
      2 * ((√x*p - √M*v*√y)^2) + 2/M * x * v^2 := by
  split
  · next h =>
    have h₁ : (√M*v*√y)^2 ≤ 1/M * x * v^2 := by
      rw [mul_pow,mul_pow,sq_sqrt hy,sq_sqrt hm.le]
      have hv : M*y ≤ 1/M*x := by
        rw [one_div,inv_mul_eq_div,le_div_iff₀ hm]
        linarith
      linarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg v)]
    have he : (√x*p)^2 = x*p^2 := by rw [mul_pow,sq_sqrt hx]
    linarith only [he,h₁,sq_nonneg (√x*p - 2*(√M*v*√y)),
      show 2/M*x*v^2 = 2*(1/M*x*v^2) by ring]
  · positivity

lemma rows_weight {V : Mat ι} (hv : Small V) (R : State ι) (hm : 0 < M) :
    (∑ i, ∑ j, 2/M * R.eigen i * (V i j)^2) ≤ 2/M := by
  simp_rw [← mul_sum]
  calc
    _ ≤ ∑ i, 2/M * R.eigen i :=
      sum_le_sum fun i _ => mul_le_of_le_one_right
        (mul_nonneg (by positivity) (R.eigen_nonneg _)) (col_l2 hv i)
    _ = _ := by rw [← mul_sum,R.eigen_sum,mul_one]

theorem Rare.tail (h : Rare R Z M α) (hM : 1 ≤ M) :
    TangentStates.tail R Z (M^2) ≤ 2*M^(-α) + 2/M := by
  have hm : 0 < M := by linarith
  obtain ⟨V,hv,he⟩ := h.residue hM
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
    (rows_weight hv R hm))
  simp only [TangentStates.tail,hs2,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => tail_term _ _ _ _
    (R.eigen_nonneg i) (Z.eigen_nonneg j) hm

end LogRank.TangentStates
