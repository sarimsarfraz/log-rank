module
public import LogRank.ScaleNuclear.Basic
public import LogRank.SongBridge.Singular

/-! Continuity and the reduced singular-value formula for the trace norm. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleNuclear
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open SongZhang.Bridge Filter Topology
variable {I J L N : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype N]

lemma fnorm_continuous : Continuous (fnorm : Matrix I J ℝ → ℝ) := by
  unfold fnorm hs2
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_id.matrix_elem i j).pow 2).sqrt

theorem continuous : Continuous (nuclear : Matrix I J ℝ → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro A
  have h : Continuous (fun B => fnorm (B-A) * fnorm (1 : Mat J)) :=
    (fnorm_continuous.comp (continuous_id.sub continuous_const)).mul continuous_const
  have h' : Tendsto (fun B => fnorm (B-A) * fnorm (1 : Mat J)) (𝓝 A) (𝓝 0) := by
    simpa [fnorm,hs2] using h.tendsto A
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun _ => dist_nonneg)
  intro B
  dsimp only
  rw [Real.dist_eq]
  apply (variation _ _).trans
  simpa only [Matrix.mul_one] using schatten' (B-A) (1 : Mat J)

variable [DecidableEq L] {M : Matrix I J ℝ}

theorem svd_eq (e : SVD M L) : nuclear M = ∑ i, e.σ i := by
  have ha : (e.U * diagonal e.σ)ᵀ * (e.U * diagonal e.σ) =
      (diagonal e.σ)ᵀ * diagonal e.σ := by
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc e.Uᵀ,e.left,Matrix.one_mul]
  have hb : e.Vᵀ * e.V = (1 : Mat L)ᵀ * (1 : Mat L) := by
    rw [e.right,transpose_one,Matrix.one_mul]
  have hp := posSemidef_diagonal_iff.mpr (fun i => (e.pos i).le)
  conv_lhs => rw [e.split]
  rw [product_eq ha,flip,product_eq hb,Matrix.one_mul,transpose_eq,
    psd_eq hp,trace_diagonal]

theorem frob_bound (M : Matrix I J ℝ) :
    hs2 M ≤ nuclear M ^ 2 ∧ nuclear M ^ 2 ≤ M.rank * hs2 M := by
  obtain ⟨L,_,_,⟨e⟩⟩ := svd M
  rw [svd_eq e]
  constructor
  · rw [← e.mass]
    exact sum_sq_le_sq_sum_of_nonneg fun i _ => (e.pos i).le
  · have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : L => (1:ℝ)) e.σ
    simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,e.mass] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e.size) (hs2_nn _))

end LogRank.ScaleNuclear
