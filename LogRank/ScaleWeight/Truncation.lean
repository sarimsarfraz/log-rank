module
public import LogRank.ScaleSlice.Gauge

/-! Truncating a rectangular matrix by products of contractions against its two sides. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleWeight
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleAlgebra ScaleTransfer ScaleSigns ScaleSlice
open SongZhang.Bridge

variable {X I J V U W Z : Type} [Fintype X] [Fintype I] [Fintype J]
  [Fintype V] [Fintype U] [Fintype W] [Fintype Z]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → W → ℝ} {z : X → Z → ℝ}
  {C : Matrix (W × Z) (V × U) ℝ} {M : Matrix I J ℝ}
  {a K D B R c b p T κ σ : ℝ} {n L : ℕ}

lemma isometry [DecidableEq J] (h : Mᵀ * M = 1) : Op M 1 := by
  refine Op.of_small fun v => ?_
  rw [← quad_gram,h,quad_one]

omit [Fintype J] in
lemma unit_col [DecidableEq J] (h : Mᵀ * M = 1) (j : J) : vnorm (M.col j) = 1 := by
  rw [vnorm,← gram_dot,h,Matrix.one_apply_eq,sqrt_one]

lemma diag_op [DecidableEq I] {f : I → ℝ} (hr : 0 ≤ R) (hf : ∀ i, |f i| ≤ R) :
    Op (diagonal f) R := by
  refine ⟨hr,fun v => ?_⟩
  rw [vnorm_iff (mul_nonneg hr (vnorm_nn _)),mul_pow,vnorm_sq,dot_sq,dot_sq,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Matrix.mulVec_diagonal,mul_pow,← sq_abs (f i)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hf i) _) (sq_nonneg _)

namespace Mode
variable {ι : Type} [Fintype ι] [DecidableEq ι] (e : SVD M ι)

def high (κ : ℝ) := univ.filter fun i => κ < e.σ i

lemma high_count (hk : 0 < κ) (hm : hs2 M ≤ R^2) :
    ((high e κ).card : ℝ) ≤ (R/κ)^2 := by
  rw [div_pow,le_div_iff₀ (by positivity)]
  calc
    _ = ∑ _ ∈ high e κ, κ^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ high e κ, e.σ i ^ 2 := sum_le_sum fun i hi =>
      pow_le_pow_left₀ hk.le (mem_filter.mp hi).2.le _
    _ ≤ ∑ i, e.σ i ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := e.mass.trans_le hm

def direction (i : ι) := (e.σ i)⁻¹ • e.V.col i

lemma dir_norm (hk : 0 < κ) (i : high e κ) :
    vnorm (direction e i.val) ≤ 1/κ := by
  rw [direction,vnorm_scale,unit_col e.right,mul_one,abs_of_pos (inv_pos.mpr (e.pos _)),one_div]
  simpa only [one_div] using one_div_le_one_div_of_le hk (mem_filter.mp i.property).2.le

lemma left_col (i : ι) : M *ᵥ direction e i = e.U.col i := by
  funext x
  have he := congrArg (fun A => A x i) e.first
  dsimp only [diagInv] at he
  rw [Matrix.mul_diagonal,mul_comm] at he
  rw [direction,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]
  exact he

lemma right_col (i : ι) : Mᵀ *ᵥ e.U.col i = e.σ i • e.V.col i := by
  have hn : Mᵀ * e.U = e.V * diagonal e.σ := by
    conv_rhs => lhs; rw [← e.second]
    rw [Matrix.mul_assoc,SongZhang.Bridge.cancel_diag e.pos,Matrix.mul_one]
  funext y
  have he := congrArg (fun A => A y i) hn
  rw [Matrix.mul_diagonal,mul_comm] at he
  exact he

lemma retained (κ : ℝ) :
    (∑ i : high e κ, vecMulVec (M *ᵥ direction e i.val) (Mᵀ *ᵥ e.U.col i.val)) =
      e.U * diagonal (fun i => if κ < e.σ i then e.σ i else 0) * e.Vᵀ := by
  simp only [left_col,right_col]
  ext x y
  simp only [Matrix.sum_apply,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,col_apply]
  rw [sum_coe_sort (high e κ) (fun i => e.U x i * (e.σ i * e.V y i)),
    high,sum_filter,Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal,transpose_apply]
  split <;> simp [mul_assoc]

lemma tail (hk : 0 < κ) :
    Op (M - ∑ i : high e κ, vecMulVec (M *ᵥ direction e i.val) (Mᵀ *ᵥ e.U.col i.val)) κ := by
  rw [retained]
  conv => arg 1; lhs; rw [e.split]
  rw [← Matrix.sub_mul,← Matrix.mul_sub,diagonal_sub]
  refine ((isometry e.left).on_left ?_).on_right (isometry e.right).transpose
  apply diag_op hk.le
  intro i
  split
  · simpa using hk.le
  next hh => rw [sub_zero,abs_of_pos (e.pos _)]; exact le_of_not_gt hh

end Mode

theorem truncate (hk : 0 < κ) (hm : hs2 M ≤ R^2) :
    ∃ (ι : Type) (_ : Fintype ι) (y : ι → J → ℝ) (x : ι → I → ℝ),
      (Fintype.card ι : ℝ) ≤ (R/κ)^2 ∧
      (∀ i, vnorm (y i) ≤ 1/κ) ∧ (∀ i, vnorm (x i) ≤ 1) ∧
      Op (M - ∑ i, vecMulVec (M *ᵥ y i) (Mᵀ *ᵥ x i)) κ := by
  obtain ⟨ι,_,_,⟨e⟩⟩ := svd M
  refine ⟨Mode.high e κ,inferInstance,fun i => Mode.direction e i.val,
    fun i => e.U.col i.val,?_,Mode.dir_norm e hk,fun i => (unit_col e.left _).le,Mode.tail e hk⟩
  rw [Fintype.card_coe]
  exact Mode.high_count e hk hm

end LogRank.ScaleWeight
