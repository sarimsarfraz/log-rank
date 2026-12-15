module
public import LogRank.TangentArity.Upper
public import LogRank.TangentArity.Price

/-! A block scalar upper bound on the anchor covariance. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

variable {I V X : Type} [Fintype I] [Fintype V] [Fintype X] [DecidableEq I] [DecidableEq V]
  {μ : Law X} (ξ : State V)

def bucketRoot : Mat V :=
  (PowersBlocks.Spectrum.ofState ξ).rot (fun i => √(height (code ξ i)))

lemma rootTranspose : (bucketRoot ξ)ᵀ = bucketRoot ξ :=
  (PowersBlocks.Spectrum.ofState ξ).transpose _

lemma rootSquare :
    bucketRoot ξ * (bucketRoot ξ)ᵀ =
      (PowersBlocks.Spectrum.ofState ξ).rot (fun i => height (code ξ i)) := by
  rw [rootTranspose,bucketRoot,PowersBlocks.Spectrum.rot_mul]
  congr 1
  ext i
  exact mul_self_sqrt (height_pos (dimension ξ) _).le

lemma rootLower : Dom ξ.A (bucketRoot ξ * (bucketRoot ξ)ᵀ) := by
  intro v
  rw [rootSquare,← PowersBlocks.Spectrum.ofState_mat ξ,PowersBlocks.Spectrum.mat,
    PowersBlocks.Spectrum.qrot,PowersBlocks.Spectrum.qrot]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact le_height (dimension ξ) (ξ.eigen_nonneg i) (ξ.spectrum.le_one i)

lemma rootUpper :
    Dom (bucketRoot ξ * (bucketRoot ξ)ᵀ)
      ((4:ℝ) • ξ.A + (1/(Fintype.card V:ℝ)) • (1:Mat V)) := by
  intro v
  rw [rootSquare,quad_plus,quad_smul,quad_smul,quad_one,← PowersBlocks.Spectrum.ofState_mat ξ,
    PowersBlocks.Spectrum.mat,PowersBlocks.Spectrum.qrot,PowersBlocks.Spectrum.qrot,
    ← (PowersBlocks.Spectrum.ofState ξ).squares v,Finset.mul_sum,Finset.mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc,← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine (height_bound (dimension ξ) (ξ.eigen_nonneg i)).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right
    (by
      have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
      rw [log_inv] at hh
      rw [show (4:ℝ) = 2*2 by norm_num,← le_log_iff_exp_le (by norm_num),
        log_mul (by norm_num) (by norm_num)]
      linarith only [hh] : exp 1 ≤ 4) (ξ.eigen_nonneg i)) le_rfl

lemma root_action (j : Bin V) :
    (slices ξ).F j * bucketRoot ξ = √(height j) • (slices ξ).F j := by
  let s := PowersBlocks.Spectrum.ofState ξ
  change s.rot _ * s.rot _ = _ • s.rot _
  rw [s.rot_mul]
  have he (f : V → ℝ) (t : ℝ) : t • s.rot f = s.rot (fun i => t*f i) := by
    change _ = s.U * diagonal (t • f) * s.Uᵀ
    rw [PowersBlocks.Spectrum.rot,diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]
  rw [he]
  congr 1
  ext i
  by_cases h : code ξ i = j <;> simp [h]

lemma lifted_root (ρ : State (I × V)) (j : Bin V) :
    (Second.test ρ).F j * ((1:Mat I) ⊗ₖ bucketRoot ρ.marginal) =
      √(height j) • (Second.test ρ).F j := by
  change embedMat _ * _ = _ • embedMat _
  rw [lift_eq,← embed_mul,root_action]
  ext i k
  simp [embedMat,mul_ite]

omit [DecidableEq I] in
lemma root_cov (u : Signal μ I) (a : Signal μ V) :
    Upper a (bucketRoot (u.prod a).ensemble.state.marginal) := by
  rw [second_marginal]
  exact rootLower a.ensemble.state

end LogRank.TangentArity.Cut
