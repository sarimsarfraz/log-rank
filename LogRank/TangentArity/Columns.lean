module
public import LogRank.TangentArity.WindowTrace
public import LogRank.TangentArity.Pieces

/-! A matrix of weighted signal columns, sliced by the anchor measurement. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

variable {X H I V Z W : Type} [Fintype X] [Fintype H] [Fintype I] [Fintype V]
  [Fintype Z] [Fintype W] {μ : Law X}

def joinCols (F : H → Matrix Z X ℝ) : Matrix Z (H × X) ℝ :=
  Matrix.of fun z hx => F hx.1 z hx.2

omit [Fintype Z] [Fintype W] in
lemma join_product (F : H → Matrix Z X ℝ) (G : H → Matrix W X ℝ) :
    joinCols F * (joinCols G)ᵀ = ∑ j, F j * (G j)ᵀ := by
  ext i k
  simp only [joinCols,of_apply,Matrix.mul_apply,transpose_apply,Fintype.sum_prod_type,
    Matrix.sum_apply]

def points (a : Signal μ V) : Matrix V X ℝ := Matrix.of fun v x => √(μ x)*a.v x v

lemma point_col (a : Signal μ V) (x : X) : (points a).col x = √(μ x) • a.v x := rfl

lemma point_cov (a : Signal μ V) : points a * (points a)ᵀ = a.ensemble.state.A := by
  ext i j
  rw [TangentStates.signal_entry]
  simp only [points,Matrix.mul_apply,of_apply,transpose_apply,Law.E]
  exact sum_congr rfl fun x _ => by rw [mul_mul_mul_comm,mul_self_sqrt (μ.nn x)]

variable [DecidableEq I] [DecidableEq V] (u : Signal μ I) (a : Signal μ V)

def filtered (j : Bin V) := (Second.test (u.prod a).ensemble.state).F j * points (u.prod a)
def anchor (j : Bin V) := (slices a.ensemble.state).F j * points a

lemma filtered_cov (j : Bin V) :
    filtered u a j * (filtered u a j)ᵀ =
      Compression.block (u.prod a).ensemble.state (Second.test (u.prod a).ensemble.state) j := by
  rw [filtered,transpose_mul,Measurement.symm,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (points _),point_cov,Compression.block]

lemma filtered_column (j : Bin V) (x : X) :
    (filtered u a j).col x = prodVec (u.v x) ((anchor a j).col x) := by
  have he : (Second.test (u.prod a).ensemble.state).F j =
      (1:Mat I) ⊗ₖ (slices a.ensemble.state).F j := by
    rw [lift_eq,← second_marginal u a]
    rfl
  rw [filtered,he,anchor,col_mul,col_mul,point_col,point_col,mulVec_smul,mulVec_smul]
  change _ • (_ *ᵥ prodVec _ _) = _
  rw [kron_prodVec,one_mulVec]
  ext i
  simp only [prodVec,Pi.smul_apply,smul_eq_mul]
  ring

lemma anchored :
    marked u.v (joinCols (fun j => (√(height j))⁻¹ • anchor a j))ᵀ =
      joinCols (fun j => (√(height j))⁻¹ • filtered u a j) := by
  ext iv jx
  have he := congrFun (filtered_column u a jx.1 jx.2) iv
  simp only [marked,joinCols,of_apply,transpose_apply,Matrix.smul_apply,smul_eq_mul]
  change _ = _ * (filtered u a jx.1).col jx.2 iv
  rw [he,prodVec,mul_left_comm]
  rfl

lemma project_mass {D J : Type} [Fintype D] [DecidableEq D] [Fintype J]
    (M : Measurement J D) (v : D → ℝ) :
    ∑ j, vnorm (M.F j *ᵥ v)^2 = vnorm v^2 := by
  simp only [vnorm_sq,← quad_gram,M.symm,M.idem,← quad_sum,M.total,quad_one]

lemma weighted : Weighted μ (joinCols (filtered u a)) := by
  intro x
  change ∑ j, vnorm ((filtered u a j).col x)^2 ≤ μ x
  simp only [filtered,col_mul,project_mass,point_col,vnorm_scale,mul_pow,
    abs_of_nonneg (sqrt_nonneg _),sq_sqrt (μ.nn _)]
  rcases (μ.nn x).eq_or_lt with h|h
  · rw [← h,zero_mul]
  rw [norm_unit _ _ h,one_pow,mul_one]

end LogRank.TangentArity.Cut
