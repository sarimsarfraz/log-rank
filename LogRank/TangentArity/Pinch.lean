module
public import LogRank.TangentArity.Selected
public import LogRank.ScaleAlgebra.Marginal

/-! Pinching preserves both one-register marginals. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

variable {X I V W Y Z : Type} [Fintype X] [Fintype I] [Fintype V]
  [Fintype W] [Fintype Y] [Fintype Z] [DecidableEq I] [DecidableEq V] {μ : Law X}
  (ρ : State (I × V))

def pinch := ∑ j, Compression.block ρ (Second.test ρ) j

omit [DecidableEq I] in
lemma pinched_slices (ξ : State V) :
    ∑ j, (slices ξ).F j * ξ.A * (slices ξ).F j = ξ.A := by
  have he (j : Bin V) : (slices ξ).F j * ξ.A = ξ.A * (slices ξ).F j := by
    rw [← PowersBlocks.Spectrum.ofState_mat ξ]
    let s := PowersBlocks.Spectrum.ofState ξ
    change s.rot _ * s.rot _ = s.rot _ * s.rot _
    rw [s.rot_mul,s.rot_mul]
    exact congrArg s.rot (funext fun _ => mul_comm _ _)
  simp only [he,Matrix.mul_assoc,Measurement.idem,← Matrix.mul_sum,Measurement.total,
    Matrix.mul_one]

lemma pinch_ptr : ptr (pinch ρ) = ptr ρ.A := by
  have he (j : Bin V) :
      ptr (Compression.block ρ (Second.test ρ) j) =
        (slices ρ.marginal).F j * ρ.marginal.A * (slices ρ.marginal).F j := by
    let Q := (slices ρ.marginal).F j
    change ptr (embedMat Q * ρ.A * embedMat Q) = Q * ptr ρ.A * Q
    apply ip_ext
    intro M
    rw [ip,ip,← trace_embed,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,
      ← embed_mul,← embed_mul,trace_embed,← Matrix.mul_assoc,trace_mul_cycle Mᵀ,← Matrix.mul_assoc]
  have hp : ptr (pinch ρ) = ∑ j, ptr (Compression.block ρ (Second.test ρ) j) := by
    ext i k
    simp only [ptr,pinch,Matrix.sum_apply,of_apply]
    exact sum_comm
  rw [hp]
  simp only [he,pinched_slices]
  rfl

lemma pinch_left (A : Mat I) :
    (((A ⊗ₖ (1:Mat V))*pinch ρ).trace) = ((A ⊗ₖ (1:Mat V))*ρ.A).trace := by
  let P := Second.test ρ
  let M := A ⊗ₖ (1:Mat V)
  have he (j : Bin V) : P.F j * M = M * P.F j := by
    change embedMat ((slices ρ.marginal).F j) * M = M * embedMat _
    rw [← lift_eq]
    unfold M
    rw [← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,Matrix.one_mul,
      Matrix.mul_one,Matrix.mul_one]
  have hh (j : Bin V) :
      (M * Compression.block ρ P j).trace = (M * P.F j * ρ.A).trace := by
    rw [Compression.block,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm _ (P.F j),
      ← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.mul_assoc M (P.F j) (P.F j),P.idem]
  change (M * ∑ j, Compression.block ρ P j).trace = (M * ρ.A).trace
  rw [Matrix.mul_sum,trace_sum]
  simp only [hh,← trace_sum,← Matrix.sum_mul,← Matrix.mul_sum,P.total,Matrix.mul_one]

lemma pinch_right (A : Mat V) :
    ((((1:Mat I) ⊗ₖ A)*pinch ρ).trace) = (((1:Mat I) ⊗ₖ A)*ρ.A).trace := by
  rw [lift_eq,trace_embed,trace_embed,pinch_ptr]

lemma pinched_cov (u : Signal μ I) (a : Signal μ V) :
    joinCols (filtered u a) * (joinCols (filtered u a))ᵀ = pinch (u.prod a).ensemble.state := by
  rw [join_product]
  exact sum_congr rfl fun j _ => filtered_cov u a j

end LogRank.TangentArity.Cut
