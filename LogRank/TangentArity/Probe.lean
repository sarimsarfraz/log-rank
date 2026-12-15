module
public import LogRank.TangentArity.Mixture
public import LogRank.ScaleAlgebra.Transport

/-! Testing the block scalar covariance against an arbitrary operator. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

variable {X I V Z : Type} [Fintype X] [Fintype I] [Fintype V] [Fintype Z]
  [DecidableEq I] [DecidableEq V] {μ : Law X} (a : Signal μ V)

lemma root_tensor :
    let C := (1:Mat I) ⊗ₖ bucketRoot a.ensemble.state
    Dom (C*Cᵀ) ((4:ℝ) • ((1:Mat I) ⊗ₖ second μ a.v) +
      (1/(Fintype.card V:ℝ)) • (1:Mat (I × V))) := by
  dsimp only
  rw [kron_trans,transpose_one,← mul_kronecker_mul,Matrix.one_mul]
  have hp : (bucketRoot a.ensemble.state * (bucketRoot a.ensemble.state)ᵀ).PosSemidef :=
    by simpa only [transpose_transpose] using gram_psd (bucketRoot a.ensemble.state)ᵀ
  have he := kron_dom (PosSemidef.one : (1:Mat I).PosSemidef) hp PosSemidef.one
    ((a.ensemble.state.psd.smul (by norm_num : (0:ℝ) ≤ 4)).add
      (PosSemidef.one.smul (by positivity : (0:ℝ) ≤ 1/(Fintype.card V:ℝ))))
    (Dom.refl _) (rootUpper a.ensemble.state)
  rw [kronecker_add,kronecker_smul,kronecker_smul,one_kronecker_one] at he
  exact he

omit [DecidableEq V] in
lemma axis_full :
    (1:Mat I) ⊗ₖ second μ a.v =
      ∑ i : I, second μ (fun x => prodVec (axis i) (a.v x)) := by
  ext p q
  simp only [kron_entry,second,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    projector,vecMulVec_apply,prodVec]
  rw [sum_comm,Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp [axis,Matrix.one_apply,ite_mul,mul_ite,eq_comm]

lemma probe (M : Matrix Z (I × V) ℝ) :
    hs2 (M * ((1:Mat I) ⊗ₖ bucketRoot a.ensemble.state)) ≤
      4 * (∑ i : I, μ.E (fun x => vnorm (M *ᵥ prodVec (axis i) (a.v x))^2)) +
      (1/(Fintype.card V:ℝ)) * hs2 M := by
  have hh := (root_tensor (I:=I) a).pair (gram_psd M)
  rw [Matrix.add_mul,trace_add,Matrix.smul_mul,trace_smul,smul_eq_mul,Matrix.smul_mul,
    trace_smul,smul_eq_mul,Matrix.one_mul,← hs2_tr,trace_mul_comm _ (Mᵀ*M),
    trace_mul_comm _ (Mᵀ*M),axis_full,Matrix.mul_sum,trace_sum] at hh
  rw [hs2_trace,transpose_mul,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,Matrix.mul_assoc (Mᵀ*M)]
  simp only [vnorm_sq,← quad_gram,trace_second]
  exact hh

end LogRank.TangentArity.Cut
