module
public import LogRank.PPTMessage.Diagonal
public import LogRank.PPTMessage.Tensor

/-! Entropy of a tensor product and diagonal statistics of an ensemble. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


open Real

variable [DecidableEq I] [DecidableEq J]

lemma State.entropy_tensor (ρ : State I) (σ : State J) :
    (ρ.tensor σ).H = ρ.H + σ.H := by
  rw [(ρ.tensor σ).entropy_from_diagonal _ _
      (basis_unitary ρ.right σ.right) (basis_unitary' ρ.left σ.left)
      (fun i => mul_nonneg (ρ.eig_nonneg i.1) (σ.eig_nonneg i.2)) (ρ.tensor_basis σ),
    Fintype.sum_prod_type,ρ.entropy,σ.entropy]
  simp only [negMulLog_mul,sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    ρ.eig_sum,σ.eig_sum,one_mul]

def readout (Q : Mat I) (ρ : State I) (i : I) := ((Qᴴ * ρ.A * Q) i i).re

omit [DecidableEq I] in
lemma readout_nn (Q : Mat I) (ρ : State I) (i : I) : 0 ≤ readout Q ρ i :=
  (Complex.nonneg_iff.mp (ρ.psd.conjTranspose_mul_mul_same Q).diag_nonneg).1

lemma readout_sum {Q : Mat I} (hq : Q*Qᴴ = 1) (ρ : State I) :
    ∑ i, readout Q ρ i = 1 := by
  change ∑ i, ((Qᴴ * ρ.A * Q) i i).re = 1
  rw [← Complex.re_sum]
  change (Qᴴ * ρ.A * Q).trace.re = 1
  rw [trace_mul_cycle,hq,Matrix.one_mul,ρ.tr,Complex.one_re]

omit [DecidableEq I] in
lemma readout_mean (μ : Law X) (ρ : X → State I) (Q : Mat I) (i : I) :
    readout Q (mean μ ρ) i = μ.E (fun x => readout Q (ρ x) i) := by
  simp only [mean,readout,Law.E,Matrix.mul_sum,Matrix.mul_smul,Matrix.sum_mul,Matrix.smul_mul,
    Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,Complex.re_sum,Complex.re_ofReal_mul]

lemma readout_eig (μ : Law X) (ρ : X → State I) (i : I) :
    μ.E (fun x => readout (mean μ ρ).basisM (ρ x) i) = (mean μ ρ).eig i := by
  rw [← readout_mean,readout,(mean μ ρ).basis_diag,diagonal_apply_eq,Complex.ofReal_re]

omit [DecidableEq I] [DecidableEq J] in
lemma readout_tensor (Q : Mat I) (P : Mat J) (ρ : State I) (σ : State J) (i : I) (j : J) :
    readout (Q ⊗ₖ P) (ρ.tensor σ) (i,j) = readout Q ρ i * readout P σ j := by
  have hi := (Complex.nonneg_iff.mp
    ((ρ.psd.conjTranspose_mul_mul_same Q).diag_nonneg (i := i))).2
  simp only [readout,State.tensor,conjTranspose_kronecker,← mul_kronecker_mul,
    kroneckerMap_apply,Complex.mul_re,← hi,zero_mul,sub_zero]

end LogRank.PPT
