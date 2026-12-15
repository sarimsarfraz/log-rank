module
public import LogRank.PPTLimitMany.Support

/-! Positive operator decompositions transported to any new average state. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open scoped MatrixOrder

namespace Correction

variable {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I]

variable (μ : Law Y) (σ : Y → State I)

/-- The average of these positive operators is the identity, also on the null space. -/
def relative (y : Y) :=
  invRoot (mean μ σ) * (σ y).A * invRoot (mean μ σ) + nullP (mean μ σ)

lemma relative_psd (y : Y) : (relative μ σ y).PosSemidef := by
  have hh := (σ y).psd.conjTranspose_mul_mul_same (invRoot (mean μ σ))
  rw [invRoot_adj] at hh
  exact hh.add (null_psd _)

lemma relative_sum : ∑ y, μ y • relative μ σ y = 1 := by
  simp only [relative,smul_add,sum_add_distrib,← Finset.sum_smul,μ.total,one_smul]
  have he := null_inv (mean μ σ)
  simpa only [mean,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul] using he

def transport (y : Y) (M : Mat I) := root M * relative μ σ y * root M

lemma continuous_transport (y : Y) : Continuous (transport μ σ y) :=
  (continuous_root.mul continuous_const).mul continuous_root

lemma transport_psd (y : Y) (M : Mat I) : (transport μ σ y M).PosSemidef := by
  have hh := (relative_psd μ σ y).conjTranspose_mul_mul_same (root M)
  rw [root_adj] at hh
  exact hh

lemma transport_sum {M : Mat I} (hm : M.PosSemidef) :
    ∑ y, μ y • transport μ σ y M = M := by
  have he := congrArg (fun N : Mat I => root M * N * root M) (relative_sum μ σ)
  simpa only [transport,Matrix.mul_sum,Matrix.mul_smul,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_one,
    root_sq hm] using he

lemma transport_self (y : Y) (hy : 0 < μ y) :
    transport μ σ y (mean μ σ).A = (σ y).A := by
  let G := mean μ σ
  have hr : (σ y).A * (root G.A * invRoot G) = (σ y).A := by
    have he := null_term μ σ y hy
    rw [nullP,Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at he
    exact he.symm
  have hl : root G.A * invRoot G * (σ y).A = (σ y).A := by
    simpa only [conjTranspose_mul,invRoot_adj,root_adj,invRoot_comm,
      (σ y).psd.isHermitian.eq] using congrArg Matrix.conjTranspose hr
  change root G.A * (invRoot G * (σ y).A * invRoot G + nullP G) * root G.A = _
  rw [Matrix.mul_add,root_null,add_zero,← Matrix.mul_assoc,← Matrix.mul_assoc,hl,
    Matrix.mul_assoc,invRoot_comm,hr]

end Correction

end LogRank.PPT
