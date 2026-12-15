module
public import LogRank.PPTLimitMany.Root

/-! The null projection of an average state annihilates every positive-weight summand. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open scoped MatrixOrder

namespace Correction

variable {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I]

variable (G : State I)

def nullP := 1 - root G.A * invRoot G

lemma null_adj : (nullP G)ᴴ = nullP G := by
  rw [nullP,conjTranspose_sub,conjTranspose_one,conjTranspose_mul,invRoot_adj,
    root_adj,invRoot_comm]

lemma null_root : nullP G * root G.A = 0 := by
  rw [nullP,Matrix.sub_mul,Matrix.one_mul,root_invRoot,sub_self]

lemma root_null : root G.A * nullP G = 0 := by
  simpa only [conjTranspose_mul,root_adj,null_adj,conjTranspose_zero] using
    congrArg Matrix.conjTranspose (null_root G)

lemma root_inv_idem :
    root G.A * invRoot G * (root G.A * invRoot G) = root G.A * invRoot G := by
  rw [← Matrix.mul_assoc,root_invRoot]

lemma null_psd : (nullP G).PosSemidef := by
  have he := posSemidef_conjTranspose_mul_self (nullP G)
  rw [null_adj,nullP,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,root_inv_idem,
    sub_self,sub_zero] at he
  exact he

lemma null_inv : invRoot G * G.A * invRoot G + nullP G = 1 := by
  rw [← root_sq G.psd]
  rw [← Matrix.mul_assoc,invRoot_comm,root_invRoot,nullP,add_sub_cancel]

lemma annihilate {K : Mat I} (hk : Kᴴ * G.A * K = 0) : G.A * K = 0 := by
  have hh : root G.A * K = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul,root_adj,← Matrix.mul_assoc,Matrix.mul_assoc Kᴴ,
      root_sq G.psd,hk]
  rw [← root_sq G.psd,Matrix.mul_assoc,hh,Matrix.mul_zero]

lemma null_term (μ : Law Y) (σ : Y → State I) (y : Y) (hy : 0 < μ y) :
    (σ y).A * nullP (mean μ σ) = 0 := by
  let Q := nullP (mean μ σ)
  have he : Qᴴ * (mean μ σ).A * Q = 0 := by
    rw [← root_sq (mean μ σ).psd,Matrix.mul_assoc,Matrix.mul_assoc,
      show root (mean μ σ).A * Q = 0 from root_null _,Matrix.mul_zero,Matrix.mul_zero]
  have ht : ∑ i, μ i • (Qᴴ * (σ i).A * Q) = 0 := by
    simpa only [mean,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul] using he
  have hne (i : Y) (_ : i ∈ univ) : 0 ≤ μ i • (Qᴴ * (σ i).A * Q) :=
    (((σ i).psd.conjTranspose_mul_mul_same Q).smul (μ.nn _)).nonneg
  have h := (sum_eq_zero_iff_of_nonneg hne).mp ht y (mem_univ _)
  apply annihilate
  exact (smul_eq_zero.mp h).resolve_left hy.ne'

end Correction

end LogRank.PPT
