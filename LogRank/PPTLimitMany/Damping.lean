module
public import LogRank.PPTLimitMany.Transport
public import LogRank.PPTSites.Density

/-! A continuous normalization preserving each outcome weight. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open scoped MatrixOrder

namespace Correction

variable {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I]

variable (μ : Law Y) (σ : Y → State I)

def coeff (y : Y) (M : Mat I) := (transport μ σ y M).trace.re

def excess (M : Mat I) := 1 + ∑ y, |coeff μ σ y M - 1|

lemma excess_pos (M : Mat I) : 0 < excess μ σ M := by
  unfold excess
  positivity

lemma residual_nonneg (M : Mat I) (y : Y) :
    0 ≤ 1 - (excess μ σ M)⁻¹ * coeff μ σ y M := by
  rw [sub_nonneg,inv_mul_le_iff₀ (excess_pos μ σ M),mul_one]
  have hh : |coeff μ σ y M - 1| ≤ ∑ z, |coeff μ σ z M - 1| :=
    single_le_sum (f := fun z => |coeff μ σ z M - 1|) (fun i _ => abs_nonneg _) (mem_univ y)
  unfold excess
  linarith only [(le_abs_self _).trans hh]

/-- Dampen every component by the same amount. Restore the missing mass
in each component using the target state itself. -/
def adjust (y : Y) (M : Mat I) : Mat I :=
  (excess μ σ M)⁻¹ • transport μ σ y M + (1 - (excess μ σ M)⁻¹ * coeff μ σ y M) • M

lemma continuous_coeff (y : Y) : Continuous (coeff μ σ y) :=
  (show Continuous (fun M : Mat I => M.trace.re) by fun_prop).comp (continuous_transport μ σ y)

lemma continuous_excess : Continuous (excess μ σ) :=
  continuous_const.add (continuous_finsetSum _ fun y _ => ((continuous_coeff μ σ y).sub
    continuous_const).abs)

lemma continuous_adjust (y : Y) : Continuous (adjust μ σ y) := by
  have he := (continuous_excess μ σ).inv₀ fun M => (excess_pos μ σ M).ne'
  exact (he.smul (continuous_transport μ σ y)).add
    ((continuous_const.sub (he.mul (continuous_coeff μ σ y))).smul continuous_id)

lemma adjust_self (hp : ∀ y, 0 < μ y) (y : Y) :
    adjust μ σ y (mean μ σ).A = (σ y).A := by
  simp only [adjust,excess,coeff,fun z => transport_self μ σ z (hp z),State.tr,
    Complex.one_re,sub_self,abs_zero,sum_const_zero,add_zero,inv_one,one_mul,
    one_smul,zero_smul]

lemma adjust_density {M : Mat I} (hm : M ∈ densities I) (y : Y) :
    adjust μ σ y M ∈ densities I := by
  have hs := transport_psd μ σ y M
  refine ⟨(hs.smul (inv_nonneg.mpr (excess_pos μ σ M).le)).add
    (hm.1.smul (residual_nonneg μ σ M y)),?_⟩
  have he : (coeff μ σ y M : ℂ) = (transport μ σ y M).trace :=
    Complex.ext rfl (Complex.nonneg_iff.mp hs.trace_nonneg).2
  rw [adjust,trace_add,trace_smul,trace_smul,Complex.real_smul,Complex.real_smul,hm.2,
    Complex.ofReal_sub,Complex.ofReal_mul,he,Complex.ofReal_one,mul_one]
  ring

end Correction

end LogRank.PPT
