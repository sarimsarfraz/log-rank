module
public import LogRank.PPTLimitMany.Damping

/-! Continuous local ensemble replacement with exact weights, traces and mean. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open scoped MatrixOrder

namespace Correction

variable {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I]

variable (μ : Law Y) (σ : Y → State I)

lemma coeff_sum {M : Mat I} (hm : M ∈ densities I) :
    ∑ y, μ y * coeff μ σ y M = 1 := by
  have he := congrArg (fun N : Mat I => N.trace.re) (transport_sum μ σ hm.1)
  simpa only [coeff,trace_sum,trace_smul,hm.2,Complex.one_re,Complex.re_sum,
    Complex.real_smul,Complex.re_ofReal_mul] using he

lemma adjust_sum {M : Mat I} (hm : M ∈ densities I) :
    ∑ y, μ y • adjust μ σ y M = M := by
  let d := (excess μ σ M)⁻¹
  have hh (y : Y) : μ y • adjust μ σ y M =
      d • (μ y • transport μ σ y M) + (μ y - d * (μ y * coeff μ σ y M)) • M := by
    rw [adjust,smul_add,smul_comm (μ y) d,smul_smul (μ y),mul_sub,mul_one,mul_left_comm (μ y)]
  simp only [hh,sum_add_distrib,← Finset.smul_sum,← Finset.sum_smul,sum_sub_distrib,μ.total,
    ← Finset.mul_sum,coeff_sum μ σ hm,transport_sum μ σ hm.1,mul_one,← add_smul,
    add_sub_cancel,one_smul]

/-- Any prescribed average has a continuous choice of ensemble with the
same probabilities. At the initial average it recovers the given states. -/
theorem replace_mean (hp : ∀ y, 0 < μ y) :
    ∃ f : Y → Mat I → Mat I, (∀ y, Continuous (f y)) ∧
    (∀ y, f y (mean μ σ).A = (σ y).A) ∧
    ∀ M ∈ densities I, (∀ y, f y M ∈ densities I) ∧ ∑ y, μ y • f y M = M :=
  ⟨adjust μ σ,continuous_adjust μ σ,adjust_self μ σ hp,
    fun _ hm => ⟨adjust_density μ σ hm,adjust_sum μ σ hm⟩⟩

end Correction

end LogRank.PPT
