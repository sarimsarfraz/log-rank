module
public import LogRank.PPTSites.Invariance
public import LogRank.PPTHilbert.Basic
public import Mathlib.Analysis.Matrix.Normed

/-! Density matrices form a compact convex set of matrices. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C D I J K L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]


def densities (A : Type) [Fintype A] := {M : Mat A | M.PosSemidef ∧ M.trace = 1}

lemma State.mem (G : State A) : G.A ∈ densities A := ⟨G.psd,G.tr⟩

lemma densities_convex (A : Type) [Fintype A] : Convex ℝ (densities A) := by
  intro M hM N hN a b ha hb hab
  refine ⟨(hM.1.smul ha).add (hN.1.smul hb),?_⟩
  rw [trace_add,trace_smul,trace_smul,hM.2,hN.2,Complex.real_smul,Complex.real_smul,
    mul_one,mul_one,← Complex.ofReal_add,hab,Complex.ofReal_one]

open scoped Matrix.Norms.Frobenius

lemma gram_trace (M : Mat A) : (M*Mᴴ).trace = (‖M‖^2:ℝ) := by
  rw [trace_mul_comm,← hs,hs_self,mass_eq,frobenius_norm_def,
    ← Real.sqrt_eq_rpow,sq_sqrt (by positivity)]
  simp only [Real.rpow_two]
  rw [sum_comm]

lemma densities_image (A : Type) [Fintype A] :
    densities A = (fun M : Mat A => M*Mᴴ) '' Metric.sphere 0 1 := by
  ext M
  constructor
  · intro h
    let G : State A := ⟨M,h.1,h.2⟩
    refine ⟨G.factor,?_,G.factor_right⟩
    rw [Metric.mem_sphere,dist_zero_right]
    have e : ‖G.factor‖ ^ 2 = 1 := Complex.ofReal_injective (by
      rw [← gram_trace,G.factor_right,G.tr,Complex.ofReal_one])
    nlinarith only [e,norm_nonneg G.factor]
  · rintro ⟨N,h,rfl⟩
    rw [Metric.mem_sphere,dist_zero_right] at h
    exact ⟨posSemidef_self_mul_conjTranspose _,by rw [gram_trace,h,one_pow,Complex.ofReal_one]⟩

lemma densities_compact (A : Type) [Fintype A] : IsCompact (densities A) := by
  rw [densities_image]
  exact (isCompact_sphere _ _).image (continuous_id.matrix_mul continuous_id.matrix_conjTranspose)

end LogRank.PPT
