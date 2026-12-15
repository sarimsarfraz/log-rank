module
public import LogRank.PPTSites.Base
public import Mathlib.Analysis.Matrix.Order

/-! The trace norm of a complex square matrix and its continuity. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open scoped MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

def traceNorm (M : Mat I) := (CFC.abs M).trace.re

lemma traceNorm_eq (M : Mat I) : traceNorm M = (CFC.sqrt (Mᴴ * M)).trace.re := rfl

lemma traceNorm_zero : traceNorm (0 : Mat I) = 0 := by simp [traceNorm]

lemma traceNorm_nonneg (M : Mat I) : 0 ≤ traceNorm M :=
  (Complex.nonneg_iff.mp (CFC.abs_nonneg M).posSemidef.trace_nonneg).1

open scoped Matrix.Norms.L2Operator in
lemma continuous_traceNorm : Continuous (traceNorm : Mat I → ℝ) := by
  have hh : Continuous (CFC.abs : Mat I → Mat I) := CFC.continuous_abs
  exact (show Continuous (fun M : Mat I => M.trace.re) by fun_prop).comp hh

end LogRank.PPT
