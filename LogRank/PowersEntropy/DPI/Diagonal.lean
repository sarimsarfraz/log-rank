module
public import LogRank.PowersEntropy.DPI.Path

/-! Classical distributions as diagonal states. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {J : Type} [Fintype J] [DecidableEq J]

def asState (p : Law J) : State J where
  A := diagonal p
  psd := posSemidef_diagonal_iff.mpr p.nn
  tr := (trace_diagonal p).trans p.total

namespace asState
variable (p q : Law J)

def diagResolution : Resolution (asState p) :=
  ⟨1,p,by simp,by simp,by simp [asState]⟩

lemma logM : (asState p).logM = diagonal (fun i => log (p i)) := by
  rw [(diagResolution p).logM]
  simp [diagResolution,Function.comp_def]

lemma rel : (asState p).rel (asState q) = p.KL q := by
  rw [State.rel,logM,logM]
  change (diagonal (p : J → ℝ) * _).trace = _
  rw [mul_sub,trace_sub,diagonal_mul_diagonal,diagonal_mul_diagonal,
    trace_diagonal,trace_diagonal,← Finset.sum_sub_distrib]
  simp only [Law.KL,Law.E,mul_sub]

lemma tr (Y : Mat J) : (Y * (asState p).A).trace = ∑ j, Y j j * p j := by
  simp only [asState,Matrix.trace,diag_apply,Matrix.mul_diagonal]

lemma diag_le (Y : Mat J) :
    ∑ j, Y j j ^ 2 * p j ≤ (Yᵀ * Y * (asState p).A).trace := by
  rw [tr]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (p.nn j)
  simp only [Matrix.mul_apply,Matrix.transpose_apply,← sq]
  exact single_le_sum (f := fun k => (Y k j)^2) (fun _ _ => sq_nonneg _) (mem_univ j)

lemma diag_le' (Y : Mat J) :
    ∑ j, Y j j ^ 2 * p j ≤ (Y * Yᵀ * (asState p).A).trace := by
  simpa only [transpose_transpose,transpose_apply] using diag_le p Yᵀ

lemma quad_eq (v : J → ℝ) :
    quad (asState p).A v = ∑ j, p j * (v j)^2 := by
  rw [quad_trace]
  simp only [asState,Matrix.trace,diag_apply,diagonal_mul,projector,vecMulVec_apply,sq]

lemma ac {p q : Law J} (h : p.AC q) : (asState p).AC (asState q) := by
  intro v hv
  rw [quad_eq] at hv ⊢
  have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (q.nn i) (sq_nonneg (v i)))).mp hv
  refine sum_eq_zero fun i hi => ?_
  rcases (p.nn i).eq_or_lt with he|he
  · rw [← he,zero_mul]
  rw [(mul_eq_zero.mp (hz i hi)).resolve_left (h i he).ne',mul_zero]

end asState
end LogRank.PowersEntropy
