module
public import LogRank.PPTReflection.Spec

/-! Composition and trace identities for channels. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Reflection
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Square (step step_zero step_flow delta halves reverse)

variable {I J K L M N : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [Fintype M] [Fintype N] [DecidableEq K] [DecidableEq L] [DecidableEq M] [DecidableEq N]

variable {G : State K} {W : State L} {V : State M} {R : State N}
    {D : I → Matrix L K ℂ} {E : I → Matrix N M ℂ}
    {Z : J → Matrix M K ℂ} {Y : J → Matrix N L ℂ}

/-- Composition keeps the two outcomes as separate coordinates. -/
def chain (D : I → Matrix L K ℂ) (Y : J → Matrix N L ℂ) (p : I × J) := Y p.2 * D p.1

namespace Channel
variable (q : Channel G W D)
include q

omit [DecidableEq N] in
lemma comp (r : Channel W R Y) : Channel G R (chain D Y) := by
  refine ⟨q.old,r.new,?_,?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [chain,conjTranspose_mul,Matrix.mul_assoc]
    simp_rw [← Matrix.mul_assoc _ (Y _) (D _)]
    simp only [← Matrix.mul_sum,← Matrix.sum_mul,r.iso,Matrix.one_mul,q.iso]
  · rw [Fintype.sum_prod_type,sum_comm]
    have he (i : I) (j : J) : chain D Y (i,j) * G.A * (chain D Y (i,j))ᴴ =
        Y j * (D i * G.A * (D i)ᴴ) * (Y j)ᴴ := by
      simp only [chain,conjTranspose_mul,Matrix.mul_assoc]
    simp_rw [he]
    simp only [← Matrix.sum_mul,← Matrix.mul_sum,q.push,r.push]

omit [DecidableEq L] in
lemma test (A : Mat L) : (∑ i, (G.A * (D i)ᴴ * A * D i).trace) = (W.A * A).trace := by
  have he (i : I) :
      (G.A * (D i)ᴴ * A * D i).trace = (D i * G.A * (D i)ᴴ * A).trace := by
    rw [trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  simp_rw [he]
  rw [← trace_sum,← Matrix.sum_mul,q.push]

omit [DecidableEq L] in
lemma complete (A : Mat K) :
    ∑ i, (G.A * (D i)ᴴ * D i * A).trace = (G.A * A).trace := by
  simp_rw [Matrix.mul_assoc G.A (D _)ᴴ (D _)]
  rw [← trace_sum,← Matrix.sum_mul,← Matrix.mul_sum,q.iso,Matrix.mul_one]

end Channel

end LogRank.PPT.Reflection
