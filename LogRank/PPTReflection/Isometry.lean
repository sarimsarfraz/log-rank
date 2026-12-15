module
public import LogRank.PPTReflection.Spec

/-! Boundary isometry for a single rectangular channel. -/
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

namespace Channel
variable (q : Channel G W D)
include q

lemma forward_iso {z : ℂ} (h : z.re = 0) :
    ∑ i, (step G W (D i) z)ᴴ * step G W (D i) z = 1 := by
  have he (i : I) : (step G W (D i) z)ᴴ * step G W (D i) z =
      G.cp z * ((D i)ᴴ * D i) * G.cp (-z) := by
    simp only [step,conjTranspose_mul,State.cp_adj,map_neg,reverse h,neg_neg,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (W.cp (-z)) (W.cp z),W.cp_neg,Matrix.one_mul]
  simp_rw [he]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,q.iso,Matrix.mul_one,G.cp_neg']

lemma backward_iso {z : ℂ} (h : z.re = 1/2) :
    ∑ i, (step W G (D i)ᴴ z)ᴴ * step W G (D i)ᴴ z = 1 := by
  have he (i : I) : (step W G (D i)ᴴ z)ᴴ * step W G (D i)ᴴ z =
      W.cp (-(conj z)) * (D i * G.A * (D i)ᴴ) * W.cp (-z) := by
    simp only [step,conjTranspose_mul,State.cp_adj,map_neg,conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (G.cp (conj z)) (G.cp z),
      G.cp_full q.old _ _ ((add_comm _ _).trans (halves h))]
  simp_rw [he]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,q.push,← W.cp_one q.new,
    W.cp_add,W.cp_pair]
  rw [← halves h]
  ring

end Channel

end LogRank.PPT.Reflection
