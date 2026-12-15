module
public import LogRank.PPTSquare.Entry

/-! The four derivatives reduce to two differences of logarithmic traces. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Square
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [Fintype K] [Fintype L]

variable [DecidableEq K] [DecidableEq L]

variable {G : State K} {W : State L} {D : I → Matrix L K ℂ}
  {Z : J → Mat K} {Y : J → Mat L}

def form (B M Z P : Mat K) := (B * Zᴴ * (M * Z * P - Z * P * M)).trace

omit [DecidableEq K] in
lemma sum_left (B : I → Mat K) (M Z P : Mat K) :
    (∑ i, form (B i) M Z P) = form (∑ i, B i) M Z P := by
  simp only [form,Finset.sum_mul,trace_sum]

omit [DecidableEq K] in
lemma sum_right (B M Z : Mat K) (P : I → Mat K) :
    (∑ i, form B M Z (P i)) = form B M Z (∑ i, P i) := by
  simp only [form,Finset.mul_sum,Finset.sum_mul,Matrix.mul_sub,trace_sub,
    trace_sum,sum_sub_distrib]

namespace Data

variable (q : Data G W D Z Y)
include q

lemma move_adj (i : I) (b : J) : (Z b)ᴴ * (D i)ᴴ = (D i)ᴴ * (Y b)ᴴ := by
  simpa only [conjTranspose_mul] using congrArg conjTranspose (q.move i b)

lemma at_entry (i : I) (b : J) :
    slope G W D Z Y (i,b) (i,b) =
      form G.A G.logM (Z b) ((D i)ᴴ * D i) -
      form (D i * G.A * (D i)ᴴ) W.logM (Y b) 1 := by
  have h₁ : G.A * (Z b)ᴴ * (D i)ᴴ = G.A * (D i)ᴴ * (Y b)ᴴ := by
    rw [Matrix.mul_assoc,q.move_adj,Matrix.mul_assoc]
  have h₂ : G.A * (Z b)ᴴ * G.logM * (D i)ᴴ * Y b * D i =
    G.A * (Z b)ᴴ * G.logM * Z b * (D i)ᴴ * D i := by
    rw [Matrix.mul_assoc _ (D i)ᴴ (Y b),q.swap,Matrix.mul_assoc _ (Z b) (D i)ᴴ]
  have h₃ : G.A * (Z b)ᴴ * (D i)ᴴ * Y b * D i * G.logM =
    G.A * (Z b)ᴴ * Z b * (D i)ᴴ * D i * G.logM := by
    rw [Matrix.mul_assoc _ (D i)ᴴ (Y b),q.swap,Matrix.mul_assoc _ (Z b) (D i)ᴴ]
  have rot (A B : Mat L) :
      (D i * G.A * (D i)ᴴ * (Y b)ᴴ * A * B).trace =
      (G.A * (D i)ᴴ * (Y b)ᴴ * A * B * D i).trace := by
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  simp only [slope,delta,form,Matrix.mul_one,Matrix.mul_sub,Matrix.sub_mul,
    trace_add,trace_sub,← Matrix.mul_assoc]
  rw [h₂,h₃,h₁,rot,rot]
  ring

lemma at_mark (b : J) :
    (∑ i, slope G W D Z Y (i,b) (i,b)) =
      form G.A G.logM (Z b) 1 - form W.A W.logM (Y b) 1 := by
  simp_rw [q.at_entry]
  rw [sum_sub_distrib,sum_right,sum_left,q.iso,q.push]

end Data

end LogRank.PPT.Square
