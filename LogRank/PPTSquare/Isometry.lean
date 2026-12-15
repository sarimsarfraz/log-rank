module
public import LogRank.PPTSquare.Drop

/-! The direction of the isometry reverses on the second edge. -/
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

lemma halves {z : ℂ} (h : z.re = 1/2) : z + conj z = 1 := by
  rw [Complex.add_conj,h]
  norm_num

lemma reverse {z : ℂ} (h : z.re = 0) : conj z = -z := by
  have he : z + conj z = 0 := by rw [Complex.add_conj,h]; simp
  exact neg_eq_of_add_eq_zero_right he |>.symm

namespace Data
variable (q : Data G W D Z Y)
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

end Data

end LogRank.PPT.Square
