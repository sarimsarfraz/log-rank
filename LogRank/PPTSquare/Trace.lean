module
public import LogRank.PPTSquare.Edges

/-! Trace identities on the two edges. -/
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

namespace Data
variable (q : Data G W D Z Y) {z : ℂ}
include q

lemma left_eq (hz : z.re = 0) (p r : I × J) :
    entry G W D Z Y p r z = hs (leftA G W D Z z p) (leftB G W D Y z r) := by
  have he (i : I) : (step G W (D i) z)ᴴ = step W G (D i)ᴴ z := by
    simp only [step,conjTranspose_mul,State.cp_adj,map_neg,reverse hz,neg_neg,Matrix.mul_assoc]
  have hh : (G.cp (1/2))ᴴ = G.cp (1/2) := by rw [State.cp_adj,map_div₀,map_one,map_ofNat]
  rw [hs,leftA,leftB,conjTranspose_mul,conjTranspose_mul,he,hh]
  simp only [← Matrix.mul_assoc]
  rw [trace_mul_comm _ (G.cp (1/2))]
  simp only [← Matrix.mul_assoc]
  rw [G.cp_full q.old _ _ (by norm_num)]
  rfl

lemma right_eq (hz : z.re = 1/2) (p r : I × J) :
    entry G W D Z Y p r z = hs (rightA G D Z z (r.1,p.2)) (rightB G W D Y z (p.1,r.2)) := by
  have he : G.cp (-z) * G.A = G.cp (conj z) := by
    rw [← G.cp_one q.old,G.cp_add,← halves hz]
    ring_nf
  unfold hs rightA rightB entry
  conv_lhs =>
    arg 1
    rhs
    unfold step
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,State.cp_adj,← Matrix.mul_assoc]
  rw [trace_mul_comm _ (G.cp (-z))]
  simp only [← Matrix.mul_assoc]
  rw [he,trace_mul_comm _ (D r.1)]
  simp only [Matrix.mul_assoc]

lemma left_energy (hz : z.re = 0) :
    energy G W D Z Y z = ∑ p, hs (leftA G W D Z z p) (leftB G W D Y z p) :=
  sum_congr rfl fun p _ => q.left_eq hz p p

lemma right_energy (hz : z.re = 1/2) :
    energy G W D Z Y z = ∑ p, hs (rightA G D Z z p) (rightB G W D Y z p) :=
  sum_congr rfl fun p _ => q.right_eq hz p p

end Data

end LogRank.PPT.Square
