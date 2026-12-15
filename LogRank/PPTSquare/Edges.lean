module
public import LogRank.PPTSquare.Isometry
public import LogRank.PPTHilbert.Mass

/-! Four arrays, each with total squared norm one. -/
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

def leftA (G : State K) (W : State L) (D : I → Matrix L K ℂ) (Z : J → Mat K)
    (z : ℂ) (p : I × J) := step G W (D p.1) z * (Z p.2 * G.cp (1/2))

def leftB (G : State K) (W : State L) (D : I → Matrix L K ℂ) (Y : J → Mat L)
    (z : ℂ) (p : I × J) := Y p.2 * (step G W (D p.1) z * G.cp (1/2))

def rightA (G : State K) (D : I → Matrix L K ℂ) (Z : J → Mat K)
    (z : ℂ) (p : I × J) := Z p.2 * (G.cp z * (D p.1)ᴴ)

def rightB (G : State K) (W : State L) (D : I → Matrix L K ℂ) (Y : J → Mat L)
    (z : ℂ) (p : I × J) := step W G (D p.1)ᴴ z * (Y p.2 * W.cp z)

namespace Data
variable (q : Data G W D Z Y) {z : ℂ}
include q

lemma leftA_mass (hz : z.re = 0) : ∑ p, mass (leftA G W D Z z p) = 1 := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [leftA,isometric_sum (q.forward_iso hz),isometric_sum q.cols]
  exact G.mass_cp q.old (by norm_num)

lemma leftB_mass (hz : z.re = 0) : ∑ p, mass (leftB G W D Y z p) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [leftB,isometric_sum q.nextCols,isometric_sum (q.forward_iso hz)]
  exact G.mass_cp q.old (by norm_num)

lemma rightA_mass (hz : z.re = 1/2) : ∑ p, mass (rightA G D Z z p) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [rightA,isometric_sum q.cols,isometric_right q.iso]
  exact G.mass_cp q.old hz

lemma rightB_mass (hz : z.re = 1/2) : ∑ p, mass (rightB G W D Y z p) = 1 := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [rightB,isometric_sum (q.backward_iso hz),isometric_sum q.nextCols]
  exact W.mass_cp q.new hz

end Data

end LogRank.PPT.Square
