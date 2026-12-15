module
public import LogRank.PPTReflection.Isometry
public import LogRank.PPTHilbert.Mass

/-! Both isometries may change the space on which a message lives. -/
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

def leftA (G : State K) (V : State M) (R : State N) (E : I → Matrix N M ℂ) (Z : J → Matrix M K ℂ)
    (z : ℂ) (p : I × J) := step V R (E p.1) z * (Z p.2 * G.cp (1/2))

def leftB (G : State K) (W : State L) (D : I → Matrix L K ℂ) (Y : J → Matrix N L ℂ)
    (z : ℂ) (p : I × J) := Y p.2 * (step G W (D p.1) z * G.cp (1/2))

def rightA (G : State K) (D : I → Matrix L K ℂ) (Z : J → Matrix M K ℂ)
    (z : ℂ) (p : I × J) := Z p.2 * (G.cp z * (D p.1)ᴴ)

def rightB (W : State L) (V : State M) (R : State N) (E : I → Matrix N M ℂ)
    (Y : J → Matrix N L ℂ)
    (z : ℂ) (p : I × J) := step R V (E p.1)ᴴ z * (Y p.2 * W.cp z)

namespace Data
variable (q : Data G W V R D E Z Y) {z : ℂ}
include q

lemma leftA_mass (hz : z.re = 0) : ∑ p, mass (leftA G V R E Z z p) = 1 := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [leftA,isometric_sum (q.e.forward_iso hz),isometric_sum q.z.iso]
  exact G.mass_cp q.d.old (by norm_num)

omit [DecidableEq N] in
lemma leftB_mass (hz : z.re = 0) : ∑ p, mass (leftB G W D Y z p) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [leftB,isometric_sum q.y.iso,isometric_sum (q.d.forward_iso hz)]
  exact G.mass_cp q.d.old (by norm_num)

omit [DecidableEq N] in
lemma rightA_mass (hz : z.re = 1/2) : ∑ p, mass (rightA G D Z z p) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [rightA,isometric_sum q.z.iso,isometric_right q.d.iso]
  exact G.mass_cp q.d.old hz

lemma rightB_mass (hz : z.re = 1/2) : ∑ p, mass (rightB W V R E Y z p) = 1 := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [rightB,isometric_sum (q.e.backward_iso hz),isometric_sum q.y.iso]
  exact W.mass_cp q.d.new hz

end Data

end LogRank.PPT.Reflection
