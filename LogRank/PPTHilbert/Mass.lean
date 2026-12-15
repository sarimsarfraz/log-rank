module
public import LogRank.PPTHilbert.Basic
public import LogRank.PPTPower.Power

/-! Isometric rows or columns preserve total squared mass. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [Fintype K] [Fintype L]

variable [DecidableEq K]

lemma isometric_sum {C : I → Matrix L K ℂ} (h : ∑ i, (C i)ᴴ * C i = 1)
    (A : Matrix K J ℂ) : ∑ i, mass (C i * A) = mass A := by
  unfold mass hs
  rw [← Complex.re_sum,← trace_sum]
  simp only [conjTranspose_mul,Matrix.mul_assoc]
  simp_rw [← Matrix.mul_assoc _ (C _) A]
  rw [← Matrix.mul_sum,← Matrix.sum_mul,h,Matrix.one_mul]

lemma mass_adj (A : Matrix I J ℂ) : mass Aᴴ = mass A := by
  rw [mass,hs,conjTranspose_conjTranspose,trace_mul_comm,mass,hs]

lemma isometric_right {C : I → Matrix L K ℂ} (h : ∑ i, (C i)ᴴ * C i = 1)
    (A : Matrix J K ℂ) : ∑ i, mass (A * (C i)ᴴ) = mass A := by
  calc
    _ = ∑ i, mass (C i * Aᴴ) := by
      refine sum_congr rfl fun i _ => ?_
      rw [← mass_adj (A * (C i)ᴴ),conjTranspose_mul,conjTranspose_conjTranspose]
    _ = _ := (isometric_sum h _).trans (mass_adj A)

lemma State.mass_cp (G : State K) (hp : G.A.PosDef) {z : ℂ} (hz : z.re = 1/2) :
    mass (G.cp z) = 1 := by
  rw [mass,hs,G.cp_adj,G.cp_full hp,G.tr,Complex.one_re]
  rw [add_comm,Complex.add_conj,hz]
  norm_num

end LogRank.PPT
