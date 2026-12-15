module
public import LogRank.PPTSquare.Derivative

/-! The exact derivative telescopes over successive registers. -/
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

lemma form_sum (G : State K) (Z : J → Mat K) (h : ∑ b, (Z b)ᴴ * Z b = 1) :
    (∑ b, form G.A G.logM (Z b) 1).re = -cost G Z := by
  have h₁ (b : J) : form G.A G.logM (Z b) 1 =
      (Z b * G.A * (Z b)ᴴ * G.logM).trace -
      (G.A * ((Z b)ᴴ * Z b) * G.logM).trace := by
    simp only [form,Matrix.mul_one,Matrix.mul_sub,trace_sub,← Matrix.mul_assoc]
    rw [trace_mul_cycle (G.A * (Z b)ᴴ) G.logM (Z b)]
    simp only [Matrix.mul_assoc]
  have h₂ : ∑ b, (G.A * ((Z b)ᴴ * Z b) * G.logM).trace = -(G.H : ℂ) := by
    rw [← trace_sum,← Finset.sum_mul,← Finset.mul_sum,h,Matrix.mul_one,G.trace_log]
  simp_rw [h₁]
  rw [sum_sub_distrib,h₂,Complex.sub_re,Complex.neg_re,Complex.ofReal_re,
    Complex.re_sum,cost]
  ring

namespace Data
variable (q : Data G W D Z Y)
include q

lemma zero : energy G W D Z Y 0 = 1 := by
  have he (i : I) (b : J) : entry G W D Z Y (i,b) (i,b) 0 =
      (G.A * ((Z b)ᴴ * Z b) * ((D i)ᴴ * D i)).trace := by
    simp only [entry,step_zero,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (D i)ᴴ,q.swap,Matrix.mul_assoc]
  rw [energy,Fintype.sum_prod_type,sum_comm]
  simp_rw [he]
  simp only [← trace_sum,← Finset.mul_sum,q.iso,Matrix.mul_one,q.cols,G.tr]

lemma derivative :
    ∃ d : ℂ, Jet (energy G W D Z Y) d ∧ d.re = cost W Y - cost G Z := by
  refine ⟨_,energy_jet _ _ _ _ _,?_⟩
  rw [Fintype.sum_prod_type,sum_comm]
  simp_rw [q.at_mark]
  rw [sum_sub_distrib,Complex.sub_re,form_sum _ _ q.cols,form_sum _ _ q.nextCols]
  ring

end Data

end LogRank.PPT.Square
