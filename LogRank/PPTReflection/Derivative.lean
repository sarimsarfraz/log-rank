module
public import LogRank.PPTReflection.Entry
public import LogRank.PPTReflection.Channel

/-! The negative of the four-register information difference. -/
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

namespace Data
variable (q : Data G W V R D E Z Y)
include q

omit [DecidableEq N] in
lemma adjoint (i : I) (b : J) : (Z b)ᴴ * (E i)ᴴ = (D i)ᴴ * (Y b)ᴴ := by
  simpa only [conjTranspose_mul] using congrArg conjTranspose (q.commute i b)

lemma terms (p : I × J) : slope G W V R D E Z Y p p =
      (G.A * (Z p.2)ᴴ * V.logM * ((E p.1)ᴴ * E p.1) * Z p.2).trace -
      (G.A * (chain D Y p)ᴴ * R.logM * chain D Y p).trace +
      ((G.A * (D p.1)ᴴ * ((Y p.2)ᴴ * Y p.2) * W.logM * D p.1).trace -
      (G.A * (chain D Y p)ᴴ * chain D Y p * G.logM).trace) := by
  obtain ⟨i,b⟩ := p
  simp only [slope,delta,Matrix.mul_sub,Matrix.sub_mul,trace_add,trace_sub,chain,
    conjTranspose_mul,Matrix.mul_assoc,q.adjoint]
  rw [q.commute i b,← Matrix.mul_assoc (Z b)ᴴ (E i)ᴴ,q.adjoint,Matrix.mul_assoc (D i)ᴴ (Y b)ᴴ]

omit [DecidableEq N] in
lemma first :
    (∑ p : I × J, (G.A * (Z p.2)ᴴ * V.logM * ((E p.1)ᴴ * E p.1) * Z p.2).trace)
        = - (V.H:ℂ) := by
  rw [Fintype.sum_prod_type,sum_comm]
  have he (b : J) :
      ∑ i, (G.A * (Z b)ᴴ * V.logM * ((E i)ᴴ * E i) * Z b).trace =
        (G.A * (Z b)ᴴ * V.logM * Z b).trace := by
    rw [← trace_sum,← Matrix.sum_mul,← Matrix.mul_sum,q.e.iso,Matrix.mul_one]
  simp_rw [he]
  rw [q.z.test,V.trace_log]

omit [DecidableEq N] in
lemma third :
    (∑ p : I × J, (G.A * (D p.1)ᴴ * ((Y p.2)ᴴ * Y p.2) * W.logM * D p.1).trace)
        = - (W.H:ℂ) := by
  rw [Fintype.sum_prod_type]
  have he (i : I) :
      ∑ b, (G.A * (D i)ᴴ * ((Y b)ᴴ * Y b) * W.logM * D i).trace =
        (G.A * (D i)ᴴ * W.logM * D i).trace := by
    rw [← trace_sum,← Matrix.sum_mul,← Matrix.sum_mul,← Matrix.mul_sum,q.y.iso,Matrix.mul_one]
  simp_rw [he]
  rw [q.d.test,W.trace_log]

lemma derivative :
    ∃ d : ℂ, Jet (energy G W V R D E Z Y) d ∧ d.re = -gap G W V R := by
  refine ⟨_,energy_jet _ _ _ _ _ _ _ _,?_⟩
  have h := q.d.comp q.y
  simp only [q.terms,sum_add_distrib,sum_sub_distrib,q.first,q.third,h.test,h.complete,
    R.trace_log,G.trace_log,Complex.add_re,Complex.sub_re,Complex.neg_re,Complex.ofReal_re,gap]
  ring

lemma zero : energy G W V R D E Z Y 0 = 1 := by
  have he (p : I × J) : entry G W V R D E Z Y p p 0 =
      (G.A * (chain D Y p)ᴴ * chain D Y p * (1 : Mat K)).trace := by
    simp only [entry,step_zero,chain,Matrix.mul_one,conjTranspose_mul,← Matrix.mul_assoc]
    rw [Matrix.mul_assoc G.A _ (E p.1)ᴴ,q.adjoint,← Matrix.mul_assoc]
  simp only [energy,he]
  rw [(q.d.comp q.y).complete,Matrix.mul_one,G.tr]

end Data

end LogRank.PPT.Reflection
