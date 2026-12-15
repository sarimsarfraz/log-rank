module
public import LogRank.PPTReflection.Errors
public import LogRank.PPTReflection.Derivative

/-! Positivity of the four-entropy difference from the two boundary contractions. -/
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

lemma left_normal {z : ℂ} (hz : z.re = 0) :
    (energy G W V R D E Z Y z).re ≤ 1 := by
  rw [q.left_energy hz]
  apply (Complex.re_le_norm _).trans
  have hh := family_cs (leftA G V R E Z z) (leftB G W D Y z)
  rw [q.leftA_mass hz,q.leftB_mass hz,one_mul] at hh
  exact le_of_sq_le_sq (by simpa using hh) zero_le_one

lemma right_normal {z : ℂ} (hz : z.re = 1/2) :
    (energy G W V R D E Z Y z).re ≤ 1 := by
  rw [q.right_energy hz]
  apply (Complex.re_le_norm _).trans
  have hh := family_cs (rightA G D Z z) (rightB W V R E Y z)
  rw [q.rightA_mass hz,q.rightB_mass hz,one_mul] at hh
  exact le_of_sq_le_sq (by simpa using hh) zero_le_one

/-- Strong subadditivity in the form needed for these channel squares. -/
theorem nonneg : 0 ≤ gap G W V R := by
  obtain ⟨d,h,he⟩ := q.derivative
  obtain ⟨B,hB⟩ := h.bounded
  let F := energy G W V R D E Z Y
  have hb : ∃ M : ℝ, ∀ z, PPTStrip.InStrip z → (F z - 1).re ≤ M := by
    refine ⟨B-1,fun z hz => ?_⟩
    rw [Complex.sub_re,Complex.one_re]
    exact sub_le_sub ((Complex.re_le_norm _).trans (hB _ hz)) le_rfl
  have h₀ : (F 0 - 1).re = 0 := by simp [F,q.zero]
  have ht := PPTStrip.boundary_deriv (h.entire.sub (differentiable_const 1)) hb
    (fun z hz => by
      simp only [Pi.sub_apply,Complex.sub_re,Complex.one_re]
      exact add_nonpos (sub_nonpos.mpr (q.left_normal hz))
        (sub_nonpos.mpr (q.left_normal (z := conj z) hz)))
    (fun z hz => by
      simp only [Pi.sub_apply,Complex.sub_re,Complex.one_re]
      exact add_nonpos (sub_nonpos.mpr (q.right_normal hz))
        (sub_nonpos.mpr (q.right_normal (z := conj z) hz))) h₀ (h.deriv.sub_const 1)
  linarith only [he,ht]

end Data

end LogRank.PPT.Reflection
