module
public import LogRank.PPTReflection.Gap
public import LogRank.PPTDual.Analytic

/-! Reflection at a family of complex powers of the initial state. -/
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

open LogRank.PPT.Dual

def deviation (G : State K) (W : State L) (V : State M) (R : State N)
    (D : I → Matrix L K ℂ) (E : I → Matrix N M ℂ) (Z : J → Matrix M K ℂ)
    (Y : J → Matrix N L ℂ) (T : Mat (I × J)) (z : ℂ) : ℝ :=
  (eval G W V R D E Z Y T 0).re -
    (reference G D Z T z + reference G D Z T (conj z))/2

namespace Data
variable (q : Data G W V R D E Z Y) {T : Mat (I × J)}
include q

theorem certificate (ht : Test T) {s : ℝ} (hs : 0 < s) :
    Certificate (deviation G W V R D E Z Y T) (-gap G W V R / s - s/2) := by
  obtain ⟨d,hf,hd⟩ := q.derivative
  obtain ⟨a,hg⟩ := eval_jet G W V R D E Z Y T
  rw [← hd]
  exact Dual.certificate (h := reference G D Z T) hs hf hg q.zero
    (fun _ hz => q.left_error ht hz) (fun _ hz => q.right_error ht hz)

theorem bound (ht : Test T) {s c : ℝ} (hs : 0 < s)
    (h : ∀ z : ℂ, z.re = 1/2 → c ≤ deviation G W V R D E Z Y T z) :
    c ≤ gap G W V R/s + s/2 := by
  have h₀ := (q.certificate ht hs).bound h
  rw [neg_div] at h₀
  linarith only [h₀]

end Data

end LogRank.PPT.Reflection
