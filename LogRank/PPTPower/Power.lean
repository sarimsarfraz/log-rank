module
public import LogRank.PPTPower.Basic

/-! Entire powers and cancellation on the support of a strictly positive state. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [Fintype K] [Fintype L]

variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

namespace State
variable (G : State I)

/-- On strictly positive inputs this is the usual complex power.
The analytic family assigns value one on the kernel. -/
def cp (z : ℂ) := G.op (fun t => Complex.exp (z * (Real.log t : ℂ)))

lemma cp_zero : G.cp 0 = 1 := by
  simp only [cp,zero_mul,Complex.exp_zero,G.op_one]

lemma cp_add (a b : ℂ) : G.cp a * G.cp b = G.cp (a+b) := by
  simp only [cp,G.op_mul,add_mul,Complex.exp_add]

lemma cp_adj (a : ℂ) : (G.cp a)ᴴ = G.cp (conj a) := by
  simp only [cp,G.op_adj,← Complex.exp_conj,map_mul,Complex.conj_ofReal]

lemma cp_one (h : G.A.PosDef) : G.cp 1 = G.A := by
  rw [cp,op,← G.spectral,op]
  congr 3
  ext i : 1
  rw [one_mul,← Complex.ofReal_exp,Real.exp_log (G.eig_pos h i)]

lemma cp_pair (a b : ℂ) (h : a+b = 0) : G.cp a * G.cp b = 1 := by
  rw [cp_add,h,cp_zero]

lemma cp_full (hG : G.A.PosDef) (a b : ℂ) (h : a+b = 1) : G.cp a * G.cp b = G.A := by
  rw [cp_add,h,G.cp_one hG]

lemma cp_comm (z : ℂ) : G.cp z * G.A = G.A * G.cp z := by
  rw [← G.spectral,cp,G.op_mul,G.op_mul]
  simp only [mul_comm]

lemma cp_neg (z : ℂ) : G.cp (-z) * G.cp z = 1 := G.cp_pair _ _ (neg_add_cancel _)
lemma cp_neg' (z : ℂ) : G.cp z * G.cp (-z) = 1 := G.cp_pair _ _ (add_neg_cancel _)

end State

end LogRank.PPT
