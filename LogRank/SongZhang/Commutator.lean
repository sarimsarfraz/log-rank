module
public import LogRank.SongZhang.Coupling

/-! A commutator estimate for a square root, and its prediction consequence. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X]

lemma per_entry {a b u y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a*a*u + a*y = u*(b*b) + z*b) :
    (a*u-u*b)^2 ≤ y^2 + z^2 := by
  by_cases h0 : a+b=0
  · have : a=0 := by linarith
    have : b=0 := by linarith
    subst a b
    rw [zero_mul,mul_zero,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    positivity
  have t : (a+b)*(a*u-u*b) = z*b-a*y := by linarith
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero h0)
  rw [← mul_pow,t]
  nlinarith [sq_nonneg (a*z+b*y),mul_nonneg (mul_nonneg ha hb)
    (add_nonneg (sq_nonneg y) (sq_nonneg z))]

lemma frame_commutator (e : Frame X) (d : X → ℝ) (hd : ∀ i, 0 ≤ d i)
    (F E : Mat X)
    (h : e.op d * e.op d * F + e.op d * E = F * (e.op d * e.op d) + Eᵀ * e.op d) :
    hs2 (e.op d * F - F * e.op d) ≤ 2 * hs2 E := by
  let U := e.U
  let W (A : Mat X) := Uᵀ * A * U
  have w_hs (A) : hs2 (W A) = hs2 A := by
    rw [show W A = e.Uᵀ * A * e.U by rfl,hs2_right e.right,hs2_left]
    rw [transpose_transpose,e.right]
  have wl (A : Mat X) : W (e.op d * A) = diagonal d * W A := by
    simp only [W,U,← Matrix.mul_assoc,e.act_op]
  have wr (A : Mat X) : W (A * e.op d) = W A * diagonal d := by
    simp only [W,U,Matrix.mul_assoc,e.op_act]
  have w_add (A B : Mat X) : W (A+B) = W A + W B := by
    simp only [W,Matrix.add_mul,Matrix.mul_add]
  have w_sub (A B : Mat X) : W (A-B) = W A - W B := by
    simp only [W,Matrix.sub_mul,Matrix.mul_sub]
  have wt : W Eᵀ = (W E)ᵀ := by
    simp only [W,transpose_mul,transpose_transpose,Matrix.mul_assoc]
  have he := congrArg W h
  rw [w_add,w_add,Matrix.mul_assoc _ (e.op d) F,wl,wl,wl,← Matrix.mul_assoc F,wr,wr,wr,wt] at he
  rw [← w_hs (e.op d * F - F * e.op d),w_sub,wl,wr,← w_hs E,two_mul,
    ← hs2_transpose (W E)]
  have hw : hs2 (W E)ᵀ = hs2 (W E) := hs2_transpose _
  conv_rhs => rhs; rw [hw]
  simp only [hs2,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have hij := congrFun (congrFun he i) j
  simp only [Matrix.add_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,transpose_apply] at hij
  rw [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,transpose_apply,add_comm]
  exact per_entry (hd i) (hd j) (by linarith)

lemma commutator (ρ : State X) (F E : Mat X)
    (h : ρ.A * F + root ρ.psd * E = F * ρ.A + Eᵀ * root ρ.psd) :
    hs2 (root ρ.psd * F - F * root ρ.psd) ≤ 2 * hs2 E := by
  apply frame_commutator _ _ (fun _ => sqrt_nonneg _)
  change root ρ.psd * root ρ.psd * F + _ = _ * (root ρ.psd * root ρ.psd) + _
  rw [root_mul]
  exact h

lemma commutator_risk (p : Law X) (ρ : State X) (hp : ∀ x, ρ.A x x = p x)
    (f : X → ℝ) (E : Mat X)
    (h : (ρ.A * diagonal f + root ρ.psd * E)ᵀ = ρ.A * diagonal f + root ρ.psd * E) :
    (couple p ρ hp).risk f ≤ 2 * hs2 E := by
  rw [transpose_add,transpose_mul,transpose_mul,root_symm,symm_of_psd ρ.psd,
    diagonal_transpose] at h
  refine ((couple p ρ hp).risk_le f f).trans
    (le_trans ?_ (commutator ρ (diagonal f) E h.symm))
  rw [coupled_E]
  simp only [hs2,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  refine le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_)
  ring

end LogRank.SongZhang.Gram
