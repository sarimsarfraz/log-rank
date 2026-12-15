module
public import LogRank.ScaleNumbers.Weak

/-! Preserving the accuracy exponent in both uses of extraction. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleNumbers
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts

variable {K D B U V L P S R W M C ξ θ δ ε N r t z d e c b a u v x y : ℝ} {p q m n : ℕ}
variable {s : Stage} {H : ℝ}

variable {l τ j : ℝ}

/-- Only the fraction ξ of the raw log norm should enter the coefficient cost. -/
lemma retain (hτ : 0 < τ) (hR : 0 < R) (hr : Major R u)
    (ht : Major τ⁻¹ v) (hx' : Major x b)
    (hcost : b + (u+v)*s.ξ + s.C*(s.D+a+j+1)/s.ξ ≤ l) :
    x*τ/exp l ≤ precision s.C s.D R s.ξ τ a j := by
  have hd := ((hr.div ht).rpow s.hξ.le).mul hx'
  have he : x * (R/τ)^s.ξ ≤ exp (l + -s.C*(s.D+a+j+1)/s.ξ) := by
    rw [mul_comm]
    exact (hd.mono (by rw [neg_mul,neg_div]; linarith only [hcost])).le
  rw [exp_add] at he
  unfold precision
  rw [show τ/R = (R/τ)⁻¹ by rw [inv_div],inv_rpow (by positivity)]
  have hr' : 0 < (R/τ)^s.ξ := by positivity
  field_simp
  simpa only [neg_mul,neg_div] using he

lemma major_inv_exp (x : ℝ) : Major (exp x)⁻¹ (-x) := by
  rw [← exp_neg]
  exact Major.exp_self _

lemma major_inv_exp_neg (x : ℝ) : Major (exp (-x))⁻¹ x := by
  rw [exp_neg,inv_inv]
  exact Major.exp_self _

end LogRank.ScaleNumbers
