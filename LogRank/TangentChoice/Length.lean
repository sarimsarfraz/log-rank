module
public import LogRank.TangentChoice.Payment

/-! The integer power used for the second tensor length. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Real
open TangentStates (exponent)

namespace Span
variable {S k F : ℝ} {L Lr : ℕ} (h : Span S k F L Lr)
include h

lemma long {j : ℕ} (hj : stride ≤ j) :
    (5000*S*S^1000)^10 ≤ S^j := by
  have h₁ : 1 ≤ S := by linarith only [h.scale]
  have h₂ : 5000 ≤ S^2 := by nlinarith only [h.scale]
  calc
    _ ≤ (S^2 * S * S^1000)^10 := by gcongr
    _ = S^((2+1+1000)*10) := by rw [← pow_succ,← pow_add,← pow_mul]
    _ ≤ _ := pow_le_pow_right₀ h₁ (by unfold stride at hj; omega)

lemma short {j : ℕ} (hj : j < jump stride) :
    S^j ≤ k^(1/100000:ℝ) := by
  apply h.fits
  have hj' : (j:ℝ) ≤ 20001000 := by
    exact_mod_cast (show j ≤ 20001000 by unfold jump stride at hj; omega)
  linarith only [hj',h.f_one]

end Span

lemma power_swap (n i j : ℕ) :
    (((100*n)^(j*i):ℕ):ℝ) = (((100*n)^i:ℕ):ℝ)^j := by
  rw [Nat.mul_comm j i,pow_mul,Nat.cast_pow]
end LogRank.TangentArity.Cut
