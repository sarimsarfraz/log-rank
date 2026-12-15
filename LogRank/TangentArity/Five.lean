module
public import LogRank.TangentArity.Repeat

/-!
# A five-point smoothing rule

For any complex number in the unit disk we realize it as the mean of
a fixed five-point alphabet. The variance is always eight. The squared
likelihood cost relative to the unbiased law grows only quadratically
in the displacement, which lets us tensor this rule over coordinates.
-/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

def node : Fin 5 → ℂ := ![0,4,-4,4*Complex.I,-4*Complex.I]

def mass (z : ℂ) : Fin 5 → ℝ :=
  ![1/2 - ‖z‖^2/16,
    1/8 + z.re/8 + ‖z‖^2/64, 1/8 - z.re/8 + ‖z‖^2/64,
    1/8 + z.im/8 + ‖z‖^2/64, 1/8 - z.im/8 + ‖z‖^2/64]

def shifted (z : ℂ) (hz : ‖z‖ ≤ 1) : Law (Fin 5) where
  mass := mass z
  nn := by
    have hr := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
    have hi := abs_le.mp ((Complex.abs_im_le_norm z).trans hz)
    have hs := pow_le_one₀ (norm_nonneg z) hz (n := 2)
    intro j
    fin_cases j <;> simp only [mass] <;> norm_num <;> linarith [sq_nonneg ‖z‖]
  total := by norm_num [Fin.sum_univ_succ,mass]; ring

def neutral := shifted 0 (by simp)

lemma neutral_full (i : Fin 5) : 0 < neutral i := by
  fin_cases i <;> norm_num [neutral,shifted,mass]

lemma shifted_mean (z : ℂ) (hz : ‖z‖ ≤ 1) : meanC (shifted z hz) node = z := by
  apply Complex.ext <;> norm_num [meanC,node,shifted,mass,Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im] <;> ring

lemma shifted_second (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (shifted z hz).E (fun i => ‖node i‖^2) = ‖z‖^2 + 8 := by
  norm_num [E,node,shifted,mass,Fin.sum_univ_succ,norm_mul]
  ring

lemma shifted_cost (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∑ i, (shifted z hz i)^2 / neutral i ≤ exp (‖z‖^2) := by
  have he : ∑ i, (shifted z hz i)^2 / neutral i =
      1 + ‖z‖^2/4 + (‖z‖^2)^2/64 := by
    norm_num [neutral,shifted,mass,Fin.sum_univ_succ,← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    ring
  rw [he]
  have ht := pow_le_one₀ (norm_nonneg z) hz (n := 2)
  nlinarith only [ht,sq_nonneg ‖z‖,add_one_le_exp (‖z‖^2)]

end LogRank.TangentArity.Transport

