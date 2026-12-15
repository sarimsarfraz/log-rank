module
public import LogRank.ScaleStep.Main
public import LogRank.ScalePrice.Complete

/-! A polynomial hierarchy of allowances, linear in the input logarithm. -/
@[expose] public section
noncomputable section
namespace LogRank.ScalePass
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers

variable {s : Stage} {A U W δ a b x y u v : ℝ} {n m i j k p q : ℕ}

/-- We charge each complete pass a fixed power of the common polynomial A.
Only one factor of U, the logarithmic size at entry, is charged. -/
def level (A U : ℝ) (i : ℕ) : ℝ := A^i*U

lemma level_zero (A U : ℝ) : level A U 0 = U := by simp [level]

lemma level_one (A U : ℝ) : level A U 1 = A * U := by simp [level]

lemma level_add (A U : ℝ) (i j : ℕ) :
    level A U (i+j) = A^i * level A U j := by rw [level,level,pow_add,mul_assoc]

lemma level_succ (A U : ℝ) (i : ℕ) :
    level A U (i+1) = A * level A U i := by rw [Nat.add_comm,level_add,pow_one]

structure Ladder (A U : ℝ) : Prop where
  big : 10000 ≤ A
  one : 1 ≤ U

namespace Ladder
variable (h : Ladder A U)
include h

lemma base_one : 1 ≤ A := by linarith only [h.big]
lemma ap : 0 < A := zero_lt_one.trans_le h.base_one lemma up : 0 < U := zero_lt_one.trans_le h.one
lemma power (i : ℕ) : A^i ≤ level A U i :=
  le_mul_of_one_le_right (pow_nonneg h.ap.le _) h.one
lemma ge (i : ℕ) : 1 ≤ level A U i := (one_le_pow₀ h.base_one).trans (h.power i)
lemma pos (i : ℕ) : 0 < level A U i := zero_lt_one.trans_le (h.ge i)

lemma mono (hij : i ≤ j) : level A U i ≤ level A U j :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.base_one hij) h.up.le

lemma start (i : ℕ) : U ≤ level A U i := by
  simpa only [level_zero] using h.mono (Nat.zero_le i)

lemma factor (i : ℕ) : 10000 * level A U i ≤ level A U (i+1) := by
  rw [level_succ]
  exact mul_le_mul_of_nonneg_right h.big (h.pos _).le

lemma rise (hij : i < j) : 10000 * level A U i ≤ level A U j :=
  (h.factor i).trans (h.mono hij)

lemma base_le (hi : 1 ≤ i) : A ≤ level A U i :=
  (le_self_pow₀ h.base_one (by omega)).trans (h.power i)

lemma amp (hx : x ≤ A) (h0 : 0 ≤ x) (hy : y ≤ level A U i) :
    x*y ≤ level A U (i+1) := by
  rw [level_succ]
  exact (mul_le_mul_of_nonneg_left hy h0).trans (mul_le_mul_of_nonneg_right hx (h.pos _).le)

lemma amplify (hx : x ≤ A^i) (h0 : 0 ≤ x) (hy : y ≤ level A U j) :
    x*y ≤ level A U (i+j) := by
  rw [level_add]
  exact (mul_le_mul_of_nonneg_left hy h0).trans (mul_le_mul_of_nonneg_right hx (h.pos _).le)

lemma hundred (hi : 1 ≤ i) : 10000 ≤ level A U i := h.big.trans (h.base_le hi)

end Ladder

end LogRank.ScalePass
