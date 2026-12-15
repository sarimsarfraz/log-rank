module

public import LogRank.TangentAlgebra.Cost

/-!
# Polynomial envelopes for the graded coefficient recurrence
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

/-- A direct upper bound for the truncated binomial recurrence. -/
def curve (d : ℝ) (l j : ℕ) : ℝ := (1+(l:ℝ)*d)^j

/-- A forced recurrence with an extra error on every level at every step. -/
def forced (d e : ℝ) (l j : ℕ) : ℝ := l*e*curve d l j

variable {d e : ℝ} {l j N n : ℕ}

lemma curve_one (hd : 0 ≤ d) (l j : ℕ) : 1 ≤ curve d l j :=
  one_le_pow₀ (le_add_of_nonneg_right (by positivity))

lemma curve_mono (hd : 0 ≤ d) (hl : l ≤ N) (hj : j ≤ n) : curve d l j ≤ curve d N n := by
  have hn : 1 ≤ 1+(N:ℝ)*d := le_add_of_nonneg_right (by positivity)
  have h : 1+(l:ℝ)*d ≤ 1+(N:ℝ)*d := by gcongr
  exact (pow_le_pow_left₀ (by positivity) h j).trans (pow_le_pow_right₀ hn hj)

lemma curve_step (hd : 0 ≤ d) (l j : ℕ) :
    curve d l (j+1) + d*curve d l j ≤ curve d (l+1) (j+1) := by
  have hu := curve_mono hd (Nat.le_succ l) (le_refl j)
  calc
    _ = curve d l j * (1+((l+1:ℕ):ℝ)*d) := by unfold curve; push_cast; ring
    _ ≤ curve d (l+1) j * (1+((l+1:ℕ):ℝ)*d) :=
      mul_le_mul_of_nonneg_right hu (by positivity)
    _ = _ := (pow_succ _ _).symm

lemma forced_nonneg (hd : 0 ≤ d) (he : 0 ≤ e) (l j : ℕ) : 0 ≤ forced d e l j :=
  mul_nonneg (by positivity) (zero_le_one.trans (curve_one hd _ _))

lemma forced_mono (hd : 0 ≤ d) (he : 0 ≤ e) (hl : l ≤ N) (hj : j ≤ n) :
    forced d e l j ≤ forced d e N n :=
  mul_le_mul (by gcongr) (curve_mono hd hl hj) (zero_le_one.trans (curve_one hd _ _))
    (by positivity)

lemma forced_zero (d e : ℝ) (j : ℕ) : forced d e 0 j = 0 := by simp [forced]

lemma forced_bottom (d e : ℝ) (l : ℕ) :
    forced d e l 0 + e = forced d e (l+1) 0 := by
  simp only [forced,curve,pow_zero,Nat.cast_add,Nat.cast_one]
  ring

lemma forced_step (hd : 0 ≤ d) (he : 0 ≤ e) (l j : ℕ) :
    forced d e l (j+1) + d*forced d e l j + e ≤ forced d e (l+1) (j+1) := by
  have ht := mul_le_mul_of_nonneg_left (curve_step hd l j) (by positivity : 0 ≤ l*e)
  have he' := le_mul_of_one_le_right he (curve_one hd (l+1) (j+1))
  unfold forced
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [ht,he']

end LogRank.TangentBudget
