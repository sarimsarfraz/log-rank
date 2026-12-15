module
public import LogRank.PPTWedge.AmplifyPower

/-! Logarithmically many grouped copies. The local log dimension is at most 36 (log k)². -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


open Real Filter Topology

def rounds (k : ℕ) := ⌈log (k : ℝ)⌉₊

def localSize (k : ℕ) := (4 * k).choose 4 ^ rounds k

def productLimit (k : ℕ) := (2 / 3 : ℝ) ^ rounds k

lemma productLimit_zero : Tendsto productLimit atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
    (by norm_num)).comp (tendsto_nat_ceil_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

lemma rounds_bounds {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ rounds k ∧ (rounds k : ℝ) ≤ 3 * log (k : ℝ) := by
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hl : 1 / 2 ≤ log (k : ℝ) := by
    apply le_trans _ (log_le_log (by norm_num) h2)
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [log_inv] at h
    linarith
  constructor
  · exact Nat.ceil_pos.mpr (by linarith)
  · unfold rounds
    linarith [Nat.ceil_lt_add_one (a := log (k : ℝ)) (by linarith)]

lemma dimension_bound {k : ℕ} (hk : 2 ≤ k) :
    log (localSize k : ℝ) ≤ 36 * log (k : ℝ) ^ 2 := by
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k : ℝ) := by linarith
  have hb : 0 < (4 * k).choose 4 := Nat.choose_pos (by omega)
  have hc : ((4 * k).choose 4 : ℝ) ≤ ((4 : ℝ) * k) ^ 4 := by
    exact_mod_cast Nat.choose_le_pow (4 * k) 4
  have hs : log ((4 * k).choose 4 : ℝ) ≤ 12 * log (k : ℝ) := by
    apply (log_le_log (by positivity) hc).trans
    rw [log_pow, log_mul (by norm_num) hp.ne', show (4 : ℝ) = 2 * 2 by norm_num,
      log_mul (by norm_num) (by norm_num)]
    norm_num
    linarith [log_le_log (by norm_num) h2]
  rw [localSize, Nat.cast_pow, log_pow]
  calc
    _ ≤ (rounds k : ℝ) * (12 * log (k : ℝ)) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ (3 * log (k : ℝ)) * (12 * log (k : ℝ)) :=
      mul_le_mul_of_nonneg_right (rounds_bounds hk).2
        (mul_nonneg (by norm_num) (log_nonneg (by linarith)))
    _ = _ := by ring

/-- The product bound vanishes, while every two-site score remains one. -/
theorem amplification : Tendsto productLimit atTop (𝓝 0) ∧
    ∀ k : ℕ, 2 ≤ k → Example k (localSize k) (productLimit k) ∧
      log (localSize k : ℝ) ≤ 36 * log (k : ℝ) ^ 2 :=
  ⟨productLimit_zero, fun _ hk =>
    ⟨amplified hk (rounds_bounds hk).1, dimension_bound hk⟩⟩

end LogRank.PPT.Wedge
