module

public import LogRank.ScaleTransfer.Parameters

/-!
# A common integer majorant for both transfer estimates
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace TransferSize

variable {K e m y c : ℝ} {n a : ℕ}

def cap (m : ℝ) : ℝ := 10^100*m^3

lemma cap_large (h : 2 ≤ m) : 10^100 ≤ cap m :=
  le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith : 1 ≤ m))

lemma cap_self (h : 2 ≤ m) : m ≤ cap m := by
  have hh : 1 ≤ m := by linarith
  exact (le_self_pow₀ hh (by decide : 3 ≠ 0)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

lemma cap_three (h : 2 ≤ m) : 3 ≤ cap m :=
  (by norm_num : (3:ℝ) ≤ 10^100).trans (cap_large h)

lemma large_log (hc : 0 < c) (ha : 10^100 ≤ c*2^a) (hm : 2 ≤ m)
    (he : 0 < e) (hinv : 1/e ≤ m) (hy : m^((a+4)*2) ≤ y) :
    cap m ≤ y*(c*e) ∧ log y ≤ y*(c*e) := by
  have hp : 0 < m := by linarith
  have h₁ : 1 ≤ m := by linarith
  have hy' : 0 < y := (by positivity : 0 < m^((a+4)*2)).trans_le hy
  have hsq : m^(a+4) ≤ √y := by
    rwa [le_sqrt (by positivity) hy'.le,← pow_mul]
  have hs : 1 ≤ √y := (one_le_pow₀ h₁).trans hsq
  have h₂ := ha.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hm a) hc.le)
  have h₃ := (div_le_iff₀ he).mp hinv
  have hb : cap m ≤ c*e*√y := by
    calc
      cap m ≤ c*m^a*m^3 := mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ ≤ c*m^a*m^3*(m*e) := le_mul_of_one_le_right (by positivity) h₃
      _ = c*e*m^(a+4) := by rw [pow_add]; ring
      _ ≤ c*e*√y := mul_le_mul_of_nonneg_left hsq (by positivity)
  have hh := mul_le_mul_of_nonneg_right hb (sqrt_nonneg y)
  rw [mul_assoc (c*e),mul_self_sqrt hy'.le,mul_comm (c*e)] at hh
  refine ⟨(le_mul_of_one_le_right (by linarith [cap_three hm] : 0 ≤ cap m) hs).trans hh,?_⟩
  have hl := log_le_rpow_div hy'.le (by norm_num : (0:ℝ)<1/2)
  rw [← sqrt_eq_rpow] at hl
  exact (show log y ≤ 2 * √y by linarith only [hl]).trans
    ((mul_le_mul_of_nonneg_right ((by norm_num : (2:ℝ) ≤ 3).trans (cap_three hm))
      (sqrt_nonneg y)).trans hh)

/-- The majorant leaves enough room for any specified polynomial. -/
structure Window (n : ℕ) (K e m c : ℝ) (S : ℕ) : Prop where
  big : (10:ℝ)^100 ≤ S
  base : m ≤ S
  count : K^(c*e) ≤ S
  log_le : log K ≤ S
  growth : (S:ℝ)^n ≤ K^((e/8)/32)
  pay : ∀ z : ℝ, 0 < z → log z ≤ cap m → z ≤ S

lemma range_window (hK : 2 ≤ K) (hm : 2 ≤ m) (he : 0 < e) (hinv : 1/e ≤ m)
    (hc : 0 < c) (ha : 10^100 ≤ c*2^a) (hn : c*(2*n:ℝ) ≤ 1/256)
    (hg : m^((a+4)*2) ≤ log K) : ∃ S : ℕ, Window n K e m c S := by
  have hk : 1 ≤ K := by linarith
  have hp : 0 < K := by linarith
  obtain ⟨hu,hl⟩ := large_log hc ha hm he hinv hg
  let Q := K^(c*e)
  have hq : cap m ≤ Q := hu.trans ((le_add_of_nonneg_right zero_le_one).trans
    ((add_one_le_exp _).trans_eq (rpow_def_of_pos hp _).symm))
  have h₂ : 3 ≤ Q := (cap_three hm).trans hq
  have h₁ : 0 < log K := (by positivity : 0 < m^((a+4)*2)).trans_le hg
  have hh := Nat.le_ceil Q
  refine ⟨⌈Q⌉₊,(cap_large hm).trans (hq.trans hh),(cap_self hm).trans (hq.trans hh),hh,
    ?_,?_,?_⟩
  · exact (((log_le_iff_le_exp h₁).mp hl).trans_eq (rpow_def_of_pos hp _).symm).trans hh
  · have hs : (⌈Q⌉₊:ℝ) ≤ Q^2 := by
      have hh' := Nat.ceil_lt_add_one (by linarith : 0 ≤ Q)
      nlinarith only [h₂,hh']
    refine (pow_le_pow_left₀ (by positivity) hs n).trans ?_
    unfold Q
    rw [← pow_mul,← rpow_mul_natCast hp.le]
    apply rpow_le_rpow_of_exponent_le hk
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hn he.le]
  intro z hz hz'
  exact (((log_le_iff_le_exp hz).mp (hz'.trans hu)).trans_eq (rpow_def_of_pos hp _).symm).trans hh

end TransferSize
end LogRank.ScaleTransfer.Coord
