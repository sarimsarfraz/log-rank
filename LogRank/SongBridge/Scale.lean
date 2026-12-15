module
public import LogRank.SongBridge.Coordinates

/-! Numerical bounds for the change of measure and geometric rank descent. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Bridge
open Finset Matrix Real
open scoped Classical Matrix

def cube (n : ℕ) : ℝ := (n:ℝ)^(1/3:ℝ)
def ell (n : ℕ) : ℝ := log (2*(n:ℝ))
def scale (n : ℕ) : ℝ := cube n * (ell n)^7
def temp (n : ℕ) : ℝ := (n:ℝ)/(1000*cube n)
def charge (C : ℝ) (n : ℕ) := C * (n:ℝ) / temp n * ell n

variable {n m : ℕ} {C : ℝ}

lemma cube_pow (n : ℕ) : (cube n)^3 = n := by
  simpa only [cube,one_div,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow
    (Nat.cast_nonneg (α := ℝ) n) (by decide : (3:ℕ) ≠ 0)

lemma cube_ge (hn : 1 ≤ n) : 1 ≤ cube n :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

lemma ell_ge (hn : 1 ≤ n) : (1:ℝ)/2 ≤ ell n := by
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at h
  exact h.trans (log_le_log (by norm_num) (by linarith))

lemma scale_pos (hn : 1 ≤ n) : 0 < scale n := by
  have hc := cube_ge hn
  have hl := ell_ge hn
  unfold scale
  exact mul_pos (by linarith) (pow_pos (by linarith) _)

lemma scale_ge (hn : 1 ≤ n) : 1 ≤ 128 * scale n := by
  have hl := ell_ge hn
  have h := pow_le_pow_left₀ (by norm_num) hl 7
  have hm := mul_le_mul (cube_ge hn) h (by norm_num) (by linarith [cube_ge hn])
  unfold scale
  linarith

lemma ell_bound (hn : 1 ≤ n) : ell n ≤ 64 * (ell n)^7 := by
  have hl := ell_ge hn
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hl 6)
    (by linarith : 0 ≤ ell n)
  linarith

lemma scale_log (hn : 1 ≤ n) : ell n ≤ 64 * scale n := by
  have hl := ell_ge hn
  have h := mul_le_mul_of_nonneg_right (cube_ge hn) (by positivity : 0 ≤ (ell n)^7)
  unfold scale
  linarith only [h,ell_bound hn]

lemma scale_twice (hn : 1 ≤ n) : scale (2*n) ≤ 256 * scale n := by
  have hc := cube_ge hn
  have hl := ell_ge hn
  have he : ell (2*n) ≤ 2*ell n := by
    have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h₁ : log 2 ≤ ell n := log_le_log (by norm_num) (by linarith)
    rw [ell,Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
    unfold ell at *
    linarith
  have hx : cube (2*n) ≤ 2 * cube n := by
    apply (pow_le_pow_iff_left₀ (by linarith [cube_ge (show 1 ≤ 2*n by omega)])
      (by linarith) (by decide : (3:ℕ) ≠ 0)).mp
    rw [mul_pow,cube_pow,cube_pow,Nat.cast_mul,Nat.cast_ofNat]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := mul_le_mul hx (pow_le_pow_left₀ (by linarith [ell_ge (show 1 ≤ 2*n by omega)]) he 7)
    (by have := ell_ge (show 1 ≤ 2*n by omega); positivity) (by linarith)
  unfold scale
  linarith only [h]

lemma scale_step (hn : 3 ≤ n) (hm : 1 ≤ m) (h : 2*m ≤ n+1) :
    scale m ≤ 9/10 * scale n := by
  have he : ell m ≤ ell n := by
    unfold ell
    exact log_le_log (by positivity) (by gcongr; omega)
  have hh : 2*(m:ℝ) ≤ n+1 := by exact_mod_cast h
  have ht : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hx : cube m ≤ 9/10 * cube n := by
    have hc := cube_ge (show 1 ≤ n by omega)
    apply (pow_le_pow_iff_left₀ (by linarith [cube_ge hm]) (by linarith)
      (by decide : (3:ℕ) ≠ 0)).mp
    rw [mul_pow,cube_pow,cube_pow]
    linarith
  rw [scale,scale,← mul_assoc]
  have hl : 0 ≤ ell m := by linarith [ell_ge hm]
  exact mul_le_mul hx (pow_le_pow_left₀ hl he _) (by positivity)
    ((show 0 ≤ cube m by linarith [cube_ge hm]).trans hx)

lemma temp_bound (hn : 10^6 ≤ n) : 1 ≤ temp n ∧ temp n ≤ n := by
  have hn' : (10:ℝ)^6 ≤ n := by exact_mod_cast hn
  have hc := cube_ge (show 1 ≤ n by omega)
  have ht : 0 < 1000 * cube n := by linarith
  unfold temp
  refine ⟨(le_div_iff₀ ht).mpr ?_,(div_le_iff₀ ht).mpr ?_⟩
  · apply (pow_le_pow_iff_left₀ (by linarith) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
    rw [one_mul,mul_pow,cube_pow]
    have h₂ := pow_le_pow_left₀ (by norm_num) hn' 2
    nlinarith [mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ n)]
  · exact le_mul_of_one_le_right (by positivity) (by linarith)

lemma charge_bound (hn : 1 ≤ n) (hC : 0 ≤ C) :
    charge C n ≤ (64000*C)*scale n := by
  have h := cube_ge hn
  have hp : (0:ℝ) < n := by positivity
  have he : C * (n:ℝ) / temp n = 1000*C*cube n := by
    unfold temp
    rw [div_div_eq_mul_div]
    field_simp
  rw [charge,he,scale]
  have hc : 0 ≤ C * cube n := mul_nonneg hC (by linarith)
  linarith only [mul_le_mul_of_nonneg_left (ell_bound hn) hc]

end LogRank.SongZhang.Bridge
