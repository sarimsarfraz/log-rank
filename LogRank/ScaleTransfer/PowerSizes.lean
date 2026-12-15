module

public import LogRank.ScaleTransfer.Forced
public import LogRank.ScaleTransfer.Growth

/-! One simultaneous choice of degrees, with explicit polynomial bounds. -/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {T k q h : ℕ}

lemma base_const {x : ℝ} (hT : 512 ≤ (T:ℝ)) (h₀ : 0 ≤ x) (h : x ≤ 512) :
    Fits (T:ℝ) x 1 := Fits.small (by linarith) h₀ (h.trans hT)

lemma size_of_gauge (hT : 512 ≤ (T:ℝ)) (hq : (q:ℝ) ≤ T)
    (hh : log (2+(h:ℝ)) ≤ T) (hk : T^64 ≤ k) :
    GaugeSize q h ((T:ℝ)^5) (T^2) k := by
  have h2 : 2 ≤ (T:ℝ) := by linarith only [hT]
  have ht : 0 < (T:ℝ) := by linarith only [h2]
  have hut : 0 < T := by exact_mod_cast ht
  have t := Fits.self h2
  have u := Fits.one h2
  have R := t.pow 5
  have hk' : (T:ℝ)^64 ≤ k := by exact_mod_cast hk
  have h64 := base_const hT (by norm_num : (0:ℝ)≤64) (by norm_num)
  have h4 := base_const hT (by norm_num : (0:ℝ)≤4) (by norm_num)
  have h2' := base_const hT (by norm_num : (0:ℝ)≤2) (by norm_num)
  have h128 := base_const hT (by norm_num : (0:ℝ)≤128) (by norm_num)
  have hq' := Fits.small h2 (Nat.cast_nonneg (α := ℝ) q) hq
  have hrad : 2 ≤ (T:ℝ)^5 := h2'.upper (by decide)
  refine ⟨hrad,by positivity,cards_fit hT hh (by simp),T^12,T^42,((T:ℝ)^14)⁻¹,
    ?_,by positivity,?_,?_,by positivity,?_,?_⟩
  · apply absorb_two (by positivity)
    push_cast
    exact ((h2'.mul ((t.pow 42).add h2')).mul R).bound.trans
      ((pow_le_pow_right₀ (by linarith only [h2]) (by decide)).trans hk')
  · rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact ((h64.mul (R.pow 2)).mul (hq'.add u)).upper (by decide)
  · rw [inv_pow,le_inv_mul_iff₀ (by positivity)]
    push_cast
    exact (((t.pow 14).pow 2).mul (h64.mul ((u.add R).pow 2))).bound.trans
      (le_add_of_le_of_nonneg
        (pow_le_pow_right₀ (by linarith only [h2]) (by decide)) zero_le_one)
  · push_cast
    exact (h128.mul (R.pow 2)).upper (by decide)
  apply absorb_three (by positivity)
  push_cast
  exact (((h4.mul ((t.pow 2).mul (t.pow 12))).mul R).upper (by decide)).trans hk'

lemma size_of_division (hT : 512 ≤ (T:ℝ)) (hk : T^126 ≤ k) :
    DivSize ((T:ℝ)^5) (T^64) k := by
  have h2 : 2 ≤ (T:ℝ) := by linarith only [hT]
  have ht : 0 < (T:ℝ) := by linarith only [h2]
  have hut : 0 < T := by exact_mod_cast ht
  have t := Fits.self h2
  have u := Fits.one h2
  have M := t.pow 5
  have R := (M.pow 2).add u
  have hk' : (T:ℝ)^126 ≤ k := by exact_mod_cast hk
  have h64 := base_const hT (by norm_num : (0:ℝ)≤64) (by norm_num)
  have h4 := base_const hT (by norm_num : (0:ℝ)≤4) (by norm_num)
  have h2' := base_const hT (by norm_num : (0:ℝ)≤2) (by norm_num)
  have h128 := base_const hT (by norm_num : (0:ℝ)≤128) (by norm_num)
  refine ⟨T^24,T^110,?_,?_⟩
  · apply absorb_two (by positivity)
    push_cast
    exact (((h2'.mul (t.pow 110)).mul R).upper (by decide)).trans hk'
  intro n hn
  have hn' : (T:ℝ)^110 ≤ n := by exact_mod_cast hn
  have hrad : 2 ≤ ((T:ℝ)^5)^2+1 := by
    have hm := one_le_pow₀ (by linarith only [h2] : 1 ≤ (T:ℝ)) (n := 5)
    nlinarith only [hm]
  refine ⟨hrad,by positivity,by positivity,?_,?_,T^74,((T:ℝ)^24)⁻¹,?_,by positivity,?_,?_⟩
  · push_cast
    exact (h128.mul (R.pow 2)).upper (by decide)
  · rw [← pow_mul]
    apply absorb_three (by positivity)
    push_cast
    exact (((h4.mul (((t.pow 64).mul (t.pow 24)).mul h2')).mul M).upper (by decide)).trans hn'
  · apply absorb_two (by positivity)
    push_cast
    exact (((h2'.mul ((t.pow 74).add h2')).mul R).upper (by decide)).trans hn'
  · rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact (h64.mul (R.pow 2)).upper (by decide)
  rw [inv_pow,le_inv_mul_iff₀ (by positivity)]
  push_cast
  exact (((t.pow 24).pow 2).mul (h64.mul ((u.add R).pow 2))).bound.trans
    (le_add_of_le_of_nonneg
      (pow_le_pow_right₀ (by linarith only [h2]) (by decide)) zero_le_one)

end LogRank.ScaleTransfer.Coord
