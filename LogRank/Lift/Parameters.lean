module

public import LogRank.Lift.Almost

/-!
# Parameters for one Walsh projection step

Take the trace half-degree to be a power of two, bounded by a constant
times `log(2r)`. The sample size is at most a constant times `log(2r)^3`.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace LogRank.Lift

theorem pow_clog_upper {r : ℕ} (hr : 0 < r) : 2 ^ Nat.clog 2 r ≤ 2 * r := by
  by_cases h : 1 < r
  · have hp := Nat.pow_pred_clog_lt_self 2 h
    calc
      _ = 2 ^ ((Nat.clog 2 r).pred + 1) := by
        rw [Nat.add_one, Nat.succ_pred_eq_of_pos (Nat.clog_pos (b := 2) (by decide) h)]
      _ ≤ _ := by rw [pow_succ']; omega
  · have he : r = 1 := by omega
    simp [he]

theorem half_le_log_two : 1 / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  norm_num at h
  linarith

theorem dyadic_degree {r : ℕ} (hr : 0 < r) :
    ∃ j p : ℕ, p = 2 ^ j ∧ 16 * (r : ℝ) ≤ 2 ^ p ∧ (p : ℝ) ≤ 20 * Real.log (2 * r) := by
  let m := Nat.clog 2 (16 * r)
  have hm : 0 < m := Nat.clog_pos (by decide) (by omega)
  let j := Nat.clog 2 m
  have h0 : m ≤ 2 ^ j := Nat.le_pow_clog (by decide) m
  have h1 : 16 * r ≤ 2 ^ (2^j) :=
    (Nat.le_pow_clog (by decide) (16*r)).trans (Nat.pow_le_pow_right (by decide) h0)
  refine ⟨j, 2^j, rfl, by exact_mod_cast h1, ?_⟩
  have h2 : (2 : ℝ)^m ≤ 2^4 * (2 * (r : ℝ)) := by
    have hn := pow_clog_upper (r := 16*r) (by positivity)
    have hn' : 2 ^ m ≤ 2^4 * (2*r) := by unfold m; omega
    exact_mod_cast hn'
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at h3
  have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
  have h4 : Real.log 2 ≤ Real.log (2*r) := Real.log_le_log (by norm_num) (by linarith)
  have h5 : ((2 ^ j : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast pow_clog_upper hm
  have h6 := mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α := ℝ) m)
  norm_num at h3
  linarith

/-- Fixed integer factor in the number of samples. -/
def sampleFactor : ℕ := ⌈8192 * Real.exp 1⌉₊

theorem sampleFactor_pos : 0 < sampleFactor := Nat.ceil_pos.mpr (by positivity)

def stepConstant : ℝ := 24 * sampleFactor * 20 ^ 3

theorem stepConstant_ge_one : 1 ≤ stepConstant := by
  have h : 1 ≤ (sampleFactor : ℝ) := Nat.one_le_cast.mpr sampleFactor_pos
  unfold stepConstant
  linarith

theorem log_density_cost {N u d : ℕ} (hn : 0 < N) (hu : 0 < u)
    (h : N ≤ u * 2 ^ d) : Real.log (N / (u : ℝ)) ≤ d := by
  have h1 : (N : ℝ) / u ≤ 2 ^ d := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact_mod_cast h
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  exact h2.trans (mul_le_of_le_one_right (by positivity) (by linarith))

theorem cost_bound {r d p k : ℕ} {ρ : ℝ}
    (hp : (p : ℝ) ≤ 20 * Real.log (2 * r)) (hk : k = sampleFactor * p ^ 3)
    (hk0 : 0 < k) (hρ : ρ ≤ d) :
    24 * (Real.log 2 + k * ρ) ≤ stepConstant * (d + 1 : ℝ) * Real.log (2 * r)^3 := by
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have h3 : Real.log 2 ≤ k := by
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk0
    linarith
  have h4 : (k : ℝ) ≤ sampleFactor * (20 * Real.log (2 * r))^3 := by
    rw [hk, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 3) (by positivity)
  calc
    _ ≤ 24 * ((k : ℝ) + k * d) := by gcongr
    _ = 24 * (k : ℝ) * (d + 1 : ℝ) := by ring
    _ ≤ 24 * (sampleFactor * (20 * Real.log (2 * r))^3) * (d + 1 : ℝ) := by gcongr
    _ = _ := by unfold stepConstant; ring

/-- A dense restriction has an inexpensive quotient with at most
`rank + r/8` occupied classes. -/
theorem dense_walsh_projection {G ι : Type} [AddCommGroup G] [Fintype G] [Fintype ι]
    (hG : ∀ x : G, x+x=0) (a : ι → AddChar G ℂ) (X : Finset G) [Nonempty X]
    {d : ℕ} (hX : Fintype.card G ≤ X.card * 2 ^ d) (hr : 0 < Fintype.card ι) :
    ∃ B : Finset (AddChar G ℂ),
      (B.card : ℝ) ≤ stepConstant * (d + 1 : ℝ) * Real.log (2 * Fintype.card ι)^3 ∧
      ((univ.image (fun i ↦ QuotientAddGroup.mk'
          (AddSubgroup.closure (B : Set (AddChar G ℂ))) (a i))).card : ℝ) ≤
        (walsh a X).rank + Fintype.card ι / (8 : ℝ) := by
  obtain ⟨j, p, hp, hrp, hup⟩ := dyadic_degree hr
  let k := sampleFactor * p^3
  have hpk : p ≤ k := (Nat.le_self_pow (by decide : 3 ≠ 0) p).trans
    (Nat.le_mul_of_pos_left _ sampleFactor_pos)
  have hk : 8192 * Real.exp 1 * (p : ℝ) ^ 3 ≤ k := by
    rw [show k = sampleFactor * p^3 from rfl, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  obtain ⟨B, hb, hq⟩ := projection_step hG a X j hp hrp hpk hk
  have hX0 : 0 < X.card := by simpa using (Fintype.card_pos (α := X))
  have hk0 : 0 < k := lt_of_lt_of_le (by rw [hp]; positivity) hpk
  exact ⟨B, hb.trans (cost_bound hup rfl hk0 (log_density_cost Fintype.card_pos hX0 hX)), hq⟩

end LogRank.Lift
