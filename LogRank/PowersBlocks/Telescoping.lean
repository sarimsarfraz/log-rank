module
public import LogRank.PowersBlocks.Parameters
public import LogRank.PowersEntropy.Resolution

/-!
# Finding a short interval with small entropy loss

Only nonnegativity and an upper bound at one copy enter this step.
The length of the interval may depend on the ensemble.
-/
@[expose] public section
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

variable {u : ℕ}

theorem find_power (F : ℕ → ℝ) (hn : ∀ k, 0 ≤ F k) (hb : F 1 ≤ d*U)
    (hU : 0 < U) (hd : 0 < d) (hu : 2 ≤ u) (hl : log (u:ℝ) ≤ U/8) :
    ∃ N : ℕ, 0 < N ∧ (N:ℝ) ≤ exp (U/4) ∧ F N - F (u*N) ≤ 8*d*log (u:ℝ) := by
  let t := log (u:ℝ)
  have htwo : 2 ≤ (u:ℝ) := by exact_mod_cast hu
  have ht : 0 < t := log_pos (by linarith only [htwo])
  let k := ⌊U / (4*t)⌋₊
  have hk : (k:ℝ) * (4*t) ≤ U := (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hk' : U < ((k:ℝ)+1)*(4*t) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hn' (i : ℕ) (hi : i ≤ k) : ((u^i:ℕ):ℝ) ≤ exp (U/4) := by
    have ht' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi) ht.le
    rw [Nat.cast_pow,← log_le_iff_le_exp (by positivity),log_pow]
    change (i:ℝ)*t ≤ U/4
    linarith only [hk,ht']
  by_contra! h
  have hf (i : ℕ) (hi : i ≤ k) : F (u^i) + (i:ℝ)*(8*d*t) ≤ F 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h₁ := h (u^i) (by positivity) (hn' i (by omega))
      rw [pow_succ',Nat.cast_succ]
      change 8*d*t < F (u^i) - F (u*u^i) at h₁
      linarith only [h₁,ih (by omega)]
  have he : U < (k:ℝ)*(8*t) := by
    change t ≤ U/8 at hl
    linarith only [hk',hl]
  linarith only [hn (u^k),hf k le_rfl,hb,mul_lt_mul_of_pos_left he hd]

theorem H_le (e : Ensemble X ι) (n : ℕ) :
    e.H n ≤ n * log (Fintype.card ι:ℝ) := by
  refine ((e.ρ n).H_le_log_rank.trans (log_le_log (Nat.cast_pos.mpr (e.ρ n).rank_pos)
    (Nat.cast_le.mpr (rank_le_card_height _)))).trans_eq ?_
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,log_pow]

theorem interval (e : Ensemble X ι) (h : Scale m U d) (hb : log (Fintype.card ι:ℝ) ≤ d*U)
    (hu : 2 ≤ u) (hl : log (u:ℝ) ≤ U/8) :
    ∃ N : ℕ, 0 < N ∧ (N:ℝ) ≤ exp (U/4) ∧
      u * e.H N - e.H (u*N) ≤ N * (8*u*d*log (u:ℝ)) := by
  let F (n : ℕ) := e.H n / n
  have hn (n) : 0 ≤ F n := div_nonneg (e.ρ n).H_nonneg (Nat.cast_nonneg _)
  have h₁ : F 1 ≤ d*U := by simpa [F] using (H_le e 1).trans (by simpa using hb : _)
  obtain ⟨N,hN,hs,hf⟩ := find_power F hn h₁ h.pos h.dpos hu hl
  refine ⟨N,hN,hs,?_⟩
  unfold F at hf
  rw [Nat.cast_mul,← mul_div_mul_left _ _ (show (u:ℝ) ≠ 0 by positivity),← sub_div] at hf
  exact ((div_le_iff₀ (by positivity)).mp hf).trans_eq (by ring)

end LogRank.PowersBlocks
