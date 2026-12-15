module
public import LogRank.ScaleCuts.Grid

/-! Growth estimates for the finite cover and concentration losses. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V Z W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
  [Fintype W] [Fintype I] [Fintype J] {A : Matrix Z (U × V) ℝ}
  {u : U → ℝ} {v : V → ℝ} {C D K R a p b ε M : ℝ} {L : ℕ}

/-- A single numerical hypothesis used in several estimates. -/
structure Room (K a B : ℝ) : Prop where
  two : 2 ≤ K
  pos : 0 < a
  four : 4 ≤ B
  inv : 1/a ≤ B
  ample : B^16 ≤ log K

variable {B : ℝ}

lemma Room.log_ge (h : Room K a B) : B ≤ log K :=
  le_trans (le_self_pow₀ (by linarith [h.four]) (by decide : (16:ℕ) ≠ 0)) h.ample

lemma Room.large (h : Room K a B) : 1638400 * B^3 ≤ log K := by
  have h₁ := pow_le_pow_left₀ (by norm_num) h.four 13
  have h₂ : 1638400 ≤ B^13 := by norm_num at h₁; linarith
  apply le_trans _ h.ample
  rw [show (16:ℕ) = 13+3 from rfl,pow_add]
  exact mul_le_mul_of_nonneg_right h₂ (pow_nonneg (by linarith [h.four]) _)

lemma Room.product (h : Room K a B) : 1 ≤ a*B := by
  rw [mul_comm]
  exact (div_le_iff₀ h.pos).mp h.inv

lemma Room.exponent (h : Room K a B) : 100*B ≤ a/64 * log K := by
  have hb : 0 < B := by linarith [h.four]
  have hh := mul_le_mul_of_nonneg_left h.large h.pos.le
  have hg := mul_le_mul_of_nonneg_right h.product (sq_nonneg B)
  nlinarith only [hh,hg,h.four]

lemma Room.growth (h : Room K a B) : 100*B*log K ≤ K^(a/64) := by
  have hb : 0 < B := by linarith [h.four]
  have hk : 0 < K := by linarith [h.two]
  have hl : 0 < log K := lt_of_lt_of_le hb h.log_ge
  have hp := pow_le_pow_left₀ zero_le_one h.product 2
  have hu : 1638400 * B ≤ a^2 * log K := by
    linarith only [mul_le_mul_of_nonneg_left h.large (sq_nonneg a),
      mul_le_mul_of_nonneg_right hp hb.le]
  have ha : 0 < a := h.pos
  let t := log K * (a/64) / 2
  have he : t^2 ≤ exp t ^ 2 := pow_le_pow_left₀ (by unfold t; positivity)
    (by linarith only [add_one_le_exp t]) 2
  rw [rpow_def_of_pos hk,show log K * (a/64) = t+t by unfold t; ring,exp_add,← sq]
  apply le_trans _ he
  dsimp only [t]
  linarith only [mul_le_mul_of_nonneg_right hu hl.le]

lemma Room.high (h : Room K a B) {z : ℝ} (hz : a/64 ≤ z) :
    100*B*log K ≤ K^z :=
  h.growth.trans (rpow_le_rpow_of_exponent_le (by linarith [h.two]) hz)

lemma Room.ge (h : Room K a B) {z : ℝ} (hz : a/64 ≤ z) : 100*B ≤ K^z :=
  le_trans (le_mul_of_one_le_right (by linarith [h.four])
    (by linarith [h.log_ge,h.four])) (h.high hz)

lemma floor_exp {s : ℝ} (hs : 2 ≤ s) : exp (s-1) ≤ (⌊exp s⌋₊:ℝ) := by
  have h := Nat.lt_floor_add_one (exp s)
  have h₁ : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  rw [exp_sub,div_le_iff₀ (exp_pos _)]
  linarith only [h,hs,add_one_le_exp s,
    mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) ⌊exp s⌋₊)]

end LogRank.ScaleCuts
