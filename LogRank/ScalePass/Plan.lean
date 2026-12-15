module
public import LogRank.ScalePass.Levels

/-! Common parameters for a pass, including the input and the likelihood rates. -/
@[expose] public section
noncomputable section
namespace LogRank.ScalePass
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers

variable {s : Stage} {A U W δ a b x y u v : ℝ} {n m i j k p q : ℕ}

def gap (m : ℕ) : ℝ := base / (m+1:ℝ)
def rate (m n k : ℕ) : ℝ := 1/8 + 20 * gap m * (n+k:ℝ)
def cost (s : Stage) (m n k : ℕ) : ℝ := s.K^(rate m n k + 3*gap m)
def cap (m : ℕ) := 100*(m+arity (m+m)+2)^3
def degree (s : Stage) := s.L+s.J+10

lemma gap_pos (m : ℕ) : 0 < gap m := by unfold gap base; positivity

lemma pay (m : ℕ) : gap m * (m+1:ℝ) = base :=
  div_mul_cancel₀ _ (by positivity)

lemma gap_le (m : ℕ) : gap m ≤ 1/1000 := by
  have h := le_mul_of_one_le_right (gap_pos m).le
    (show 1 ≤ (m+1:ℝ) from le_add_of_nonneg_left (by positivity))
  rw [pay] at h
  exact h.trans (by norm_num [base])

lemma rate_ge (m n k : ℕ) : 1/10 ≤ rate m n k := by
  have := gap_pos m
  unfold rate
  linarith only [show 0 ≤ 20 * gap m * (n+k:ℝ) by positivity]

lemma rate_le (hn : n ≤ m) (hk : k ≤ n) : rate m n k ≤ 1/5 := by
  have hu : (n:ℝ) + k ≤ 2*(m+1:ℝ) := by
    exact_mod_cast (show n+k ≤ 2*(m+1) by omega)
  have ht := mul_le_mul_of_nonneg_left hu (gap_pos m).le
  have hp := pay m
  unfold base at hp
  unfold rate
  linarith only [hp,ht]

lemma cost_le (s : Stage) (hn : n ≤ m) : cost s m n n ≤ s.K^(1/4:ℝ) :=
  power_up _ (by linarith only [rate_le hn le_rfl,gap_le m])

lemma shift (m n : ℕ) (hk : 0 < k) : rate m n (k-1) = rate m n k - 20*gap m := by
  unfold rate
  rw [Nat.cast_sub hk,Nat.cast_one]
  ring

lemma budget (hn : n ≤ m) : 100*(m+arity (n+m)+2)^3 ≤ cap m := by
  unfold cap arity
  gcongr

lemma half_le (hn : 9 ≤ n) : halfSize n ≤ n := by unfold halfSize; omega
lemma half_ge (hn : 21 ≤ n) : 9 ≤ halfSize n := by unfold halfSize; omega

/-- These data remain fixed throughout the recursion. -/
structure Shape (s : Stage) (m : ℕ) (A : ℝ) : Prop where
  big : 10000 ≤ A
  slots : (cap m:ℝ) ≤ A
  gap_inv : 1/gap m ≤ A
  alpha : 1/s.α ≤ A
  main : s.C ≤ A
  dim : s.D = A^3
  xi : s.ξ = 1/A^100

/-- One entry to the recursion. The threshold pays for the current pass. -/
structure Plan (s : Stage) (m : ℕ) (A : ℝ) (n : ℕ) (U W δ : ℝ) :
    Prop extends Shape s m A where
  hn : 9 ≤ n
  hm : n ≤ m
  one : 1 ≤ U
  hw : 2 ≤ W
  hd : 0 < δ
  width : Major W U
  error : Major δ⁻¹ U
  clock : (level A U 300)^(degree s) ≤ log s.K

namespace Plan
variable (h : Plan s m A n U W δ)
include h

lemma lad : Ladder A U := ⟨h.big,h.one⟩

lemma count : (↑(100*(m+arity (n+m)+2)^3:ℕ):ℝ) ≤ A :=
  (Nat.cast_le.mpr (budget h.hm)).trans h.slots

lemma size : 100*(m+(arity (n+m):ℝ)+2) ≤ A := by
  have hh := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) (m+arity (n+m)+2)
  have hv := (Nat.cast_le (α := ℝ) |>.mpr (Nat.mul_le_mul_left 100 hh)).trans h.count
  push_cast at hv
  exact hv

lemma bound_m : (m:ℝ)+10 ≤ A := by
  linarith only [h.size,Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) (arity (n+m))]

lemma bound_n : (n:ℝ)+10 ≤ A := by
  linarith only [h.bound_m,Nat.cast_le (α := ℝ) |>.mpr h.hm]

lemma bound_p : (arity (n+m):ℝ)+10 ≤ A := by
  linarith only [h.size,Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) (arity (n+m))]

end Plan

end LogRank.ScalePass
