module
public import LogRank.ScalePass.Steps

/-! Paying for changes of law inside and between passes. -/
@[expose] public section
noncomputable section
namespace LogRank.ScalePass
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers

variable {s : Stage} {A U W δ a b x y u v : ℝ} {n m i j k p q : ℕ}

namespace Plan
variable (h : Plan s m A n U W δ)
include h

lemma merge {r : ℝ} (hr : gap m ≤ a-r) (hx : x ≤ s.K^r) (hy : y ≤ s.K^r) :
    x+y ≤ s.K^a := by
  refine ScaleNumbers.join s.hk' ?_ hx hy
  have hh := mul_le_mul_of_nonneg_left hr (log_nonneg s.hk')
  linarith only [h.gap_cost,h.lad.ge 242,hh]

omit h in
lemma later (s : Stage) (m : ℕ) (hk : halfSize n < k) : cost s m n (k-1) ≤ s.K^(rate m n k - 10*gap m) := by
  apply power_up
  rw [shift m n (by omega : 0 < k)]
  linarith only [gap_pos m]

lemma step_cost (hk : halfSize n < k) :
    s.K^(rate m n k + 2*gap m)+cost s m n (k-1) ≤ cost s m n k := by
  apply h.merge (r := rate m n k + 2*gap m) (by linarith) le_rfl
  exact (later s m hk).trans (power_up s (by linarith only [gap_pos m]))

lemma end_cost (hn' : 21 ≤ n) :
    s.K^(rate m n (halfSize n)+gap m)+log 2+cost s m (halfSize n) (halfSize n) ≤
      cost s m n (halfSize n) := by
  let r := rate m n (halfSize n)
  have hr : 1/10 ≤ r := rate_ge _ _ _
  have hg := gap_pos m
  have h₁ : s.K^(r+gap m)+log 2 ≤ s.K^(r+2*gap m) :=
    h.merge (r := r+gap m) (by linarith) le_rfl
      ((Major.two.log_le zero_lt_two).trans (one_le_rpow s.hk' (by linarith)))
  refine h.merge (r := r+2*gap m) (by dsimp [r]; linarith) h₁ (power_up s ?_)
  have hh : (halfSize n:ℝ)+1 ≤ n := by
    exact_mod_cast (show halfSize n + 1 ≤ n by unfold halfSize; omega)
  have ht := mul_le_mul_of_nonneg_left hh hg.le
  unfold r rate
  linarith only [ht,hg]

omit h in
lemma small_cost (s : Stage) (m n : ℕ) : s.K^((1:ℝ)/8+gap m) ≤ cost s m n n := by
  apply power_up
  unfold rate
  have := gap_pos m
  linarith only [this,show 0 ≤ 20*gap m*(n+n:ℝ) by positivity]

end Plan

end LogRank.ScalePass
