module
public import LogRank.ScalePass.Reserves

/-! Slope growth over a full pass and the four parameters of each tier. -/
@[expose] public section
noncomputable section
namespace LogRank.ScalePass
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers

variable {s : Stage} {A U W δ a b x y u v : ℝ} {n m i j k p q : ℕ}

def slope (n i : ℕ) (x : ℝ) := 200*x*(i+1:ℝ)*(1+3/(n:ℝ))^i

lemma slope_nn (n i : ℕ) (hx : 0 ≤ x) : 0 ≤ slope n i x := by
  unfold slope
  positivity

lemma slope_succ (n i : ℕ) (hx : 0 ≤ x) :
    slope n i x * (1+3/(n:ℝ)) + 100*x ≤ slope n (i+1) x := by
  have h₁ := one_le_pow₀ (show (1:ℝ) ≤ 1+3/(n:ℝ) from
    le_add_of_nonneg_right (by positivity)) (n := i+1)
  have h₂ := le_mul_of_one_le_right hx h₁
  unfold slope
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  rw [pow_succ] at h₂
  linarith only [h₂,hx]

lemma exp_three : exp 3 ≤ 64 := by
  have h : exp (1/2) ≤ 2 := by
    have hh := add_one_le_exp (-(1/2))
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at hh
    linarith only [hh]
  have ht := pow_le_pow_left₀ (exp_pos _).le h 6
  rw [← exp_nat_mul] at ht
  norm_num at ht
  exact ht

lemma slope_factor (hn : 9 ≤ n) (hi : i ≤ n) :
    (1+3/(n:ℝ))^i ≤ 64 := by
  have hh : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he : 1+3/(n:ℝ) ≤ exp (3/n) := by rw [add_comm]; exact add_one_le_exp _
  apply (pow_le_pow_left₀ (by positivity) he i).trans
  rw [← exp_nat_mul]
  refine (exp_le_exp.mpr ?_).trans exp_three
  rw [← mul_div_assoc,div_le_iff₀ hh]
  linarith only [Nat.cast_le (α := ℝ) |>.mpr hi]

namespace Plan
variable (h : Plan s m A n U W δ)
include h

lemma slope_bound (hi : i ≤ n) : slope n i (level A U 202) ≤ level A U 205 := by
  have hx := h.lad.pos 202
  have hc : (i:ℝ)+1 ≤ A := by linarith only [Nat.cast_le (α := ℝ) |>.mpr hi,h.bound_n]
  have ht := h.lad.amp hc (by positivity) (le_refl (level A U 202))
  have hh := mul_le_mul_of_nonneg_left (slope_factor h.hn hi)
    (by positivity : 0 ≤ 200*level A U 202*(i+1:ℝ))
  unfold slope
  linarith only [hh,ht,h.lad.factor 203,h.lad.factor 204,h.lad.pos 203]

def tier (h : Plan s m A n U W δ) (k : ℕ) : Tier where
  B := exp ((((n-k:ℕ):ℝ)+1)*A^6)
  P := exp ((50*((n-k:ℕ):ℝ)+1)*level A U 200)
  S := exp (slope n (n-k) (level A U 202))
  W := exp (4*U + 30*level A U 202*((n-k:ℕ):ℝ))
  hB := one_le_exp_iff.mpr (by have := h.lad.ap; positivity)
  hP := one_le_exp_iff.mpr (by have := h.lad.pos 200; positivity)
  hS := one_le_exp_iff.mpr (slope_nn _ _ (h.lad.pos 202).le)
  hW := one_le_exp_iff.mpr (by have := h.lad.pos 202; have := h.lad.up; positivity)

def pass (h : Plan s m A n U W δ) (hn' : 21 ≤ n) : Pass where
  s := s
  n := n
  m := m
  tier := h.tier
  cost := cost s m n
  rate := rate m n
  gap := gap m
  η := exp (-level A U 20)
  loss := exp (A^12)
  W := W
  W' := exp (level A U 250)
  δ := δ
  δ' := exp (-level A U 250)
  c' := cost s m (halfSize n) (halfSize n)
  hn := hn'
  hm := h.hm
  hw := h.hw
  hw' := (Major.two.mono (h.lad.ge 250)).le
  hδ := h.hd
  hδ' := exp_pos _
  hc' := (pow_pos' _ _).le
  hη := exp_pos _
  hη' := exp_le_one_iff.mpr (neg_nonpos.mpr (h.lad.pos _).le)
  hloss := one_le_exp_iff.mpr (by positivity)

end Plan

end LogRank.ScalePass
