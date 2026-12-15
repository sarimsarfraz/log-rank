module
public import LogRank.ScalePass.Tiers

/-! Bounds uniform over all tiers, paid before any recursive call. -/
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

lemma powers (hij : i ≤ j) : A^i ≤ A^j := pow_le_pow_right₀ h.lad.base_one hij

lemma grow (hij : i < j) : 10000*A^i ≤ A^j := by
  simpa only [level,mul_one] using (Ladder.rise (A := A) (U := 1) ⟨h.big,le_rfl⟩ hij)

lemma at_least (hi : 1 ≤ i) : 10000 ≤ A^i :=
  h.big.trans (le_self_pow₀ h.lad.base_one (by omega))

lemma ibound (k : ℕ) : ((n-k:ℕ):ℝ)+1 ≤ A := by
  linarith only [h.bound_n,Nat.cast_le (α := ℝ) |>.mpr (Nat.sub_le n k)]

lemma value (k : ℕ) : Major (h.tier k).B (A^7) := by
  refine (Major.exp_self _).mono ?_
  rw [show (7:ℕ) = 1+6 by decide,pow_add,pow_one]
  exact mul_le_mul_of_nonneg_right (h.ibound k) (by positivity)

lemma coeff (k : ℕ) : Major (h.tier k).P (level A U 202/2) := by
  refine (Major.exp_self _).mono ?_
  have hx := h.lad.pos 200
  have hh := h.lad.amp (h.ibound k) (by positivity) (le_refl (level A U 200))
  linarith only [hh,hx,h.lad.factor 201,h.lad.pos 201]

lemma tier_width (k : ℕ) : Major (h.tier k).W (level A U 204) := by
  refine (Major.exp_self _).mono ?_
  have hx := h.lad.pos 202
  have hh := h.lad.amp (h.ibound k) (by positivity) (le_refl (level A U 202))
  linarith only [hh,hx,h.lad.factor 203,h.lad.pos 203,h.lad.start 202]

lemma stack : W * W ≤ s.T :=
  h.width_bound ((h.width.mul h.width).mono (by
    linarith only [h.lad.start 241,h.lad.factor 241,h.lad.pos 241]))

lemma start_width : 4*W^2 ≤ (h.tier n).W := by
  refine ((four_major.mul (h.width.pow 2)).mono ?_).le
  simp only [Nat.sub_self,Nat.cast_zero,Nat.cast_ofNat,mul_zero,add_zero]
  linarith only [h.one]

lemma start_coeff : 4^arity (n+m) ≤ (h.tier n).P := by
  refine ((four_major.pow _).mono ?_).le
  simp only [Nat.sub_self,Nat.cast_zero,mul_zero,zero_add,one_mul]
  linarith only [h.bound_p,h.lad.base_le (show 1 ≤ 199 by decide),h.lad.factor 199,
    h.lad.pos 199]

lemma main_gain : Major s.M (2*A^5) := (Major.exp_self _).mono h.toShape.gain

lemma bound_gain : Major s.bound (3*A^5) :=
  (Major.two.mul h.main_gain).mono (by linarith only [h.at_least (show 1 ≤ 5 by decide)])

lemma a_large : A ≤ A^7 := le_self_pow₀ h.lad.base_one (by decide)
lemma degree_small : 10*(m+1:ℝ) ≤ A := by
  linarith only [h.size,Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) (arity (n+m))]

lemma word_bound (hb : Major b (A^8)) : Major (wordLoss m b) (A^12) := by
  have ha := h.at_least (show 1 ≤ 8 by decide)
  have hc : Major (10*(m+1:ℝ)) (A^8) :=
    Major.cheap (by positivity) (by linarith only [h.degree_small,h.a_large,h.powers (show 7 ≤ 8 by decide)])
  have hl := hc.mul (hb.add_same (Major.one.mono (by linarith only [ha])))
  refine ((hl.mono (b := A^9) ?_).pow (10*(m+1))).mono ?_
  · linarith only [h.grow (show 8 < 9 by decide),ha]
  push_cast
  have hh := mul_le_mul_of_nonneg_right h.degree_small
    (pow_nonneg h.lad.ap.le 9)
  exact hh.trans (by rw [← pow_succ']; exact h.powers (by decide))

end Plan

end LogRank.ScalePass
