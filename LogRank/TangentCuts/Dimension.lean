module
public import LogRank.TangentCuts.Rooms

/-!
# Dimension and parameter checks for every power cut
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut.Frame
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open TangentStates (exponent rate)
open scoped Classical Matrix Kronecker ComplexOrder

variable (a : Frame)

lemma d_pow (n : ℕ) : a.d^n ≤ a.k^(a.r*n) := by
  rw [rpow_mul_natCast a.k0.le]
  exact pow_le_pow_left₀ a.d0.le a.dim _

lemma both : a.d*a.d^a.j ≤ a.k^(1/16*a.D) := by
  rw [← pow_succ']
  refine (a.d_pow _).trans (rpow_le_rpow_of_exponent_le a.k1 ?_)
  simpa only [Nat.cast_add,Nat.cast_one] using a.d_order

lemma both_full : a.d*a.d^a.j ≤ a.k^a.D :=
  a.both.trans (rpow_le_rpow_of_exponent_le a.k1 (by linarith only [a.D1]))

lemma outputs : a.d^a.j ≤ a.k^a.D :=
  (le_mul_of_one_le_left (pow_nonneg a.d0.le a.j) a.hd).trans a.both_full

lemma right : a.d^a.m ≤ (a.k^(1/16:ℝ))^(a.D*a.m) := by
  rw [← rpow_mul a.k0.le,← mul_assoc]
  exact (a.d_pow _).trans (rpow_le_rpow_of_exponent_le a.k1
    (mul_le_mul_of_nonneg_right a.d_raw (Nat.cast_nonneg _)))

variable {I W : Type} [Fintype I] [Fintype W]
  (hi : (Fintype.card I:ℝ) = a.d) (hw : Fintype.card W = Fintype.card I ^ a.j)

include hi in
lemma many : ManyParams I a.j a.k a.D (1/a.X) a.L := by
  refine ⟨a.hk,a.D1,one_div_pos.mpr a.X0,
    (one_div_le_one_div_of_le zero_lt_one a.X1).trans (by norm_num),a.room_many,?_⟩
  rw [hi]
  exact a.outputs

include hi hw in
lemma low :
    LowParams (Fin a.m → I) (I × W) a.k a.P a.c a.rows a.δ a.X a.D a.Lr a.m := by
  refine ⟨a.room_reg,a.large,a.hm,?_,?_,a.compare,a.lower,a.X_budget,
    a.error,a.threshold,a.P0,a.δ0,a.front.le,a.row_nn⟩
  · rw [Fintype.card_prod,hw,Nat.cast_mul,Nat.cast_pow,hi,← rpow_mul a.k0.le]
    exact a.both
  · rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,hi]
    exact a.right

include hi hw in
lemma pencil :
    PencilParams I W a.d a.k a.t a.D (a.X^10) a.L := by
  refine ⟨a.hk,a.D1,?_,a.room_pencil,?_,?_,?_,a.scale,a.d0.le⟩
  · exact (by linarith only [a.X_big] : 4 ≤ a.X).trans (le_self_pow₀ a.X1 (by decide))
  · rw [hi]
    exact (le_mul_of_one_le_right a.d0.le (one_le_pow₀ a.hd)).trans a.both_full
  · rw [Fintype.card_prod,hw,Nat.cast_mul,Nat.cast_pow,hi]
    exact a.both_full
  · rw [hw,Nat.cast_pow,hi]
    exact a.outputs

end LogRank.TangentArity.Cut.Frame

