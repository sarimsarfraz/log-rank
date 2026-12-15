module
public import LogRank.InverseProduct.Reduction

/-! The exact cube cutoff for any injective real encoding of the two Boolean values. -/
@[expose] public section
noncomputable section
namespace LogRank.InverseProduct
open Finset
open scoped Classical Pointwise


open MixedAnd

theorem recode_le {S : Type} [Semigroup S] [Fintype S] {v : Bool → ℝ}
    (hv : Function.Injective v) (a : Bool → ℝ) (f : S → Bool) :
    (encoded a f).rank ≤ (encoded v f).rank + 1 := by
  let p := (a true - a false) / (v true - v false)
  let q := a false - p * v false
  have he (b : Bool) : a b = p * v b + q := by
    cases b
    · dsimp only [q]
      ring
    have hp : p * (v true - v false) = a true - a false :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr (hv.ne (by decide)))
    dsimp only [q]
    linarith only [hp]
  obtain ⟨z,w,hw⟩ := encoded_expansion v f
  apply Products.Separated.rank_le
  refine Products.separated_of (ι := Fin (encoded v f).rank ⊕ Unit) (by simp)
    (fun x => Sum.elim (fun i => p * w x i) (fun _ => q))
    (fun y => Sum.elim (fun i => v (f (z i * y))) (fun _ => 1)) ?_
  intro x y
  rw [encoded,Matrix.of_apply,he,hw,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,
    Fintype.sum_unique,mul_one,mul_sum,mul_assoc]

theorem encoded_points (hp : PointReduction) {a : Bool → ℝ} (ha : Function.Injective a)
    {S : Type} [Semigroup S] [StarMul S] [IsInverse S] [Fintype S]
    (f : S → Bool) {C : ℕ} (h : PointBudget f C) :
    Protocol (fun x y => f (x*y)) (10^81 * (C+1) * (Nat.clog 2 (5+(encoded a f).rank))^25) := by
  apply (hp S f C h).mono
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  apply Nat.clog_mono_right
  have he : (table f).rank ≤ (encoded a f).rank + 1 := recode_le ha sign f
  omega

theorem encoded_of_point (hp : PointReduction) : EncodedReduction := by
  intro a ha S _ _ _ _ f C r h
  exact encoded_points hp ha f (point_of_encoded a f h)

theorem encoded_reduction (hm : Mixed) : EncodedReduction :=
  encoded_of_point (point_reduction hm)

end LogRank.InverseProduct
