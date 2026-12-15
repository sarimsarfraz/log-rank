module

public import LogRank.GroupFourier.Rank

/-!
# Two-sided translates detect every active matrix entry

An explicit diagonal test works with an arbitrary group element inserted
between the two inputs. As a result, any linear relation among the sign
slices holds for every matrix entry of every active representation.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Matrix Classical
open Finset
namespace LogRank.GroupEntropy.Table

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)


lemma shifted_test (f : G → ℂ) (a : A) (i j l m : Fin (P.dim a)) (s : G) :
    (∑ y, (∑ x, conj ((P.rep a).mat x i l) * f (x * (s * y))) *
      conj ((P.rep a).mat y m j)) =
      (P.rep a).mat s l m * (P.raw f a i j * (Fintype.card G / (P.dim a : ℂ))) := by
  have h (y : G) :
      (∑ x, conj ((P.rep a).mat x i l) * f (x * (s * y))) =
      ∑ k, (P.rep a).mat s l k * (∑ x, conj ((P.rep a).mat x i k) * f (x * y)) := by
    simp_rw [P.translated_raw, map_mul, Matrix.mul_apply, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun t _ => by ring
  simp_rw [h, sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc, ← mul_sum]
  simp only [P.diagonal_test, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]

theorem transfer_relation {T : Type} [Fintype T] (f : G → ℂ) (a : A)
    (ha : a ∈ P.active f) (p : T → G) (w : T → ℂ)
    (hw : ∀ x y, ∑ t, w t * f (x * (p t * y)) = 0) :
    (∑ t, w t • (P.rep a).mat (p t)) = 0 := by
  obtain ⟨i,j,hij⟩ := P.active_raw ha
  have hn := mul_ne_zero hij (div_ne_zero (Nat.cast_ne_zero.mpr
    (Fintype.card_ne_zero (α := G))) (P.dim_ne a))
  ext l m
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
  apply mul_right_cancel₀ hn
  rw [zero_mul, sum_mul]
  simp_rw [mul_assoc (w _), ← P.shifted_test f a i j l m]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun y _ => ?_
  simp_rw [← mul_assoc (w _) _ (conj ((P.rep a).mat y m j)), ← sum_mul]
  refine mul_eq_zero_of_left ?_ _
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun x _ => ?_
  simp_rw [mul_left_comm (w _) (conj _), ← mul_sum, hw, mul_zero]

end LogRank.GroupEntropy.Table
