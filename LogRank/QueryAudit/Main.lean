module
public import LogRank.QueryAudit.Statements
public import LogRank.Subpower
public import LogRank.Inverse
public import LogRank.Lift
public import LogRank.LiftingRecursion
public import LogRank.TwoThirds.Abelian

/-! The three minimum-cost statements and the explicit two-thirds estimates. -/
@[expose] public section
noncomputable section
namespace LogRank.QueryAudit
open Finset
open scoped Classical ComplexConjugate

theorem xor : Xor := xor_iff.mp (xor_of_inverse inverse_theorem)

theorem abelian : Abelian := abelian_iff.mp (abelian_of_inverse inverse_theorem)

theorem lifting : Lift := lift_iff.mp (lifting_of_step lift_step)

theorem xor_explicit (n : ℕ) (f : Cube n → ℝ) (h : ∀ x, f x = -1 ∨ f x = 1) :
    (PDT f : ℝ) ≤ twoThirdsCost (walshCount f) := by
  obtain ⟨k,hk,hb⟩ := xor_two_thirds n (encode f)
  rw [walsh_eq_spectrum h,← spectrum_eq h]
  exact (Nat.cast_le.mpr (parity_optimal.mp hk)).trans hb

theorem abelian_explicit (G : Type) [AddCommGroup G] [Fintype G]
    (f : G → ℝ) (h : ∀ x, f x = -1 ∨ f x = 1) :
    (CDT f : ℝ) ≤ twoThirdsCost (spectrum f) ∧
      (comm f : ℝ) ≤ 2 * twoThirdsCost (Matrix.of fun x y => f (x+y)).rank := by
  obtain ⟨k,hk,hb,_,_⟩ := abelian_two_thirds G (encode f)
  rw [spectrum_eq h] at hb
  have hc : (CDT f : ℝ) ≤ twoThirdsCost (spectrum f) :=
    (Nat.cast_le.mpr (char_optimal.mp hk)).trans hb
  refine ⟨hc,(Nat.cast_le.mpr (comm_le f)).trans ?_⟩
  rw [Nat.cast_mul,Nat.cast_two,literal_rank h]
  exact mul_le_mul_of_nonneg_left hc (by norm_num)

end LogRank.QueryAudit
