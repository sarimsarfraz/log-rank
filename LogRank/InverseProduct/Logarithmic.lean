module
public import LogRank.InverseProduct.Reduction

/-! The uniform polylogarithmic problems on group and inverse semigroup products are equivalent. -/
@[expose] public section
noncomputable section
namespace LogRank.InverseProduct
open Finset
open scoped Classical Pointwise


open MixedAnd

lemma cube_bits {s r : ℕ} (h : s ≤ (r+2)^3) : bits s ≤ 4 * bits r := by
  apply Nat.clog_le_of_le_pow
  have hr : 2 + r ≤ 2^(bits r) := Nat.le_pow_clog (by decide) _
  have he : 2 + s ≤ (2+r)^4 := by
    rw [add_comm r] at h
    nlinarith [show 0 ≤ r^4 by omega]
  rw [mul_comm 4,pow_mul]
  exact he.trans (Nat.pow_le_pow_left hr _)

lemma extension_bits (r : ℕ) : Nat.clog 2 (4+r) ≤ 2 * bits r := by
  apply Nat.clog_le_of_le_pow
  rw [mul_comm 2,pow_mul]
  exact (show 4+r ≤ (2+r)^2 by nlinarith).trans
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (2+r)) 2)

theorem polylog_of_group (hr : Reduction) (hg : GroupPolylog) : InversePolylog := by
  obtain ⟨B,k,h⟩ := hg
  refine ⟨10^81 * (B*4^k+1) * 2^25, k+25, ?_⟩
  intro S _ _ _ _ f
  let r := (table f).rank
  let C := B * (4*bits r)^k
  have hb : GroupBudget S ((r+2)^3) C := by
    intro e φ hφ
    exact (h _ φ).mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (cube_bits hφ) k))
  apply (hr S f C hb).mono
  have h₁ : C + 1 ≤ (B*4^k+1)*(bits r)^k := by
    rw [add_mul,one_mul,mul_assoc,← mul_pow]
    exact Nat.add_le_add_left (Nat.one_le_pow k _ (bit_pos r)) C
  calc
    _ ≤ 10^81 * ((B*4^k+1)*(bits r)^k) * (2 * bits r)^25 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h₁) (Nat.pow_le_pow_left (extension_bits r) _)
    _ = 10^81 * (B*4^k+1) * 2^25 * (bits r)^(k+25) := by rw [pow_add];ring

theorem group_of_polylog (h : InversePolylog) : GroupPolylog := by
  obtain ⟨B,k,h⟩ := h
  refine ⟨B,k,?_⟩
  intro G _ _ f
  let _ : StarMul G := {
    star := Inv.inv
    star_involutive := inv_inv
    star_mul := mul_inv_rev }
  let _ : IsInverse G := {
    regular := by intro x; change x*x⁻¹*x = x; simp
    fixed := by intro x hx; change x⁻¹ = x; rw [mul_eq_left.mp hx,inv_one]
    commute := by intro x y hx _; rw [mul_eq_left.mp hx,one_mul,mul_one] }
  exact h G f

theorem polylog_equivalence (hm : Mixed) : InversePolylog ↔ GroupPolylog :=
  ⟨group_of_polylog,polylog_of_group (reduction hm)⟩

end LogRank.InverseProduct

