module
public import LogRank.InverseProduct.Estimate
public import LogRank.ChartSpec

/-! Transfer of the two-thirds estimate to and from inverse semigroups. -/
@[expose] public section
noncomputable section
namespace LogRank.InverseProduct
open Finset
open scoped Classical Pointwise

variable {S : Type} [Semigroup S] [StarMul S] [IsInverse S] [Fintype S]


open Real MixedAnd

def LocalStretched (S : Type) [Semigroup S] [StarMul S] [IsInverse S] [Fintype S]
    (A : ℝ) : Prop :=
  ∀ (e : Idem S) (φ : MaxGroup e × MaxGroup e → Bool),
    ∃ k : ℕ, Protocol (fun x y => φ (x*y)) k ∧
      (k:ℝ) ≤ exp (A * log (2*((productMatrix φ).rank:ℝ))^(2/3:ℝ))

theorem stretched_local (hr : Reduction) {A : ℝ} (ha : 1 ≤ A) (h : LocalStretched S A)
    (f : S → Bool) :
    ∃ k : ℕ, Protocol (fun x y => f (x*y)) k ∧
      (k:ℝ) ≤ exp (3000*A*scale (table f).rank) := by
  let r := (table f).rank
  let C := ⌊exp (4*A*scale r)⌋₊
  have hb : GroupBudget S ((r+2)^3) C := by
    intro e φ hφ
    obtain ⟨k,hk,hk'⟩ := h e φ
    apply hk.mono
    apply Nat.le_floor
    apply hk'.trans
    apply exp_le_exp.mpr
    have he := mul_le_mul_of_nonneg_left (cube_scale (Products.rank_pos φ) hφ)
      (by linarith : 0 ≤ A)
    exact he.trans_eq (by ring)
  exact ⟨_,hr S f C hb,absorb ha (Nat.floor_le (by positivity))⟩

theorem stretched_of_group (hr : Reduction) (hg : FiniteGroupTwoThirds) : Stretched := by
  obtain ⟨A,hA,h⟩ := hg
  refine ⟨3000*A,by linarith,?_⟩
  intro S _ _ _ _ f
  exact stretched_local hr hA (fun _ φ => h _ φ) f

lemma group_scale {r : ℕ} (hr : 0 < r) :
    scale r ≤ 2 * log (2*(r:ℝ))^(2/3:ℝ) := by
  have hp : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have h₁ : (2:ℝ)+r ≤ (2*(r:ℝ))^2 := by nlinarith
  have h₂ := log_le_log (by positivity) h₁
  rw [log_pow,Nat.cast_ofNat] at h₂
  have h₃ := (show (0:ℝ) ≤ 1/2 by norm_num).trans (log_lower r)
  have h₄ := rpow_le_rpow h₃ h₂ (show (0:ℝ) ≤ 2/3 by norm_num)
  have h₅ : 0 ≤ log (2*(r:ℝ)) := log_nonneg (by linarith)
  rw [mul_rpow (by norm_num) h₅] at h₄
  exact h₄.trans (mul_le_mul_of_nonneg_right
    (rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity))

theorem group_of_stretched (h : Stretched) : FiniteGroupTwoThirds := by
  obtain ⟨A,hA,h⟩ := h
  refine ⟨2*A+1,by linarith,?_⟩
  intro G _ _ f
  let _ : StarMul G := {
    star := Inv.inv
    star_involutive := inv_inv
    star_mul := mul_inv_rev }
  let _ : IsInverse G := {
    regular := by intro x; change x*x⁻¹*x = x; simp
    fixed := by intro x hx; change x⁻¹ = x; rw [mul_eq_left.mp hx,inv_one]
    commute := by intro x y hx _; rw [mul_eq_left.mp hx,one_mul,mul_one] }
  obtain ⟨k,hk,hc⟩ := h G f
  refine ⟨k,hk,hc.trans (exp_le_exp.mpr ?_)⟩
  have he := mul_le_mul_of_nonneg_left (group_scale (Products.rank_pos f)) hA.le
  have hp := (show (0:ℝ) ≤ 1/2 by norm_num).trans (scale_lower (productMatrix f).rank)
  change A * scale (productMatrix f).rank ≤ _
  linarith only [he, hp, group_scale (Products.rank_pos f)]

theorem stretched_equivalence (hm : Mixed) : Stretched ↔ FiniteGroupTwoThirds :=
  ⟨group_of_stretched,stretched_of_group (reduction hm)⟩

end LogRank.InverseProduct
