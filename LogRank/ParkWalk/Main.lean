module
public import LogRank.ParkWalk.Doubling

/-! Universal contraction of additive information loss with an explicit size witness. -/
@[expose] public section
noncomputable section
namespace LogRank.Park
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Marton

variable {G : Type} [AddCommGroup G] [Fintype G]

lemma projected_loss (hb : ∀ x : G, x+x=0) (p w : Law G) {r : ℝ}
    (hr : 0 < r) (h₁ : r < 1) (n : ℕ)
    (hs : ∀ i < n, ∀ W : AddSubgroup G, hidden (p.walk (2^i)) W ≤ r*size W) :
    inter p w ≤ (149/2)*log ((2:ℝ)^n)/log (1/r)*p.H + w.H/(2:ℝ)^n := by
  have hl : 0 < log (1/r) := log_pos ((one_lt_div hr).mpr h₁)
  have h := (le_div_iff₀ hl).mpr (dyadic_loss hb p hr n hs)
  have hi := inter_walk p w (2^n)
  push_cast at hi
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^n by positivity)
  rw [log_pow]
  refine hi.trans ((add_le_add_left h _).trans_eq ?_)
  field_simp

/-- The witness depends on the input but works simultaneously for every
independent additive noise. Subgroup size and entropy are measured in nats. -/
theorem contraction (hb : ∀ x : G, x+x=0) (p : Law G) {r : ℝ}
    (hr : 0 < r) (h₁ : r < 1) (n : ℕ) :
    ∃ U : AddSubgroup G, r*size U ≤ 2*(2:ℝ)^n*p.H ∧ ∀ w : Law G,
      inter p w ≤ (149/2)*log ((2:ℝ)^n)/log (1/r)*p.H + w.H/(2:ℝ)^n + hidden w U := by
  obtain ⟨U,hu,hs⟩ := common p r n
  refine ⟨U,hu,fun w => (inter_proj U p w).trans ?_⟩
  rw [add_comm]
  refine add_le_add_left ((projected_loss (Family.binary_quotient hb U)
    (proj U p) (proj U w) hr h₁ n ?_).trans ?_) _
  · intro i hi
    rw [← proj_walk]
    exact hs i hi.le
  · have h : 0 ≤ (149/2)*log ((2:ℝ)^n)/log (1/r) := by
      rw [log_pow]
      exact div_nonneg (by positivity) (log_pos ((one_lt_div hr).mpr h₁)).le
    exact add_le_add (mul_le_mul_of_nonneg_left (proj_H_le p U) h)
      (div_le_div_of_nonneg_right (proj_H_le w U) (by positivity))

end LogRank.Park
