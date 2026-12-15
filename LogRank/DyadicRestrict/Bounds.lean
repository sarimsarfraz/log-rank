module
public import LogRank.DyadicRestrict.Iteration

/-!
# Explicit tolerances and codimension in the dyadic walk
-/

@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical ComplexConjugate

variable {A : Type} [Fintype A] [AddCommGroup A] {L : ℝ}
    {p w : Law A} {N T : ℕ} {r : ℕ}

theorem tests_of_stable (hw : ∀ x, 0 < w x) (hL : 1 ≤ L) (hn : 1 ≤ N)
    (ht : 1 ≤ T) (ht' : (T:ℝ) ≤ 2*L^16)
    (hs : QuotientStable p w N T (1/L^10) (L^100100 * log 2) (1/(16*L^37))) :
    Regular p w N T L := by
  have h : 0 < L := by linarith
  have ht₀ : 0 < (T:ℝ) := by exact_mod_cast ht
  have h₁ : 1/(16*L^37) ≤ (1/L^10)/16 := by
    have hp : 1 ≤ L^27 := one_le_pow₀ hL
    field_simp
    linarith
  have h₂ : 1/(16*L^37) ≤ (1/L^10)/8 :=
    h₁.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))
  have h₃ : 1/(16*L^37) ≤ 1/L^10 / (2*(T:ℝ)) * (1/L^11) := by
    field_simp
    linarith
  exact fun U hu => quotient_tests U hw hn ht (by positivity) h₁ h₂ h₃ (hs U hu)

lemma budget_cover (hL : 1 ≤ L) :
    L^100100 * log 2 ≤ (16*L^37*(L^100100 * log 2)) * (1/(16*L^37)) := by
  have h : 0 < L := by linarith
  rw [mul_comm (16 * L^37),mul_assoc,mul_one_div,div_self (by positivity),mul_one]

lemma explicit_codim (hL : 1000 ≤ L) (hl : log (2 * (r:ℝ)) ≤ L) :
    (16*L^37*(L^100100*log 2)) * (20 * log (2*(r:ℝ))) ≤ L^100139 * log 2 := by
  have h : 1 ≤ L := by linarith
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hu : 16*L^37 * (20 * log (2 * (r:ℝ))) ≤ L^39 := by
    calc
      _ ≤ 16*L^37 * (20 * L) := by gcongr
      _ = 320 * L^38 := by ring
      _ ≤ L * L^38 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := (pow_succ' L 38).symm
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq ?_
  rw [← mul_assoc, ← pow_add]

lemma time_bounds (hL : 1 ≤ L) : 1 ≤ ⌈L^16⌉₊ ∧ (⌈L^16⌉₊:ℝ) ≤ 2*L^16 := by
  have hp := one_le_pow₀ (n := 16) hL
  constructor
  · exact_mod_cast hp.trans (Nat.le_ceil _)
  · linarith only [hp,Nat.ceil_lt_add_one (show 0 ≤ L^16 by positivity)]

lemma fee_budget (hL : 1 ≤ L) (ht : (topTime N:ℝ) ≤ L) :
    1/L^10 * (topTime N:ℝ) ≤ 1 := by
  rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one]
  exact ht.trans (le_self_pow₀ hL (by decide))

end LogRank.Dyadic
