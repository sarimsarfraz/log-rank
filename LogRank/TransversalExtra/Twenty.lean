module

public import LogRank.TransversalExtra.Pair
public import LogRank.TransversalParity.Numeric

/-!
# The obstruction modulo four through degree twenty
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type}

open Energy Triple Adjacent

lemma pair_lower {d : ℕ} (hd : 17 < d) (hd' : d ≤ 20) :
    4^(d-1) - 3^d * (2:ℤ)^2 <
      pairNeed d 2 + pairNeed d 4 + pairNeed d 6 + pairNeed d 8 + pairNeed d 10 := by
  rcases (show d = 18 ∨ d = 19 ∨ d = 20 by omega) with rfl|rfl|rfl <;>
    simp only [pairNeed,need,Nat.choose_eq_descFactorial_div_factorial] <;> decide

lemma pair_upper {B : ℕ → ℤ} {d : ℕ} (hd : 17 < d)
    (hp : ∀ m, m+1 < d → 1 < m → Even m → pairNeed d m ≤ B (m-1) + B m)
    (h₀ : 0 ≤ B 0) :
    pairNeed d 2 + pairNeed d 4 + pairNeed d 6 + pairNeed d 8 + pairNeed d 10 ≤
      ∑ m ∈ range 11, B m := by
  have h₂ := hp 2 (by omega) (by decide) (by decide)
  have h₄ := hp 4 (by omega) (by decide) (by decide)
  have h₆ := hp 6 (by omega) (by decide) (by decide)
  have h₈ := hp 8 (by omega) (by decide) (by decide)
  have h₁₀ := hp 10 (by omega) (by decide) (by decide)
  simp only [sum_range_succ,sum_range_zero]
  norm_num only [Nat.reduceSub] at h₂ h₄ h₆ h₈ h₁₀
  omega

/-- Even top coefficients with the transversal pattern mod 4 are impossible
through degree 20. Coefficients off the transversals may be multiples of 4. -/
theorem modulo_four_twenty : ModularObstruction 2 20 := by
  intro I X _ _ a hd ha b hb h
  by_cases hl : Fintype.card I ≤ 17
  · exact modulo_four a hl ha b hb h
  let d := Fintype.card I
  let S := ground a
  let A := scaled S b d
  have he : mass S d A ≤ (4:ℤ)^(d-1)-3^d*2^2 :=
    le_sub_iff_add_le.mpr (split_budget ha hb (h.big ha))
  have hp := pair_upper (B := bill S A d) (lt_of_not_ge hl)
    (fun _ hm he hp => h.pair_charge ha hb hm he hp) (bill_nonneg ..)
  exact (pair_lower (lt_of_not_ge hl) hd).not_ge
    (hp.trans ((bill_le S A d _).trans he))

#print axioms modulo_four_twenty

end LogRank.Transversal
