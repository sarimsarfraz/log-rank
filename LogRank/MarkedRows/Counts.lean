module
public import LogRank.MarkedRows.Spec

/-! Counting candidate parent sets at the shorter scale. -/
@[expose] public section
noncomputable section
namespace LogRank.MarkedRows
open Finset Real
open Stretched (sets mem_sets absorb_exp)
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {d D : ℕ} {K L : ℝ}

theorem sets_card (h : Scale d D (Fintype.card I) K L) :
    ((sets I D).card : ℝ) ≤ exp (L/80) := by
  let n := Fintype.card I
  have hn : 1 ≤ n := le_trans (by decide) h.n_two
  have h1 : sets I D ⊆ (range (D+1)).biUnion (fun k => powersetCard k (univ : Finset I)) := by
    intro s hs
    exact mem_biUnion.mpr ⟨s.card,mem_range.mpr (Nat.lt_succ_of_le ((mem_sets s).mp hs)),
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  have h2 : (sets I D).card ≤ (D+1) * n^D := by
    refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
    rw [← card_range (D+1), ← smul_eq_mul, ← sum_const]
    simp only [card_range,card_powersetCard,card_univ]
    exact sum_le_sum fun i hi => (Nat.choose_le_pow _ _).trans
      (Nat.pow_le_pow_right hn (Nat.le_of_lt_succ (mem_range.mp hi)))
  have h3 : (n:ℝ) ^ D ≤ exp ((D:ℝ) * (110 * (D:ℝ))) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h.hn _
  calc
    _ ≤ ((D:ℝ)+1) * (n:ℝ)^D := by exact_mod_cast h2
    _ ≤ ((D:ℝ)+1) * exp ((D:ℝ) * (110 * (D:ℝ))) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ _ := absorb_exp (by linarith only [h.D1,h.D2,h.hL])


end LogRank.MarkedRows
