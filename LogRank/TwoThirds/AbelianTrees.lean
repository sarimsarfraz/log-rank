module

public import LogRank.TwoThirds.AbelianRound
public import LogRank.TwoThirds.AbelianSpec

/-!
# Lifting the solvable-group bound to character and parity trees
-/

@[expose] public section
noncomputable section
namespace LogRank.TwoThirds
open Real Finset
open scoped Classical

open GroupEntropy Table GroupBranch Solvable.High

variable {G : Type} [AddCommGroup G] [Fintype G] {r : ℕ}

/-- Work with the unrounded log-index bound to reserve room for
lifting characters through all preceding quotients. -/
theorem coset_budget (hi : Inverse) (hr : 0 < r) : Cosets r (level r ^ 1509) := by
  intro G _ _ f hf
  let g : Multiplicative G → Bool := f ∘ Multiplicative.toAdd
  have he : additionMatrix f =
      Matrix.reindex Multiplicative.toAdd Multiplicative.toAdd (productMatrix g) := by
    ext
    rfl
  have hg : (productMatrix g).rank ≤ r := by
    rw [← rank_identity G f,he,Matrix.rank_reindex] at hf
    exact hf
  obtain ⟨a,H,ha,hb⟩ := Solvable.High.descent (one_le_pow₀ (level_one hr))
    (threshold hi hr) (unitaryTable (Multiplicative G)) g hg
  refine ⟨a.toAdd,AddSubgroup.toSubgroup.symm H,fun x => ha ⟨_,x.property⟩,?_⟩
  rw [← AddSubgroup.index_toSubgroup,OrderIso.apply_symm_apply]
  refine hb.trans ?_
  calc
    _ ≤ level r * (level r ^ 501)^3 * level r ^ 5 := by
      have h₁ : 346 ≤ level r := by linarith only [level_large hr]
      have h₂ := TwoThirds.scale_le_level hr
      have h₃ := one_le_scale r
      gcongr
    _ = level r ^ 1509 := by rw [← pow_mul, ← pow_succ', ← pow_add]

lemma log_le_level (hr : 0 < r) : log (2 * (r:ℝ)) ≤ level r := by
  refine le_trans ?_ (TwoThirds.scale_le_level hr)
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  rw [log_mul (by norm_num) hr'.ne',scale]
  exact add_le_add (by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
    (log_le_log hr' (by linarith))

lemma purse_cost (hr : 0 < r) :
    purse (level r ^ 1509) r * (purse (level r ^ 1509) r + 1) ≤ twoThirdsCost r := by
  have ha := level_large hr
  have hk := level_one hr
  have hk' := zero_lt_one.trans_le hk
  have hh : 1 ≤ purse (level r ^ 1509) r := (one_le_pow₀ hk).trans
    (purse_ge (one_le_pow₀ hk) hr)
  have hb : purse (level r ^ 1509) r + 1 ≤ level r ^ 1511 := by
    calc
      _ ≤ 16 * level r ^ 1509 * log (2 * (r:ℝ)) := by unfold purse at *; linarith only [hh]
      _ ≤ level r * level r ^ 1509 * level r := by
        have hl := log_le_level hr
        have hp := half_le_log hr
        have hc : 16 ≤ level r := by linarith only [ha]
        gcongr
      _ = _ := by rw [← pow_succ',← pow_succ]
  calc
    _ ≤ level r ^ 1511 * level r ^ 1511 :=
      mul_le_mul (by linarith only [hb]) hb (by linarith only [hh]) (by positivity)
    _ ≤ level r ^ 5000 := by rw [← pow_add]; exact pow_le_pow_right₀ hk (by decide)
    _ = _ := by
      rw [twoThirdsCost,level,← exp_nat_mul,← root_two hr]
      congr 1
      push_cast
      ring

theorem tree (hi : Inverse) (f : G → Bool) :
    ∃ k, CharacterTree f k ∧ (k:ℝ) ≤ twoThirdsCost (sparsity f) := by
  have hp := sparsity_pos f
  obtain ⟨k,hk,hb⟩ := tree_of_cosets (one_le_pow₀ (level_one hp)) (coset_budget hi hp) f le_rfl
  exact ⟨k,hk,hb.trans (purse_cost hp)⟩

theorem abelian (hi : Inverse) : AbelianTwoThirds := by
  intro G _ _ f
  obtain ⟨k,hk,hb⟩ := tree hi f
  refine ⟨k,hk,hb,hk.protocol,?_⟩
  rw [rank_identity G,Nat.cast_mul,Nat.cast_two]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

theorem xor (hi : Inverse) : XorTwoThirds := by
  intro n f
  obtain ⟨k,hk,hb⟩ := tree hi f
  exact ⟨k,hk.toParityTree (cube_double n),hb⟩

end LogRank.TwoThirds
