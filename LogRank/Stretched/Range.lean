module
public import LogRank.Stretched.RangeSpec
public import LogRank.StretchedSpec
public import LogRank.Range

/-! Apply the quantitative sign theorem to the interpolated level sets. -/
@[expose] public section
noncomputable section
namespace LogRank
open scoped Classical
open Finset Real

namespace Stretched

theorem recode_log {b r s : ℕ} (hs : s ≤ (r+1)^b + 1) (hp : 0 < s) :
    log (2 * (s:ℝ)) ≤ ((b:ℝ)+2) * log (2 * ((r:ℝ) + 1)) := by
  have h1 : 1 ≤ ((r:ℝ) + 1) ^ b := one_le_pow₀ (by simp)
  have h2 : (2:ℝ) * s ≤ 4 * ((r:ℝ)+1) ^ b := by
    have hc : (s:ℝ) ≤ ((r:ℝ)+1)^b + 1 := by exact_mod_cast hs
    linarith
  have h3 : (2:ℝ) * s ≤ (2*((r:ℝ) + 1))^(b+2) := by
    rw [pow_add,mul_comm (_^b)]
    refine h2.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · nlinarith [Nat.cast_nonneg (α := ℝ) r]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) r]) _
  have ht := log_le_log (by positivity) h3
  rw [log_pow] at ht
  push_cast at ht
  exact ht

theorem recode_cost {b r s : ℕ} (hs : s ≤ (r+1)^b + 1) (hp : 0 < s) :
    stretchedCost s ≤ exp (6 * 10^10 * (((b:ℝ)+2) * log (2 * ((r:ℝ) + 1))) ^ (3/4:ℝ)) := by
  have hp' : (1:ℝ) ≤ s := Nat.one_le_cast.mpr hp
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (rpow_le_rpow
    (log_nonneg (by linarith : (1:ℝ) ≤ 2 * s)) (recode_log hs hp) (by norm_num)) (by positivity))

end Stretched

theorem complex_range_of_stretched (ha : AbelianStretched) : ComplexRangeStretched := by
  intro b G _ _ f hb
  let B := exp (6 * 10^10 *
    (((b:ℝ)+2) * log (2 * ((complexSparsity f:ℝ) + 1))) ^ (3/4:ℝ))
  have ht (v : ℂ) : CharacterTree (fun x => decide (f x = v)) ⌊B⌋₊ := by
    obtain ⟨k,hk,hcost,_⟩ := ha G (Range.levelSet f v)
    exact hk.mono (Nat.le_floor (hcost.trans
      (Stretched.recode_cost (Range.levelSet_bound f v b hb) (sparsity_pos _))))
  have hT := value_tree_of_levels f ht
  have hc : (((univ.image f).card * ⌊B⌋₊ : ℕ) : ℝ) ≤ valueCost b (complexSparsity f) := by
    rw [Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.mpr hb) (Nat.floor_le (exp_pos _).le) (by positivity)
      (Nat.cast_nonneg _)
  refine ⟨_,hT,hc,hT.protocol,?_⟩
  rw [complex_rank_identity,Nat.cast_mul 2,Nat.cast_two]
  exact mul_le_mul_of_nonneg_left hc (by norm_num)

theorem ValueTree.map {G Z W : Type} [AddCommGroup G] {k : ℕ} {f : G → Z}
    (h : ValueTree f k) (g : Z → W) : ValueTree (fun x => g (f x)) k := by
  induction h with
  | leaf z _ => exact .leaf _ _
  | ask q F n _ ih => exact .ask q (fun z x => g (F z x)) n ih

theorem real_range_of_complex (ha : ComplexRangeStretched) : RealRangeStretched := by
  intro b G _ _ f hb r
  have hc : (univ.image (fun x => (f x:ℂ))).card ≤ b := by
    rw [show (fun x => (f x:ℂ)) = Complex.ofReal ∘ f from rfl,← image_image]
    exact card_image_le.trans hb
  obtain ⟨k,hk,hc,_,_⟩ := ha b G _ hc
  have ht : ValueTree f k := hk.map Complex.re
  have hr : r = complexSparsity (fun x => (f x:ℂ)) := real_rank_identity f
  rw [← hr] at hc
  refine ⟨k,ht,hc,ht.protocol,?_⟩
  rw [Nat.cast_mul,Nat.cast_two]
  exact mul_le_mul_of_nonneg_left hc (by norm_num)

end LogRank
