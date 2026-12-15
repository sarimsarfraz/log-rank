module
public import LogRank.Heat.RowsMass

/-!
# Finite Pinsker bound and posterior decorrelation

The constant four suffices here. The proof factors the absolute
difference through the two square roots and bounds the squared
Hellinger distance by the relative entropy.
-/

@[expose] public section
noncomputable section
namespace LogRank.Heat
open Entropy Entropy.Law Finset Real
open scoped Classical

theorem hellinger_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < x → 0 < y) :
    (√x - √y)^2 ≤ x * (log x - log y) - x + y := by
  rcases hx.eq_or_lt with he|hx'
  · rw [← he]
    simp [sq_sqrt hy]
  have hy' := ha hx'
  have hs := sqrt_pos.mpr hx'
  have ht := sqrt_pos.mpr hy'
  have hi := log_le_sub_one_of_pos (div_pos ht hs)
  rw [log_div ht.ne' hs.ne',log_sqrt hy,log_sqrt hx] at hi
  have hm := mul_le_mul_of_nonneg_left hi hx
  rw [mul_sub x _ 1,mul_one,show x * (√y / √x) = √x * √y from by
    rw [← mul_div_assoc,div_eq_iff hs.ne']
    nlinarith [congrArg (· * √y) (sq_sqrt hx)]] at hm
  nlinarith [sq_sqrt hx,sq_sqrt hy]

theorem pinsker {A : Type} [Fintype A] (μ ν : A → ℝ) (hm : ∀ a, 0 ≤ μ a)
    (hn : ∀ a, 0 ≤ ν a) (hp : ∑ a, μ a = 1) (hq : ∑ a, ν a = 1)
    (ha : ∀ a, 0 < μ a → 0 < ν a) :
    (∑ a, |μ a - ν a|)^2 ≤ 4 * ∑ a, μ a * (log (μ a) - log (ν a)) := by
  let f a := (√(μ a) - √(ν a))^2
  let g a := (√(μ a) + √(ν a))^2
  have hf : ∑ a, f a ≤ ∑ a, μ a * (log (μ a) - log (ν a)) := by
    refine (sum_le_sum fun a _ => hellinger_le (hm a) (hn a) (ha a)).trans_eq ?_
    rw [sum_add_distrib,sum_sub_distrib,hp,hq,sub_add_cancel]
  have hg : ∑ a, g a ≤ 4 := by
    calc
      _ ≤ ∑ a, 2 * (μ a + ν a) := by
        refine sum_le_sum fun a _ => ?_
        unfold g
        nlinarith [sq_sqrt (hm a),sq_sqrt (hn a),sq_nonneg (√(μ a) - √(ν a))]
      _ = 4 := by rw [← mul_sum,sum_add_distrib,hp,hq]; norm_num
  have hs : (∑ a, |μ a - ν a|)^2 ≤ (∑ a, f a) * ∑ a, g a := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => sq_nonneg _)
      (fun _ _ => sq_nonneg _) (fun a _ => ?_)
    unfold f g
    rw [sq_abs,← mul_pow,mul_comm,← sq_sub_sq,sq_sqrt (hm a),sq_sqrt (hn a)]
  rw [mul_comm 4]
  exact hs.trans (mul_le_mul hf hg (sum_nonneg fun _ _ => sq_nonneg _)
      ((sum_nonneg fun _ _ => sq_nonneg _).trans hf))

namespace Rows
variable {G : Type} [Fintype G] [AddCommGroup G] (η : Law G)

/-- Conditional divergence of two labels from independent copies given their sum. -/
def pairInfo (n : ℕ) (q : G) : ℝ :=
  ∑ a, ∑ c, b η n q a c * (log (b η n q a c) - log (p η n q a * p η n q c))

theorem gap_sq {n : ℕ} (hn : 2 ≤ n) {q : G} (hq : 0 < η.walk n q) :
    gap η n q ^ 2 ≤ 4 * pairInfo η n q := by
  let μ : G × G → ℝ := fun x => b η n q x.1 x.2
  let ν : G × G → ℝ := fun x => p η n q x.1 * p η n q x.2
  have hm : ∑ x, μ x = 1 := by rw [Fintype.sum_prod_type]; exact b_total η hn hq
  have hv : ∑ x, ν x = 1 := by
    simp only [Fintype.sum_prod_type,ν,← mul_sum,p_total η (show 1 ≤ n by omega) hq,mul_one]
  have hs := pinsker μ ν (fun _ => b_nn η _ _ _ _)
    (fun _ => mul_nonneg (p_nn η _ _ _) (p_nn η _ _ _)) hm hv (fun _ => b_ac η hn)
  simpa only [Fintype.sum_prod_type,μ,ν,pairInfo,gap] using hs

end Rows
end LogRank.Heat
