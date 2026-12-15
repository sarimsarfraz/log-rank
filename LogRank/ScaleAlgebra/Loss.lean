module

public import LogRank.ScaleAlgebra.Weights

/-!
# Total loss of all terms with crossing blocks
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

private lemma fixed_support (n : ℕ) (S E : Finset A) :
    ∑ p ∈ (crossings S).erase ∅ with covered p = E, ratio n S p ≤
      penalty n * (4:ℝ)^E.card := by
  let t := ((crossings S).erase ∅).filter fun p => covered p = E
  calc
    _ ≤ ∑ p ∈ t, penalty n * 2^E.card * pf p / E.card.factorial := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp',rfl⟩ := mem_filter.mp hp
      exact ratio_le n (mem_erase.mp hp').2 (mem_erase.mp hp').1
    _ ≤ ∑ p ∈ parts E, penalty n * 2^E.card * pf p / E.card.factorial := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hp,he⟩ := mem_filter.mp hp
        exact mem_parts.mpr ⟨(mem_crossings.mp (mem_erase.mp hp).2).1,he⟩
      intro p _ _
      have := pf_pos p
      have := penalty_pos n
      positivity
    _ ≤ _ := by
      rw [← sum_div,← mul_sum]
      have ht := penalty_pos n
      have he : 0 < (E.card.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      apply le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (count_parts _) (by positivity)) he.le)
      rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
      exact le_of_eq (by field_simp)

lemma ratio_sum (n : ℕ) (S : Finset A) :
    ∑ p ∈ crossings S, ratio n S p ≤ 1 + penalty n * 5^Fintype.card A := by
  rw [← add_sum_erase _ _ (empty_crossings S),ratio_empty]
  apply add_le_add_right
  rw [← sum_fiberwise_of_maps_to (g := covered)
    (fun _ _ => mem_univ _) (ratio n S)]
  apply le_trans (sum_le_sum (fun E _ => fixed_support n S E))
  rw [← mul_sum]
  have h := prod_add (fun _ : A => (4:ℝ)) (fun _ => 1) univ
  simp only [prod_const,one_pow,mul_one,powerset_univ,card_univ,
    show (4:ℝ)+1 = 5 by norm_num] at h
  rw [h]

/-- The loss from regularizing the test pair. -/
def amplification (n : ℕ) : ℝ := (2:ℝ)^(n+1)

def tolerance (n : ℕ) : ℝ := ((2:ℝ)^(2*n))⁻¹

lemma amplification_pos (n : ℕ) : 0 < amplification n := by unfold amplification; positivity

lemma tolerance_sq {n : ℕ} (hn : 0 < n) : tolerance n ^ 2 ≤ ((2:ℝ)^(2*n+1))⁻¹ := by
  rw [tolerance,inv_pow,← pow_mul]
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private lemma loss_scalar {n : ℕ} (hn : 0 < n) :
    amplification n * ((1 + penalty n * 5^n)^2 - 1) ≤ tolerance n := by
  have ht : penalty n * 5^n ≤ ((2:ℝ)^(11*n))⁻¹ := by
    rw [penalty,inv_mul_le_iff₀ (by positivity),← div_eq_mul_inv]
    refine (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5) (by norm_num : (5:ℝ) ≤ 2^3) n).trans ?_
    rw [le_div_iff₀ (by positivity),← pow_mul,← pow_add,show 3*n + 11*n = 14*n by omega]
  have hu : ((2:ℝ)^(11*n))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hf := penalty_pos n
  have hh : (1 + penalty n * 5^n)^2 - 1 ≤ 2^2 * ((2:ℝ)^(11*n))⁻¹ := by
    have hv := mul_nonneg (show 0 ≤ penalty n * 5^n by positivity)
      (sub_nonneg.mpr (ht.trans hu))
    linarith [show 0 ≤ penalty n * 5^n by positivity]
  refine (mul_le_mul_of_nonneg_left hh (amplification_pos n).le).trans ?_
  rw [amplification,tolerance,← mul_assoc,← pow_add,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    inv_mul_eq_div,le_div_iff₀ (by positivity),← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Both sides are expanded. The pair of empty families is the uncrossed term. -/
def errors (S : Finset A) (T : Finset B) : Finset (Blocks A × Blocks B) :=
  (crossings S ×ˢ crossings T).erase (∅,∅)

theorem total_loss {n : ℕ} (hn : 0 < n) (ha : Fintype.card A ≤ n)
    (hb : Fintype.card B ≤ n) (S : Finset A) (T : Finset B) :
    ∑ z ∈ errors S T, amplification n * (ratio n S z.1 * ratio n T z.2) ≤ tolerance n := by
  rw [errors,← mul_sum,sum_erase_eq_sub (mem_product.mpr ⟨empty_crossings S,empty_crossings T⟩),
    ratio_empty,ratio_empty,one_mul,Finset.sum_product]
  simp_rw [← mul_sum,← sum_mul]
  refine le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub ?_ le_rfl) (amplification_pos n).le) (loss_scalar hn)
  rw [sq]
  have bound {I : Type} [Fintype I] [DecidableEq I] (hi : Fintype.card I ≤ n) (U : Finset I) :
      ∑ p ∈ crossings U, ratio n U p ≤ 1 + penalty n * 5^n :=
    (ratio_sum n U).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) (penalty_pos n).le) _)
  have := penalty_pos n
  exact mul_le_mul (bound ha S) (bound hb T) (sum_nonneg fun _ _ => (ratio_pos _ _ _).le)
    (by positivity)

end LogRank.ScaleAlgebra
