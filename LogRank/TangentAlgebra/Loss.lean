module

public import LogRank.TangentAlgebra.Slices

/-!
# A summable penalty for pairs containing a crossing block
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {A : Type} [Fintype A] [DecidableEq A] {p q : Blocks A}
  {S : Finset A} {n a : ℕ} {M : ℝ}

omit [Fintype A] [DecidableEq A] in
lemma pf_one (p : Blocks A) : 1 ≤ pf p := by
  unfold pf
  exact one_le_prod₀ (fun C _ => by exact_mod_cast Nat.factorial_pos C.card)

lemma mixed_count (S P Q : Finset A) :
    (mixedSlot S P Q).card = (P ∩ S).card + (Q ∩ Sᶜ).card :=
  card_union_of_disjoint (mixLeft S P Q).disj

lemma decay_count (hp : p ∈ crossings S) (hq : q ∈ crossings S) (hne : (p,q) ≠ (∅,∅)) :
    ((covered p).card - p.card) + ((covered q).card - q.card) =
      1 + ((mixedSlot S (covered p) (covered q)).card - 1) +
      ((covered (sliced Sᶜ p)).card - (sliced Sᶜ p).card) +
      ((covered (sliced S q)).card - (sliced S q).card) := by
  have hl := (packing_sliced hp).card_le
  have hr := (packing_sliced (crossings_compl hp)).card_le
  have gl := (packing_sliced hq).card_le
  have gr := (packing_sliced (crossings_compl hq)).card_le
  have hh : p.card + q.card ≠ 0 := by
    simpa only [ne_eq,Prod.mk.injEq,Nat.add_eq_zero_iff,card_eq_zero] using hne
  simp only [covered_sliced,sliced_card hp,sliced_card (crossings_compl hp),
    sliced_card hq,sliced_card (crossings_compl hq)] at hl hr gl gr
  rw [mixed_count,covered_sliced,covered_sliced,sliced_card (crossings_compl hp),sliced_card hq]
  have h₁ := partition_card (covered p) S
  have h₂ := partition_card (covered q) S
  omega

lemma decay (n : ℕ) (hp : p ∈ crossings S) (hq : q ∈ crossings S) (hne : (p,q) ≠ (∅,∅)) :
    coeff n p * coeff n q ≤ penalty n * (pf p * pf q) *
      (blockWeight n (mixedSlot S (covered p) (covered q)).card *
        coeff n (sliced Sᶜ p) * coeff n (sliced S q)) := by
  rw [coeff_eq n (mem_crossings.mp hp).1,coeff_eq n (mem_crossings.mp hq).1,
    mul_mul_mul_comm,← pow_add,decay_count hp hq hne,pow_add,pow_add,pow_add,pow_one]
  rw [blockWeight,coeff_eq n (packing_sliced (crossings_compl hp)),coeff_eq n (packing_sliced hq)]
  have hf (m : ℕ) : 1 ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have ht := penalty_pos n
  have hu := pf_pos p
  have hv := pf_pos q
  have hz := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (hf (mixedSlot S (covered p) (covered q)).card)
      (pf_one (sliced Sᶜ p))) (pf_one (sliced S q))
  apply le_trans (le_mul_of_one_le_right (by positivity) hz)
  exact le_of_eq (by ring)

lemma ratio_bound (a : ℕ) (M : ℝ)
    (hp : p ∈ crossings S) (hq : q ∈ crossings S) (hne : (p,q) ≠ (∅,∅)) :
    crossRatio (TangentAlgebra.scale a M) S p q ≤
      (4 * base a M * penalty (TangentAlgebra.scale a M) * (pf p * pf q))^2 := by
  let n := TangentAlgebra.scale a M
  let t := (mixedSlot S (covered p) (covered q)).card
  let u := coeff n (sliced Sᶜ p)
  let v := coeff n (sliced S q)
  let b := blockWeight n t
  have hb : 0 < b := blockWeight_pos _ _
  have hu : 0 < u := coeff_pos _ _
  have hv : 0 < v := coeff_pos _ _
  have hd := portion_pos n
  have hf : 4 * (portion n)⁻¹ ≤ (4 * base a M)^2 := by
    rw [portion_inv]
    change 4 * (1 + base a M ^ 2) ≤ _
    nlinarith [base_two a M]
  have hh := mul_le_mul
    (pow_le_pow_left₀ (mul_nonneg (coeff_pos _ _).le (coeff_pos _ _).le)
      (decay n hp hq hne) 2) hf (by positivity) (sq_nonneg _)
  change (coeff n p)^2 * (coeff n q)^2 * (4 * (portion n * b^2)⁻¹) / (u^2 * v^2) ≤ _
  change (coeff n p * coeff n q)^2 * _ ≤
    (penalty n * (pf p * pf q) * (b*u*v))^2 * _ at hh
  rw [mul_inv]
  field_simp
  have hh' := mul_le_mul_of_nonneg_right hh hd.le
  field_simp at hh'
  exact le_of_eq_of_le (by ring) (le_trans hh' (le_of_eq (by unfold n; ring)))

lemma sum_pf (ha : Fintype.card A = a) (M : ℝ) (S : Finset A) :
    ∑ p ∈ crossings S, pf p ≤ base a M ^ 2 := by
  have hf (E : Finset A) : ∑ p ∈ crossings S with covered p = E, pf p ≤ 2^a * a.factorial := by
    have ht : E.card ≤ a := ha ▸ card_le_univ E
    refine le_trans (b := ∑ p ∈ parts E, pf p) ?_ ((count_parts _).trans ?_)
    · refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => (pf_pos p).le
      intro p hp
      obtain ⟨hp,hE⟩ := mem_filter.mp hp
      exact mem_parts.mpr ⟨(mem_crossings.mp hp).1,hE⟩
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) ht)
      (Nat.cast_le.mpr (Nat.factorial_le ht)) (Nat.cast_nonneg _) (by positivity)
  rw [← sum_fiberwise_of_maps_to (g := covered) (fun _ _ => mem_univ _) pf]
  refine (sum_le_sum fun E _ => hf E).trans ?_
  rw [sum_const,card_univ,Fintype.card_finset,ha,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    ← mul_assoc,← pow_add,sq]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num)
    ((show a+a ≤ (a+1)^2 by nlinarith).trans (scale_lower _ _)))
    (factorial_base _ _) (Nat.cast_nonneg _) (by unfold base; positivity)


def crossingFee (a : ℕ) (M : ℝ) (p q : Blocks A) :=
  M * (4 * base a M * penalty (TangentAlgebra.scale a M) * (pf p * pf q))

theorem crossing_fee_sum (ha : Fintype.card A = a) (hM : 1 ≤ M) (S : Finset A) :
    ∑ t ∈ errors S S, crossingFee a M t.1 t.2 ≤ 4 / base a M ^ 8 := by
  have hp := base_two a M
  have hu := penalty_pos (TangentAlgebra.scale a M)
  have hm := zero_lt_one.trans_le hM
  have hb := sum_pf ha M S
  rw [errors]
  apply le_trans (b := ∑ t ∈ crossings S ×ˢ crossings S, crossingFee a M t.1 t.2)
  · refine sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun t _ _ => ?_
    have hf := pf_pos t.1
    have hg := pf_pos t.2
    unfold crossingFee
    positivity
  simp only [crossingFee,← mul_sum,Finset.sum_product,← sum_mul]
  calc
    _ ≤ base a M * (4 * base a M * penalty (TangentAlgebra.scale a M) *
        (base a M ^ 2 * base a M ^ 2)) := by
      have hh := sum_nonneg (s := crossings S) fun p _ => (pf_pos p).le
      exact mul_le_mul (base_factor _ hM)
        (mul_le_mul_of_nonneg_left (mul_le_mul hb hb hh (sq_nonneg _)) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by rw [penalty_eq]; field_simp

end LogRank.TangentAlgebra

