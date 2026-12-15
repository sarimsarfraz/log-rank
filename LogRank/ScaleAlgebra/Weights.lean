module

public import LogRank.ScaleAlgebra.Count

/-!
# Weights for partial partitions and their crossing ratios
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A : Type} {p q : Blocks A}

/-- Cost per additional slot of a block in the square root of a weight. -/
def penalty (n : ℕ) : ℝ := ((2:ℝ)^(14*n))⁻¹

def blockWeight (n s : ℕ) : ℝ := s.factorial * penalty n ^ (s-1)

def coeff (n : ℕ) (p : Blocks A) : ℝ := ∏ C ∈ p, blockWeight n C.card

def budget (s : ℕ) : ℝ := 2^s * (s.factorial:ℝ)^2

lemma penalty_pos (n : ℕ) : 0 < penalty n := by unfold penalty; positivity

lemma penalty_le_one (n : ℕ) : penalty n ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

lemma blockWeight_pos (n s : ℕ) : 0 < blockWeight n s :=
  mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos (penalty_pos _) _)

lemma coeff_pos (n : ℕ) (p : Blocks A) : 0 < coeff n p :=
  prod_pos fun _ _ => blockWeight_pos _ _

lemma budget_pos (s : ℕ) : 0 < budget s :=
  mul_pos (by positivity) (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) _)

@[simp] lemma coeff_empty (n : ℕ) : coeff n (∅ : Blocks A) = 1 := by simp [coeff]
@[simp] lemma blockWeight_zero (n : ℕ) : blockWeight n 0 = 1 := by simp [blockWeight]

@[simp] lemma coeff_single (n : ℕ) (S : Finset A) : coeff n {S} = blockWeight n S.card :=
  prod_singleton _ _

lemma coeff_le (n : ℕ) (p : Blocks A) : coeff n p ≤ pf p := by
  apply prod_le_prod₀ (fun _ _ => (blockWeight_pos _ _).le)
  exact fun _ _ => mul_le_of_le_one_right (Nat.cast_nonneg _)
    (pow_le_one₀ (penalty_pos n).le (penalty_le_one n))

variable [DecidableEq A]

lemma coeff_union (n : ℕ) (hd : Disjoint p q) :
    coeff n (p ∪ q) = coeff n p * coeff n q := prod_union hd

lemma Packing.card_le (hp : Packing p) : p.card ≤ (covered p).card := by
  rw [hp.card]
  simpa only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using
    (sum_le_sum (s := p) (f := fun _ => 1) (g := Finset.card)
      (fun C hc => Finset.card_pos.mpr (hp.nonempty C hc)))

lemma coeff_eq (n : ℕ) (hp : Packing p) :
    coeff n p = pf p * penalty n ^ ((covered p).card-p.card) := by
  unfold coeff blockWeight pf
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,hp.card]
  have hh := sum_tsub_distrib p (f := Finset.card) (g := fun _ => 1)
    (fun C hc => Finset.card_pos.mpr (hp.nonempty C hc))
  simp only [hh,sum_const,smul_eq_mul,mul_one]

variable [Fintype A] {S : Finset A}

/-- An intentionally loose bound. The factorials cancel the one-block
terms of the two weights at the end of the argument. -/
theorem mass_bound (n : ℕ) (S : Finset A) :
    ∑ p ∈ parts S, coeff n p ^ 2 ≤ budget S.card := by
  calc
    _ ≤ ∑ p ∈ parts S, pf p * (S.card.factorial:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hpp,rfl⟩ := mem_parts.mp hp
      rw [sq]
      exact mul_le_mul (coeff_le n p) ((coeff_le n p).trans (pf_le hpp))
        (coeff_pos n p).le (pf_pos p).le
    _ ≤ _ := by
      rw [← sum_mul,budget,sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (count_parts _) (Nat.cast_nonneg _)

lemma partition_card (C S : Finset A) :
    (C ∩ S).card + (C ∩ Sᶜ).card = C.card := by
  have hd : Disjoint (C ∩ S) (C ∩ Sᶜ) :=
    Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right
  rw [← card_union_of_disjoint hd,← inter_union_distrib_left]
  simp

lemma pf_sliced (hp : p ∈ crossings S) :
    pf p ≤ 2^(covered p).card * pf (sliced S p) * pf (sliced Sᶜ p) := by
  unfold pf sliced
  rw [prod_image (sliced_inj hp),prod_image (sliced_inj (crossings_compl hp)),
    (mem_crossings.mp hp).1.card,← prod_pow_eq_pow_sum,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun C _ => ?_
  have ht : C.card.choose (C ∩ Sᶜ).card * (C ∩ S).card.factorial * (C ∩ Sᶜ).card.factorial =
      C.card.factorial := by
    simpa only [partition_card] using Nat.add_choose_mul_factorial_mul_factorial
      (C ∩ S).card (C ∩ Sᶜ).card
  exact_mod_cast (show C.card.factorial ≤ 2^C.card * (C ∩ S).card.factorial *
      (C ∩ Sᶜ).card.factorial by
    rw [← ht]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)))

/-- Loss when a crossing family is cut into two families, compared with
the one-block term on its full set of slots. -/
def ratio (n : ℕ) (S : Finset A) (p : Blocks A) : ℝ :=
  coeff n p ^ 2 / (coeff n (sliced S p) * coeff n (sliced Sᶜ p) *
    blockWeight n (covered p).card)

lemma ratio_pos (n : ℕ) (S : Finset A) (p : Blocks A) : 0 < ratio n S p :=
  div_pos (pow_pos (coeff_pos _ _) _) (mul_pos (mul_pos (coeff_pos _ _) (coeff_pos _ _))
    (blockWeight_pos _ _))

@[simp] lemma ratio_empty (n : ℕ) (S : Finset A) : ratio n S ∅ = 1 := by
  simp [ratio,sliced]

private lemma ratio_cancel (n : ℕ) (hp : p ∈ crossings S) (hn : p ≠ ∅) :
    ratio n S p = penalty n * pf p ^ 2 /
      (pf (sliced S p) * pf (sliced Sᶜ p) * (covered p).card.factorial) := by
  have hl := packing_sliced hp
  have hr := packing_sliced (crossings_compl hp)
  have hh := (mem_crossings.mp hp).1
  have he : (covered (sliced S p)).card + (covered (sliced Sᶜ p)).card = (covered p).card := by
    rw [covered_sliced,covered_sliced,partition_card]
  have h1 := hl.card_le
  have h2 := hr.card_le
  have h3 := hh.card_le
  have h4 := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hn)
  have h5 := sliced_card hp
  have h6 := sliced_card (crossings_compl hp)
  have he' : ((covered p).card-p.card)*2 = 1 +
      ((covered (sliced S p)).card-(sliced S p).card) +
      ((covered (sliced Sᶜ p)).card-(sliced Sᶜ p).card) + ((covered p).card-1) := by omega
  have hf := penalty_pos n
  have hfl := pf_pos (sliced S p)
  have hfr := pf_pos (sliced Sᶜ p)
  have hfc : 0 < ((covered p).card.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [ratio,coeff_eq n hh,coeff_eq n hl,coeff_eq n hr,blockWeight,
    mul_pow,← pow_mul,he',pow_add,pow_add,pow_add,pow_one]
  field_simp

theorem ratio_le (n : ℕ) (hp : p ∈ crossings S) (hn : p ≠ ∅) :
    ratio n S p ≤ penalty n * 2^(covered p).card * pf p / (covered p).card.factorial := by
  have hf := penalty_pos n
  have hfl := pf_pos (sliced S p)
  have hfr := pf_pos (sliced Sᶜ p)
  have hfc : 0 < ((covered p).card.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ht := pf_pos p
  rw [ratio_cancel n hp hn]
  field_simp
  rw [mul_comm _ (2^_),← mul_assoc]
  exact pf_sliced hp

end LogRank.ScaleAlgebra
