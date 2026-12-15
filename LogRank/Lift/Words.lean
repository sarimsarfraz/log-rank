module

public import LogRank.Lift.Matrix

/-!
# Words in a noncommutative moment expansion

A sample position occurring just once kills the average of that word. Every
other word of length `2p` is supported on a set of exactly `p` positions,
possibly after enlarging its image. This gives a single binomial-coefficient
bound instead of a sum over possible image sizes.
-/

@[expose] public section
noncomputable section

open Finset Matrix

namespace LogRank.Lift

variable {R ι α : Type*} {n k p : ℕ}

section Word

variable [Semiring R]

/-- Ordered product, with no commutativity assumption. -/
def word : ∀ {n : ℕ}, (Fin n → R) → R
  | 0, _ => 1
  | _+1, f => f 0 * word (fun j ↦ f j.succ)

theorem pow_sum_words (C : Fin k → R) (n : ℕ) :
    (∑ j, C j) ^ n = ∑ w : Fin n → Fin k, word (fun i ↦ C (w i)) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [pow_succ', ih, sum_mul, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) ↦ Fin k))
        (fun w ↦ word (fun i ↦ C (w i))), Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro w _
    change C a * _ = word (Fin.cons (α := fun _ : Fin (n+1) ↦ R) (C a)
      (fun i ↦ C (w i)))
    simp [word]

/-- Average a word which depends on a random variable at only one position. -/
theorem sum_word_zero [Fintype α] (W : α → Fin n → R) (i : Fin n)
    (h0 : ∑ x, W x i = 0) (hfix : ∀ j, j ≠ i → ∀ x y, W x j = W y j) :
    ∑ x, word (W x) = 0 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases isEmpty_or_nonempty α with
    | inl he => simp
    | inr he =>
      obtain ⟨a⟩ := he
      cases i using Fin.cases with
      | zero =>
        have ht (x : α) : (fun j : Fin n ↦ W x j.succ) = (fun j ↦ W a j.succ) :=
          funext fun j ↦ hfix _ (Fin.succ_ne_zero j) x a
        simp only [word, ht, ← sum_mul, h0, zero_mul]
      | succ i =>
        have hh (x : α) : W x 0 = W a 0 := hfix 0 (Fin.succ_ne_zero i).symm x a
        have hz := ih (fun x j ↦ W x j.succ) i h0
          (fun j hj ↦ hfix j.succ (fun h ↦ hj (Fin.succ_injective n h)))
        simp only [word, hh, ← mul_sum, hz, mul_zero]

end Word

/-- If the sum over any fixed fiber of one coordinate vanishes, so does the total. -/
theorem sum_of_update_zero [Fintype α] [Nonempty α] (f : (Fin k → α) → ℝ)
    (a : Fin k) (h : ∀ x, ∑ y, f (Function.update x a y) = 0) :
    ∑ x, f x = 0 := by
  let swap := fun z : (Fin k → α) × α ↦ (Function.update z.1 a z.2, z.1 a)
  have hs : Function.Involutive swap := by
    rintro ⟨x, y⟩
    apply Prod.ext
    · funext j
      by_cases hj : j = a
      · simp [swap, hj]
      · simp [swap, hj]
    · simp [swap]
  have he := Equiv.sum_comp (hs.toPerm swap) (fun z ↦ f z.1)
  change ∑ z : (Fin k → α) × α, f (Function.update z.1 a z.2) = _ at he
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simp only [h, sum_const_zero, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by positivity)

theorem singleton_word_zero [Fintype α] [Nonempty α] [Fintype ι] [DecidableEq ι]
    {C : α → Matrix ι ι ℝ} (hC : ∑ y, C y = 0)
    {w : Fin n → Fin k} (i : Fin n) (hi : ∀ j, w j = w i → j = i) :
    ∑ x : Fin k → α, (word (fun j ↦ C (x (w j)))).trace = 0 := by
  apply sum_of_update_zero _ (w i)
  intro x
  rw [← trace_sum, sum_word_zero _ i, trace_zero]
  · simpa only [Function.update_self] using hC
  · intro j hj y z
    rw [Function.update_of_ne (mt (hi j) hj), Function.update_of_ne (mt (hi j) hj)]

theorem word_opLE [Fintype ι] [DecidableEq ι]
    {W : Fin n → Matrix ι ι ℝ} (hW : ∀ j, OpLE (W j) 2) :
    OpLE (word W) (2 ^ n) := by
  induction n with
  | zero => simpa only [word, pow_zero] using (OpLE.one (ι := ι))
  | succ n ih =>
    rw [word, pow_succ']
    exact (hW 0).mul (ih (fun j ↦ hW j.succ))

theorem exists_singleton_of_large_image {w : Fin (2*p) → Fin k}
    (h : p < (univ.image w).card) : ∃ i, ∀ j, w j = w i → j = i := by
  by_contra! he
  have hle : ∑ _a ∈ univ.image w, 2 ≤
      ∑ a ∈ univ.image w, (univ.filter (fun i ↦ w i = a)).card := by
    apply sum_le_sum
    intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hji, hne⟩ := he i
    exact one_lt_card_iff.mpr ⟨j, i, by simp [hji], by simp, hne⟩
  rw [← card_eq_sum_card_fiberwise (f := w) (fun i hi ↦ mem_image_of_mem w hi)] at hle
  simp only [sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at hle
  omega

/-- A cover of short-image words by words on fixed `p`-element alphabets. -/
def shortWords (k p : ℕ) : Finset (Fin (2*p) → Fin k) :=
  univ.filter (fun w ↦ (univ.image w).card ≤ p)

theorem shortWords_card (hp : p ≤ k) :
    (shortWords k p).card ≤ k.choose p * p ^ (2 * p) := by
  let U := powersetCard p (univ : Finset (Fin k))
  let words := fun s : Finset (Fin k) ↦ Fintype.piFinset (fun _ : Fin (2*p) ↦ s)
  have hs : shortWords k p ⊆ U.biUnion words := by
    intro w hw
    have hw' : (univ.image w).card ≤ p := (mem_filter.mp hw).2
    obtain ⟨s, hs, hu, hc⟩ := exists_subsuperset_card_eq (subset_univ _) hw'
      (by simpa using hp)
    exact mem_biUnion.mpr ⟨s, mem_powersetCard.mpr ⟨hu, hc⟩,
      Fintype.mem_piFinset.mpr (fun i ↦ hs (mem_image_of_mem _ (mem_univ i)))⟩
  calc
    (shortWords k p).card ≤ ∑ s ∈ U, (words s).card :=
      (card_le_card hs).trans card_biUnion_le
    _ = ∑ _s ∈ U, p ^ (2 * p) := by
      apply sum_congr rfl
      intro s hs
      rw [show (words s).card = s.card ^ (2 * p) from Fintype.card_piFinset_const s _,
        (mem_powersetCard.mp hs).2]
    _ = _ := by simp [U, card_powersetCard]

theorem shortWords_real_bound (hp : p ≤ k) (hpos : 0 < p) :
    ((shortWords k p).card : ℝ) ≤ (Real.exp 1 * k * p : ℝ) ^ p := by
  have hb : (k.choose p : ℝ) ≤ (Real.exp 1 / p * k) ^ p :=
    (single_le_sum (f := fun i ↦ (k.choose i : ℝ)) (fun i _ ↦ by positivity)
      (show p ∈ range (p+1) by simp)).trans (Real.sum_choose_le_exp_pow hp)
  calc
    _ ≤ (k.choose p : ℝ) * (p : ℝ) ^ (2*p) := by exact_mod_cast shortWords_card hp
    _ ≤ (Real.exp 1 / p * k) ^ p * (p : ℝ) ^ (2*p) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by
      rw [pow_mul, ← mul_pow]
      congr 1
      field_simp

end LogRank.Lift
