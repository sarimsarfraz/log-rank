module

public import LogRank.Parent.Average

/-! Marginals, domination, and the filler law. The distribution of a designated
output may itself have a large density bound. Mixing this marginal into the
filler law makes the one-coordinate density at most two. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Parent

/-- Real-valued indicator of a proposition. -/
def mark (P : Prop) : ℝ := if P then 1 else 0

@[simp] lemma mark_true {P : Prop} (h : P) : mark P = 1 := ite_eq_left h
@[simp] lemma mark_false {P : Prop} (h : ¬P) : mark P = 0 := ite_eq_right h
lemma mark_nonneg (P : Prop) : 0 ≤ mark P := by
  by_cases h : P <;> simp [h]

lemma mark_sq_le (P : Prop) : mark P ^ 2 ≤ 1 := by
  by_cases h : P <;> simp [h]

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I] [DecidableEq I]
variable {p ν : A → ℝ} {q : (I → A) → ℝ} {C : ℝ}

def joint (μ : A → B → ℝ) : A × B → ℝ := fun w => μ w.1 w.2
def left (μ : A → B → ℝ) : A → ℝ := fun x => ∑ y, μ x y
def right (μ : A → B → ℝ) : B → ℝ := fun y => ∑ x, μ x y

lemma law_joint {μ : A → B → ℝ} (h : ∀ x y, 0 ≤ μ x y)
    (h1 : (∑ x, ∑ y, μ x y) = 1) : IsLaw (joint μ) := by
  refine ⟨fun w => h w.1 w.2, ?_⟩
  rw [Fintype.sum_prod_type]
  exact h1

lemma law_right {μ : A → B → ℝ} (h : IsLaw (joint μ)) : IsLaw (right μ) := by
  refine ⟨fun y => sum_nonneg fun x _ => h.1 (x, y), ?_⟩
  unfold right
  rw [sum_comm]
  simpa only [Fintype.sum_prod_type, joint] using h.2

lemma avg_left (μ : A → B → ℝ) (F : A → ℝ) :
    avg (joint μ) (fun w => F w.1) = avg (left μ) F := by
  simp only [avg, joint, left, Fintype.sum_prod_type, sum_mul]

lemma avg_right (μ : A → B → ℝ) (F : B → ℝ) :
    avg (joint μ) (fun w => F w.2) = avg (right μ) F := by
  simp only [avg, joint, right, Fintype.sum_prod_type, sum_mul]
  exact sum_comm

def coord (q : (I → A) → ℝ) (i : I) : A → ℝ := fun a => avg q (fun x => mark (x i = a))

lemma law_coord (hq : IsLaw q) (i : I) : IsLaw (coord q i) := by
  refine ⟨fun _ => avg_nonneg hq (fun _ => mark_nonneg _), ?_⟩
  unfold coord
  rw [← avg_sum]
  simp [mark, avg_const hq]

lemma coord_iid (hp : IsLaw p) (i : I) (a : A) : coord (iid p) i a = p a := by
  rw [coord, avg_coord hp i (fun z => mark (z = a))]
  simp [avg, mark]

lemma coord_dom (hp : IsLaw p) (hq : ∀ x, q x ≤ C * iid p x) (i : I) (a : A) :
    coord q i a ≤ C * p a := by
  rw [← coord_iid hp i a]
  exact avg_dom hq (fun _ => mark_nonneg _)

/-- A draw from the filler law is an equal mixture of a reference draw and
a draw from the designated output marginal. -/
def mix (p π : A → ℝ) : A → ℝ := fun a => (p a + π a) / 2

lemma law_mix {π : A → ℝ} (hp : IsLaw p) (hπ : IsLaw π) : IsLaw (mix p π) := by
  refine ⟨fun a => div_nonneg (add_nonneg (hp.1 a) (hπ.1 a)) (by norm_num), ?_⟩
  unfold mix
  simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, hp.2, hπ.2]
  norm_num

lemma mix_filler (hp : IsLaw p) (hq : IsLaw q) (hC : 1 ≤ C)
    (hy : ∀ x, q x ≤ C * iid p x) (i : I) :
    ∃ ν, IsLaw ν ∧ (∀ a, ν a ≤ C * p a) ∧ (∀ a, p a ≤ 2 * ν a) ∧
      (∀ a, coord q i a ≤ 2 * ν a) := by
  have hπ := law_coord hq i
  refine ⟨mix p (coord q i), law_mix hp hπ, fun a => ?_, fun a => ?_, fun a => ?_⟩
  · unfold mix
    linarith [coord_dom hp hy i a, mul_le_mul_of_nonneg_right hC (hp.1 a)]
  · unfold mix
    linarith [hπ.1 a]
  · unfold mix
    linarith [hp.1 a]

omit [DecidableEq I] in
lemma iid_dom (hp : IsLaw p) (h : ∀ a, p a ≤ 2 * ν a) (x : I → A) :
    iid p x ≤ 2 ^ Fintype.card I * iid ν x := by
  calc
    _ ≤ ∏ i, 2 * ν (x i) := prod_le_prod₀ (fun _ _ => hp.1 _) (fun _ _ => h _)
    _ = _ := by simp [iid, prod_mul_distrib]

omit [DecidableEq I] in
lemma mix_dom (hp : IsLaw p) (h : ∀ a, p a ≤ 2 * ν a) (hC : 0 ≤ C)
    (hq : ∀ x, q x ≤ C * iid p x) (x : I → A) :
    q x ≤ C * 2 ^ Fintype.card I * iid ν x := by
  rw [mul_assoc]
  exact (hq x).trans (mul_le_mul_of_nonneg_left (iid_dom hp h x) hC)

/-- Densities are set to zero when the denominator vanishes. -/
def density (q p : A → ℝ) : A → ℝ := fun x => q x / p x

lemma density_mul {q : A → ℝ} (hq : IsLaw q) (h : ∀ x, q x ≤ C * p x)
    (x : A) : p x * density q p x = q x := by
  by_cases hx : p x = 0
  · have hq0 : q x = 0 := le_antisymm (by simpa [hx] using h x) (hq.1 x)
    rw [hx, zero_mul, hq0]
  · exact mul_div_cancel₀ (q x) hx

lemma avg_density {q : A → ℝ} (hq : IsLaw q) (h : ∀ x, q x ≤ C * p x)
    (F : A → ℝ) : avg q F = avg p (fun x => density q p x * F x) := by
  simp only [avg, ← mul_assoc, density_mul hq h]

lemma density_bounds {q : A → ℝ} (hp : IsLaw p) (hq : IsLaw q) (hC : 0 ≤ C)
    (h : ∀ x, q x ≤ C * p x) (x : A) : 0 ≤ density q p x ∧ density q p x ≤ C := by
  refine ⟨div_nonneg (hq.1 x) (hp.1 x), ?_⟩
  rcases (hp.1 x).eq_or_lt with h0 | h0
  · simpa [density, ← h0]
  · exact (div_le_iff₀ h0).2 (h x)

/-- Average density of a row with its designated entry fixed to a given value. -/
def rowMean (ν : A → ℝ) (d : (I → A) → ℝ) (i : I) (a : A) : ℝ :=
  avg (iid ν) (fun x => d (repl i a x))

lemma coord_rowMean (hν : IsLaw ν) (hq : IsLaw q) (h : ∀ y, q y ≤ C * iid ν y)
    (i : I) (a : A) :
    coord q i a = ν a * rowMean ν (density q (iid ν)) i a := by
  rw [coord, avg_density hq h, ← avg_repl hν i]
  simp [avg, mark, rowMean, mul_ite]

lemma rowMean_le (hν : IsLaw ν) (hq : IsLaw q) (h : ∀ y, q y ≤ C * iid ν y)
    (i : I) (hc : ∀ a, coord q i a ≤ 2 * ν a) (a : A) :
    rowMean ν (density q (iid ν)) i a ≤ 2 := by
  rcases (hν.1 a).eq_or_lt with h0 | h0
  · have hz (x : I → A) : iid ν (repl i a x) = 0 := by
      exact prod_eq_zero (mem_univ i) (by simp [← h0])
    simp [rowMean, density, hz, avg_const (law_iid hν)]
  · apply le_of_mul_le_mul_left _ h0
    rw [← coord_rowMean hν hq h, mul_comm]
    exact hc a

end LogRank.Parent
