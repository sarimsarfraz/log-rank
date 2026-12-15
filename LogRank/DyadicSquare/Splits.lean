module
public import LogRank.DyadicSquare.Weighted
public import LogRank.DyadicNoise.Trial

/-!
# Supported splits and the length of the retained list
-/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

variable {p w : Law G} {N : ℕ} {B : ℝ}

omit [AddCommGroup G] in
lemma mem_letters {a : G} : a ∈ letters p ↔ 0 < p a := by simp [letters]

def splits (p : Law G) (h : G) := (letters p).filter fun a => h-a ∈ letters p

lemma mem_splits {a h : G} : a ∈ splits p h ↔ 0 < p a ∧ 0 < p (h-a) := by
  simp only [splits, mem_filter, mem_letters]

/-- Uniform control of the squared weights on supported decompositions. -/
def SplitBound (p w : Law G) (N : ℕ) (B : ℝ) : Prop :=
  ∀ h, ∑ a ∈ splits p h, k w N a (h-a)^2 ≤ B

theorem splitBound_of_full (hB : 0 < B)
    (hf : ∀ a b, 0 < p a → 0 < p b → ∑ x, k w N x (a+b-x)^2 ≤ B) :
    SplitBound p w N B := by
  intro h
  rcases (splits p h).eq_empty_or_nonempty with h₀ | ⟨a,ha⟩
  · rw [h₀, sum_empty]
    exact hB.le
  have hh := hf _ _ (mem_splits.mp ha).1 (mem_splits.mp ha).2
  rw [add_sub_cancel] at hh
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans hh

theorem SplitBound.weighted (hf : SplitBound p w N B)
    (R : G → G → ℝ) (hs : ∀ a b, R a b ≠ 0 → 0 < p a ∧ 0 < p b) :
    (∑ h, (∑ a, k w N a (h-a) * R a (h-a))^2) ≤ B * ∑ a, ∑ b, R a b^2 :=
  weighted_masked (S := letters p) hf R fun a b h => by
    simpa only [mem_letters] using hs a b h

/-- Equation (6) with the same constant as the full fiber bound. -/
theorem weighted_square (hB : 0 < B)
    (hf : ∀ a b, 0 < p a → 0 < p b → ∑ x, k w N x (a+b-x)^2 ≤ B)
    (R : G → G → ℝ) (hs : ∀ a b, R a b ≠ 0 → 0 < p a ∧ 0 < p b) :
    (∑ h, (∑ a, k w N a (h-a) * R a (h-a))^2) ≤ B * ∑ a, ∑ b, R a b^2 :=
  (splitBound_of_full hB hf).weighted R hs

def shortList (p w : Law G) (N : ℕ) (h : G) : Finset G :=
  (splits p h).filter fun a => |k w N a (h-a) - 1| ≤ 1/2

lemma mem_shortList {a h : G} :
    a ∈ shortList p w N h ↔
      (0 < p a ∧ 0 < p (h-a)) ∧ |k w N a (h-a) - 1| ≤ 1/2 := by
  simp only [shortList, mem_filter, mem_splits]

lemma count_heavy {A : Type} (S : Finset A) (f : A → ℝ) (h : ∑ a ∈ S, f a^2 ≤ B) :
    ((S.filter fun a => |f a - 1| ≤ 1/2).card:ℝ) ≤ 4 * B := by
  let U := S.filter fun a => |f a - 1| ≤ 1/2
  have hu : ∑ a ∈ U, f a^2 ≤ B := (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans h
  calc
    _ = ∑ _ ∈ U, (1:ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ a ∈ U, 4 * f a^2 := by
      refine sum_le_sum fun a ha => ?_
      have hx := (abs_le.mp (mem_filter.mp ha).2).1
      nlinarith [sq_nonneg (f a - 1/2)]
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hu (by norm_num)

theorem SplitBound.short_card (hf : SplitBound p w N B) (h : G) :
    ((shortList p w N h).card:ℝ) ≤ 4 * B :=
  count_heavy _ (fun a => k w N a (h-a)) (hf h)

end LogRank.Dyadic
