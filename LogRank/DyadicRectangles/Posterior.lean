module
public import LogRank.DyadicRectangles.Signs

/-!
# The posterior experiment for retained signed pairs
-/

@[expose] public section
noncomputable section
namespace LogRank.Dyadic.Rectangle
open Entropy Entropy.Law Finset Real
open scoped Classical ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G] {p w : Law G}
    {N : ℕ} {u : G → ℝ} {B : ℝ}

def primary (u : G → ℝ) (h a : G) := u a * u (h-a)

def retained (p w : Law G) (N : ℕ) (u : G → ℝ) (h : G) :=
  ∑ a ∈ clean p w N h, primary u h a

/-- Draw two ordered pairs independently conditional on a common total, under
the tilted product law. Keep positive first products and negative second products,
with both in the refined lists. Zero-mass totals contribute zero. -/
def opposite (p w : Law G) (N : ℕ) (u : G → ℝ) :=
  let μ := tilt p w N
  ∑ h, side (clean p w N h) (primary u h) * side (clean p w N h) (-(primary u h)) /
    (μ ⊛ μ) h

lemma primary_sq (hu : ∀ a, u a ^ 2 = tilt p w N a) (h a : G) :
    primary u h a^2 = tilt p w N a * tilt p w N (h-a) := by
  rw [primary,mul_pow,hu,hu]

lemma primary_le (hu : ∀ a, u a ^ 2 = tilt p w N a) (h : G) :
    (∑ a ∈ clean p w N h, primary u h a^2) ≤ (tilt p w N ⊛ tilt p w N) h := by
  simp only [conv_apply,E,primary_sq hu]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
    mul_nonneg (nn _ _) (nn _ _)

lemma loss (hu : ∀ a, u a ^ 2 = tilt p w N a) :
    ∑ h, ((tilt p w N ⊛ tilt p w N) h - (∑ a ∈ clean p w N h, primary u h a^2)) =
      pairMass (tilt p w N) (fun a b => 1/128 < diss w N a b) := by
  let μ := tilt p w N
  let F := fun a b => μ a * (μ b * if 1/128 < diss w N a b then 1 else 0)
  have ht : pairMass μ (fun a b => 1/128 < diss w N a b) = ∑ a, ∑ b, F a b := by
    simp only [pairMass,E,mul_sum,F]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  rw [ht,← sum_splits F]
  refine sum_congr rfl fun h _ => ?_
  rw [conv_apply,E,← sum_filter_add_sum_filter_not (s := univ)
    (p := fun a => 1/128 < diss w N a (h-a))]
  have hx : (∑ a ∈ clean p w N h, primary u h a^2) =
      ∑ a ∈ univ.filter (fun a => ¬1/128 < diss w N a (h-a)), μ a * μ (h-a) := by
    simp only [primary_sq hu]
    refine sum_subset (fun a ha => mem_filter.mpr ⟨mem_univ _,not_lt.mpr (mem_clean.mp ha).2⟩)
      (fun a ha hm => ?_)
    by_contra he
    have he' := mul_ne_zero_iff.mp he
    exact hm (mem_clean.mpr ⟨⟨tilt_pos_iff.mp ((μ.nn _).lt_of_ne (Ne.symm he'.1)),
      tilt_pos_iff.mp ((μ.nn _).lt_of_ne (Ne.symm he'.2))⟩,le_of_not_gt (mem_filter.mp ha).2⟩)
  rw [hx]
  simp only [μ,add_sub_cancel_right,F,sum_filter,mul_ite,mul_one,mul_zero]

theorem posterior (hf : SplitBound p w N B) (hw : ∀ x, 0 < w x)
    (hn : 1 ≤ N) (hu : ∀ a, u a ^ 2 = tilt p w N a) :
    1 ≤ 2*(∑ h, retained p w N u h ^ 2) + (2+8*B)*
      pairMass (tilt p w N) (fun a b => 1/128 < diss w N a b) +
      (2+16*B)*opposite p w N u := by
  have h := sum_le_sum (s := univ) fun z _ =>
    signs (count hf hw hn z) (primary u z) (primary_le hu z)
  simp only [sum_add_distrib,← mul_sum,total,loss hu] at h
  simpa only [retained,opposite,show 2*(4*B) = 8*B by ring,show 4*(4*B) = 16*B by ring] using h

lemma positive_sq (x : ℝ) : max x 0 ^ 2 = if 0 < x then x^2 else 0 := by
  split
  · rw [max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith),zero_pow (by decide : (2:ℕ) ≠ 0)]

/-- Expanded probability with the denominator for a common sum. -/
theorem opposite_eq (hu : ∀ a, u a ^ 2 = tilt p w N a) :
    opposite p w N u =
    let μ := tilt p w N
    ∑ h, ∑ a ∈ clean p w N h, ∑ c ∈ clean p w N h,
      if 0 < u a * u (h-a) ∧ u c * u (h-c) < 0 then
        μ a * μ (h-a) * (μ c * μ (h-c)) / (μ ⊛ μ) h else 0 := by
  simp only [opposite,side,Pi.neg_apply]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_mul,sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum,sum_div]
  refine sum_congr rfl fun c _ => ?_
  simp only [positive_sq,neg_pos,neg_sq,primary,mul_pow,hu]
  by_cases ha : 0 < u a * u (h-a) <;> by_cases hc : u c * u (h-c) < 0 <;> simp [ha,hc]

end LogRank.Dyadic.Rectangle
