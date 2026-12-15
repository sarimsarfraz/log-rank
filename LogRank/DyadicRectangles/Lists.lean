module
public import LogRank.DyadicRectangles.Bound

/-!
# Four retained edges in the original short lists
-/

@[expose] public section
noncomputable section
namespace LogRank.Dyadic.Rectangle
open Entropy Entropy.Law Finset Real
open scoped Classical ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G] {p w : Law G}
    {N T : ℕ} {u : G → ℝ} {B L : ℝ} {a b c d : G}

/-- The mass of alternatives on two different pairings in the original lists. -/
def four (p w : Law G) (N : ℕ) (u : G → ℝ) (a b c d : G) :=
  if a ≠ c ∧ a ∈ shortList p w N (a+b) ∧ c ∈ shortList p w N (c+d) ∧
      a ∈ shortList p w N (a+d) ∧ c ∈ shortList p w N (c+b)
  then |u a * u b * u c * u d| else 0

lemma short_edge (h : a ∈ shortList p w N (a+b)) :
    1/2 ≤ k w N a b := by
  have hx := (abs_le.mp (mem_shortList.mp h).2).1
  rw [add_sub_cancel_left] at hx
  linarith only [hx]

lemma two_edges (hab : a ∈ shortList p w N (a+b))
    (hcd : c ∈ shortList p w N (c+d)) (u : G → ℝ) :
    |u a * u b * u c * u d| ≤ 4 * (weight w N u a b * weight w N u c d) := by
  have hx := short_edge hab
  have hy := short_edge hcd
  have h := mul_le_mul_of_nonneg_right
    (show 1 ≤ 4 * k w N a b * k w N c d by
      nlinarith only [hx,hy,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)])
    (abs_nonneg (u a * u b * u c * u d))
  simp only [one_mul,abs_mul] at h
  simp only [abs_mul,weight]
  exact h.trans_eq (by ring)

lemma four_le (p w : Law G) (N : ℕ) (u : G → ℝ) (a b c d : G) :
    four p w N u a b c d ≤ 4 * overlap w N u a b c d := by
  unfold four
  split
  · next h =>
    rcases h with ⟨hne,hab,hcd,had,hcb⟩
    rw [overlap,ite_eq_right hne]
    rcases le_total (weight w N u a b * weight w N u c d)
        (weight w N u a d * weight w N u c b) with h|h
    · rw [min_eq_left h]
      exact two_edges hab hcd u
    · rw [min_eq_right h,show u a*u b*u c*u d = u a*u d*u c*u b by ring]
      exact two_edges had hcb u
  · exact mul_nonneg (by norm_num) (overlap_nn _ _ _ _ _ _ _)

theorem four_bound (hr : Regular p w N T L) (hb : ∀ x : G, x+x=0)
    (hw : ∀ x, 0 < w x) (hL : 2 ≤ L) (hn : 1 ≤ N) (ht : 1 ≤ T)
    (hf : SplitBound p w N B) (hB : 0 < B)
    (hu : ∀ a, u a ^ 2 = tilt p w N a) :
    (∑ h, ∑ a, ∑ c, four p w N u a (h-a) c (h-c)) ≤ 64 * B * √(mean p w N) := by
  have e := sum_le_sum (s := univ) fun h _ => sum_le_sum (s := univ) fun a _ =>
    sum_le_sum (s := univ) fun c _ => four_le p w N u a (h-a) c (h-c)
  simp only [← mul_sum] at e
  exact e.trans ((mul_le_mul_of_nonneg_left (overlap_bound hr hb hw hL hn ht hf hB hu)
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))

end LogRank.Dyadic.Rectangle
