module
public import LogRank.DyadicRectangles.Clean

/-!
# Summed bounds for arbitrary tilted weights
-/

@[expose] public section
noncomputable section
namespace LogRank.Dyadic.Rectangle
open Entropy Entropy.Law Finset Real
open scoped Classical ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G] {p w : Law G}
    {N T : ℕ} {u : G → ℝ} {B L : ℝ} {a b c d : G}

def weight (w : Law G) (N : ℕ) (u : G → ℝ) (a b : G) :=
  k w N a b * |u a| * |u b|

lemma weight_nn (w : Law G) (N : ℕ) (u : G → ℝ) (a b : G) :
    0 ≤ weight w N u a b := by
  unfold weight k
  positivity

/-- The overlap of two weights is controlled by their minimum. The second
pairing has total a+d instead of a+b. -/
def overlap (w : Law G) (N : ℕ) (u : G → ℝ) (a b c d : G) :=
  if a = c then 0 else
    min (weight w N u a b * weight w N u c d)
      (weight w N u a d * weight w N u c b)

lemma overlap_nn (w : Law G) (N : ℕ) (u : G → ℝ) (a b c d : G) :
    0 ≤ overlap w N u a b c d := by
  unfold overlap
  split
  · exact le_rfl
  · exact le_min (mul_nonneg (weight_nn _ _ _ _ _) (weight_nn _ _ _ _ _))
      (mul_nonneg (weight_nn _ _ _ _ _) (weight_nn _ _ _ _ _))

lemma overlap_le (w : Law G) (N : ℕ) (u : G → ℝ) (a b c d : G) :
    overlap w N u a b c d ≤ weight w N u a b * weight w N u c d := by
  unfold overlap
  split
  · exact mul_nonneg (weight_nn _ _ _ _ _) (weight_nn _ _ _ _ _)
  · exact min_le_left _ _

lemma overlap_flip (w : Law G) (N : ℕ) (u : G → ℝ) (a b c d : G) :
    overlap w N u a b c d = overlap w N u a d c b := by
  unfold overlap
  rw [min_comm]

def paid (w : Law G) (N : ℕ) (u : G → ℝ) (a b c d : G) :=
  weight w N u a b * weight w N u c d * (√(diss w N a b) + √(diss w N c d))

lemma paid_nn (w : Law G) (N : ℕ) (u : G → ℝ) (a b c d : G) :
    0 ≤ paid w N u a b c d :=
  mul_nonneg (mul_nonneg (weight_nn _ _ _ _ _) (weight_nn _ _ _ _ _)) (by positivity)

lemma root_sum {x y z t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (h : 1 ≤ 16 * (x+y+z+t)) : 1 ≤ 4 * (√x + √y + (√z + √t)) := by
  have hp : x+y+z+t ≤ (√x+√y+(√z+√t))^2 := by
    nlinarith only [sq_sqrt hx,sq_sqrt hy,sq_sqrt hz,sq_sqrt ht,
      show 0 ≤ √x * √y by positivity,show 0 ≤ √z * √t by positivity,
      show 0 ≤ (√x+√y)*(√z+√t) by positivity]
  nlinarith only [h,hp,show 0 ≤ √x+√y+(√z+√t) by positivity]

lemma pointwise (hr : Regular p w N T L) (hb : ∀ x : G, x+x=0)
    (hw : ∀ x, 0 < w x) (hL : 2 ≤ L) (hn : 1 ≤ N) (ht : 1 ≤ T)
    (he : a+b=c+d) (u : G → ℝ) :
    overlap w N u a b c d ≤ 4 * (paid w N u a b c d + paid w N u a d c b) := by
  by_cases hne : a = c
  · rw [overlap,ite_eq_left hne]
    exact mul_nonneg (by norm_num) (add_nonneg (paid_nn _ _ _ _ _ _ _) (paid_nn _ _ _ _ _ _ _))
  have hs := root_sum (diss_nonneg _ _ _ _) (diss_nonneg _ _ _ _)
    (diss_nonneg _ _ _ _) (diss_nonneg _ _ _ _)
    (diss_obstruction hr hb hw hL hn ht he hne)
  refine (le_mul_of_one_le_right (overlap_nn w N u a b c d) hs).trans ?_
  rw [mul_left_comm,mul_add]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
  · exact mul_le_mul_of_nonneg_right (overlap_le _ _ _ _ _ _ _) (by positivity)
  · rw [overlap_flip]
    exact mul_le_mul_of_nonneg_right (overlap_le _ _ _ _ _ _ _) (by positivity)

lemma switch (hb : ∀ x : G, x+x=0) (F : G → G → G → G → ℝ) :
    (∑ h, ∑ a, ∑ c, F a (h-c) c (h-a)) = ∑ h, ∑ a, ∑ c, F a (h-a) c (h-c) := by
  have hs (a c h : G) : h + (a-c) - c = h-a := by
    calc
      _ = h - a + (a+a) - (c+c) := by abel
      _ = h-a := by rw [hb,hb,add_zero,sub_zero]
  rw [sum_comm, sum_comm (f := fun h a => ∑ c, F a (h-a) c (h-c))]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm,sum_comm (f := fun h c => F a (h-a) c (h-c))]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_right (a-c) (fun h => F a (h-a) c (h-c))]
  refine sum_congr rfl fun h _ => ?_
  rw [hs,show h+(a-c)-a = h-c by abel]

lemma weighted_norm (hf : SplitBound p w N B) (hu : ∀ a, u a ^ 2 = tilt p w N a) :
    (∑ h, (∑ a, weight w N u a (h-a))^2) ≤ B := by
  have ha (a : G) : |u a| ^ 2 = tilt p w N a := by rw [sq_abs,hu]
  simpa only [weight,mul_one,one_pow,E_const] using hf.scaled ha (fun _ _ => 1)

lemma paid_norm (hf : SplitBound p w N B) (hu : ∀ a, u a ^ 2 = tilt p w N a) :
    (∑ h, (∑ a, weight w N u a (h-a) * √(diss w N a (h-a)))^2) ≤ B * mean p w N := by
  have ha (a : G) : |u a| ^ 2 = tilt p w N a := by rw [sq_abs,hu]
  simpa only [weight,mean,sq_sqrt (diss_nonneg _ _ _ _)] using
    hf.scaled ha (fun a b => √(diss w N a b))

lemma total_paid (hf : SplitBound p w N B) (hB : 0 < B)
    (hu : ∀ a, u a ^ 2 = tilt p w N a) :
    (∑ h, ∑ a, ∑ c, paid w N u a (h-a) c (h-c)) ≤ 2 * (B * √(mean p w N)) := by
  let f h := ∑ a, weight w N u a (h-a) * √(diss w N a (h-a))
  let g h := ∑ a, weight w N u a (h-a)
  have hp : (∑ h, f h * g h)^2 ≤ (B * √(mean p w N))^2 := by
    rw [mul_pow,sq_sqrt (mean_nonneg _ _ _)]
    exact (sum_mul_sq_le_sq_mul_sq univ f g).trans
      ((mul_le_mul (paid_norm hf hu) (weighted_norm hf hu)
        (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hB.le (mean_nonneg _ _ _))).trans_eq
        (by ring))
  have hm : ∑ h, f h * g h ≤ B * √(mean p w N) := by
    nlinarith only [hp,show 0 ≤ B * √(mean p w N) by positivity]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [show 2*(f h*g h) = f h*g h + g h*f h by ring]
  unfold f g
  rw [sum_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  unfold paid
  ring

/-- The two weighted pairings have negligible overlap before passing to short lists. -/
theorem overlap_bound (hr : Regular p w N T L) (hb : ∀ x : G, x+x=0)
    (hw : ∀ x, 0 < w x) (hL : 2 ≤ L) (hn : 1 ≤ N) (ht : 1 ≤ T)
    (hf : SplitBound p w N B) (hB : 0 < B)
    (hu : ∀ a, u a ^ 2 = tilt p w N a) :
    (∑ h, ∑ a, ∑ c, overlap w N u a (h-a) c (h-c)) ≤ 16 * B * √(mean p w N) := by
  have hm := sum_le_sum (s := univ) fun h _ => sum_le_sum (s := univ) fun a _ =>
    sum_le_sum (s := univ) fun c _ => pointwise hr hb hw hL hn ht
      (show a + (h-a) = c + (h-c) by abel) u
  simp only [← mul_sum,sum_add_distrib] at hm
  rw [switch hb (paid w N u)] at hm
  linarith only [hm,total_paid hf hB hu]

end LogRank.Dyadic.Rectangle
