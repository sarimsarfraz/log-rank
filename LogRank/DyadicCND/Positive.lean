module
public import LogRank.DyadicCND.Spec

/-! Positive semidefiniteness of the kernel for a sum of cuts. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G]

namespace Cross

def Positive (K : G → G → ℝ) : Prop :=
  ∀ v : G → ℝ, 0 ≤ ∑ a, ∑ b, K a b * v a * v b

lemma positive_one : Positive (fun _ _ : G => (1:ℝ)) := by
  intro v
  simp only [one_mul, ← mul_sum, ← sum_mul, ← sq]
  exact sq_nonneg _

lemma Positive.multiply {K : G → G → ℝ} (h : Positive K)
    (χ : G → ℝ) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Positive (fun a b => (c + d * χ a * χ b) * K a b) := by
  intro v
  have he (a b : G) : (c + d * χ a * χ b) * K a b * v a * v b =
      c * (K a b * v a * v b) + d * (K a b * (χ a * v a) * (χ b * v b)) := by ring
  simp only [he, sum_add_distrib, ← mul_sum (a := c), ← mul_sum (a := d)]
  exact add_nonneg (mul_nonneg hc (h v)) (mul_nonneg hd (h (fun a => χ a * v a)))

lemma Positive.exp {K : G → G → ℝ} (h : Positive K)
    {χ : G → ℝ} (hs : ∀ a, χ a = 1 ∨ χ a = -1) {c : ℝ} (hc : 0 ≤ c) :
    Positive (fun a b => Real.exp (-c * (1 - χ a * χ b)) * K a b) := by
  let r := Real.exp (-c * 2)
  have hr : r ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hl : 0 < r := exp_pos _
  have he (a b : G) : Real.exp (-c * (1 - χ a * χ b)) =
      (1+r)/2 + (1-r)/2 * χ a * χ b := by
    rcases hs a with ha|ha <;> rcases hs b with hb|hb <;>
      norm_num [ha, hb, r] <;> ring
  simp only [he]
  exact h.multiply χ (by positivity) (by linarith)

lemma positive_prod {I : Type} (χ : I → G → ℝ) (c : I → ℝ)
    (hs : ∀ i a, χ i a = 1 ∨ χ i a = -1) (hc : ∀ i, 0 ≤ c i) (S : Finset I) :
    Positive (fun a b => ∏ i ∈ S, exp (-(c i) * (1 - χ i a * χ i b))) := by
  induction S using Finset.induction_on with
  | empty => simpa only [prod_empty] using (positive_one (G := G))
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact ih.exp (hs i) (hc i)

end Cross

variable [AddCommGroup G] {w : Law G} {N : ℕ}

theorem CutPrice.positive (hd : CutPrice (price w N)) (p : Law G) :
    KernelPositive p w N := by
  obtain ⟨I, _, c, χ, hc, hs, hm, he⟩ := hd
  intro h _ v _
  let γ (i : I) := c i * (1 - χ i h)
  have hγ (i : I) : 0 ≤ γ i := by
    refine mul_nonneg (hc i) ?_
    rcases hs i h with hx|hx <;> norm_num [hx]
  have hk (a b : G) : k w N h (a+b)^2 =
      ∏ i, exp (-(γ i) * (1 - χ i a * χ i b)) := by
    rw [k, sq, ← exp_add, add_halves, ← exp_sum]
    congr 1
    simp only [he, hm, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold γ
    ring
  simp only [hk]
  exact Cross.positive_prod χ γ hs hγ univ v

end LogRank.Dyadic
