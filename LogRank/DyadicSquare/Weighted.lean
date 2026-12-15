module
public import LogRank.DyadicNoise.Spec

/-!
# Weighted convolution on the fibers of addition

The squared operator norm is bounded by the largest sum of squared
weights over a fiber. The weights need only be controlled on the support
of the input array.
-/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

variable {S : Finset G} {K : G → G → ℝ} {w : Law G} {N : ℕ} {B : ℝ}

lemma sum_splits (R : G → G → ℝ) :
    (∑ h, ∑ a, R a (h-a)) = ∑ a, ∑ b, R a b := by
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_shift a (fun h => R a (h-a))]
  simp

lemma weighted_split {h : G} (hk : ∑ a ∈ S.filter (fun a => h-a ∈ S), K a (h-a)^2 ≤ B)
    (R : G → G → ℝ) (hs : ∀ a b, R a b ≠ 0 → a ∈ S ∧ b ∈ S) :
    (∑ a, K a (h-a) * R a (h-a))^2 ≤ B * ∑ a, R a (h-a)^2 := by
  let F := S.filter (fun a => h-a ∈ S)
  have hz (a : G) (ha : a ∉ F) : R a (h-a) = 0 :=
    by_contra fun hn => ha (mem_filter.mpr (hs _ _ hn))
  have hs₁ := sum_subset (f := fun a => K a (h-a) * R a (h-a)) (subset_univ F)
    (fun a _ ha => by rw [hz a ha, mul_zero])
  have hs₂ := sum_subset (f := fun a => R a (h-a)^2) (subset_univ F)
    (fun a _ ha => by rw [hz a ha]; norm_num)
  rw [← hs₁, ← hs₂]
  exact (sum_mul_sq_le_sq_mul_sq F (fun a => K a (h-a)) (fun a => R a (h-a))).trans
    (mul_le_mul_of_nonneg_right hk (sum_nonneg fun _ _ => sq_nonneg _))

theorem weighted_array (hk : ∀ h, ∑ a ∈ S.filter (fun a => h-a ∈ S), K a (h-a)^2 ≤ B)
    (R : G → G → ℝ) (hs : ∀ a b, R a b ≠ 0 → a ∈ S ∧ b ∈ S) :
    (∑ h, (∑ a, K a (h-a) * R a (h-a))^2) ≤ B * ∑ a, ∑ b, R a b^2 := by
  rw [← sum_splits (fun a b => R a b^2), mul_sum]
  exact sum_le_sum fun h _ => weighted_split (hk h) R hs

/-- The support-restricted version of equation (6). -/
theorem weighted_masked
    (h : ∀ h, ∑ a ∈ S.filter (fun a => h-a ∈ S), k w N a (h-a)^2 ≤ B)
    (R : G → G → ℝ) (hs : ∀ a b, R a b ≠ 0 → a ∈ S ∧ b ∈ S) :
    (∑ h, (∑ a, k w N a (h-a) * R a (h-a))^2) ≤ B * ∑ a, ∑ b, R a b^2 :=
  weighted_array h R hs

end LogRank.Dyadic
