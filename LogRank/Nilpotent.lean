module

public import LogRank.Nilpotent.Image
public import LogRank.Nilpotent.Growth
public import LogRank.FiniteGroup
public import LogRank.GroupFourier.Eigen

/-!
# Subpower communication in nilpotent groups

The order bound from cyclic slices applies to every eigenvalue of every
active block. Short records then give a power of a logarithm as the image
budget, uniformly in the class and the number of prime divisors.
-/
@[expose] public section
noncomputable section
open scoped Classical
open Finset
namespace LogRank
open GroupEntropy GroupEntropy.Table

namespace Nilpotent

lemma geometric_bound {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hM : 1 ≤ M) (hab : a + b ≤ M) (c : ℕ) :
    a * ∑ i ∈ range c, b ^ i ≤ M ^ c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [sum_range_succ', pow_zero]
    simp only [pow_succ', ← mul_sum]
    calc
      _ = a + b * (a * ∑ i ∈ range c, b ^ i) := by ring
      _ ≤ a * M ^ c + b * M ^ c := add_le_add
        (le_mul_of_one_le_right ha (one_le_pow₀ hM))
        (mul_le_mul_of_nonneg_left ih hb)
      _ ≤ M * M ^ c := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right hab (zero_le_one.trans (one_le_pow₀ hM))

lemma bits_le_log {n : ℕ} (hn : 1 ≤ n) : bits n ≤ 2 * Real.log n := by
  have ht : (1 : ℝ) / 2 ≤ Real.log 2 := by simpa using log_size_lower (show 0 < 1 by decide)
  have h := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  unfold bits
  apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
  linarith only [mul_le_mul_of_nonneg_left ht h]

lemma sum_bits {m r : ℕ} (hm : 1 ≤ m) (hr : m ≤ r) :
    bits (m * (2 * r ^ 2)) + bits m ≤ 1 + 8 * Real.log r := by
  have hr' := hm.trans hr
  have h : m * (2 * r ^ 2) ≤ 2 * r ^ 3 := by
    calc
      _ ≤ r * (2 * r ^ 2) := Nat.mul_le_mul_right _ hr
      _ = _ := by ring
  have hh := bits_mono (by positivity) h
  rw [bits_two_mul (by positivity), bits_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  linarith only [hh,bits_mono hm hr,bits_le_log hr']

variable {G A : Type} [Group G] [Fintype G] [Fintype A]

theorem active_images (P : Table G A) {c : ℕ} (hn : NilpotentClass c G) (f : G → Bool) :
    P.SmallImages (P.active (value f)) ((1 + 8 * Real.log (productMatrix f).rank) ^ c) := by
  intro a ha
  let r := (productMatrix f).rank
  have hr : 1 ≤ r := Products.rank_pos f
  have hm := P.pos a
  have hmr : P.dim a ≤ r :=
    (single_le_sum (f := P.dim) (fun _ _ => Nat.zero_le _) ha).trans (P.degree_le_real_rank f)
  have hlog := Real.log_nonneg (Nat.one_le_cast.mpr hr)
  have h := image_bound_of_order P a c (2*r^2) hn
    (fun g z v hv he => (P.eigen_order f a ha g z v hv he).2)
  exact h.trans (geometric_bound (bits_nn (by positivity)) (bits_nn hm)
    (le_add_of_nonneg_right (by positivity)) (sum_bits hm hmr) c)

end Nilpotent

theorem nilpotent_uniform : NilpotentUniform := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := group_bound ε hε
  refine ⟨C,hC,?_⟩
  intro c G _ _ hn f r
  have hr : 1 ≤ r := Nat.one_le_cast.mpr (Products.rank_pos f)
  have hlog := Real.log_nonneg hr
  have hB : 1 ≤ (1 + 8 * Real.log r) ^ c :=
    one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  rw [Nat.mul_comm 2, pow_mul]
  exact h _ hB G f ⟨Fin (tableSize G),inferInstance,unitaryTable G,
    Nilpotent.active_images (unitaryTable G) hn f⟩

theorem nilpotent_subpower : NilpotentSubpower :=
  Nilpotent.fixed_of_uniform nilpotent_uniform

theorem nilpotent_growing : NilpotentGrowing :=
  Nilpotent.growing_of_uniform nilpotent_uniform

theorem nilpotent_cover_subpower : NilpotentCoverSubpower :=
  fun c => group_cover_subpower (Nilpotent.productClosed c) (nilpotent_subpower c)

theorem nilpotent_cover_subpower_on : NilpotentCoverSubpowerOn :=
  fun c => group_cover_subpower_on (Nilpotent.productClosed c) (nilpotent_subpower c)

end LogRank
