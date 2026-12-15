module
public import LogRank.MixedAnd.Private.Residual
public import LogRank.MixedAnd.Private.Interpolation

/-!
# Isolated positions give disjoint sensitive blocks

At the baseline of coordinates occurring at least twice, each
isolated position furnishes a sensitive subblock of its private
coordinates. These blocks cannot overlap.
-/
@[expose] public section
noncomputable section
namespace LogRank.MixedAnd.Private
open Finset MixedSampling
open scoped Classical

variable {I J : Type} [DecidableEq I] [Fintype J] [DecidableEq J]

def outside (A : J → Finset I) (j : J) := (univ.erase j).biUnion A

def twice (A : J → Finset I) := univ.biUnion fun j => A j ∩ outside A j

lemma twice_le (A : J → Finset I) (j : J) : twice A ⊆ outside A j := by
  intro i hi
  obtain ⟨k,_,hi⟩ := mem_biUnion.mp hi
  obtain ⟨hk,ho⟩ := mem_inter.mp hi
  by_cases he : k = j
  · rwa [← he]
  exact mem_biUnion.mpr ⟨k,mem_erase.mpr ⟨he,mem_univ _⟩,hk⟩

lemma private_coords (A : J → Finset I) (j : J) :
    A j \ twice A = A j \ outside A j := by
  ext i
  simp only [mem_sdiff]
  constructor
  · rintro ⟨hi,hn⟩
    exact ⟨hi,fun h => hn (mem_biUnion.mpr ⟨j,mem_univ _,mem_inter.mpr ⟨hi,h⟩⟩)⟩
  rintro ⟨hi,hn⟩
  exact ⟨hi,fun h => hn (twice_le A j h)⟩

def length (d q : ℕ) := 4 * ((d*q)^2 + 1)

lemma length_pos (d q : ℕ) : 0 < length d q := by unfold length; positivity

theorem exclusion {S : Finset (Finset I)} {c : Finset I → ℝ} {b : ℝ}
    {d q : ℕ} {T : Finset I} {R : Finset ℝ} (A : J → Finset I)
    (hJ : length d q = Fintype.card J) (hS : S.card + 1 ≤ 2^d)
    (hr : R.card ≤ q) (hv : ∀ U ⊆ T, value S c b U ∈ R)
    (ha : ∀ j, A j ∈ S) (ht : ∀ j, A j ⊆ T) (hn : ∀ j, c (A j) ≠ 0)
    (hi : ∀ j, Isolated S (outside A j) (A j)) : False := by
  have hpos : 0 < Fintype.card J := hJ ▸ length_pos d q
  let := Fintype.card_pos_iff.mp hpos
  have hs (j : J) := isolated_change (ha j) (hn j) (twice_le A j)
    (private_coords A j) (hi j) b
  choose B hB hc using hs
  have hz : twice A ⊆ T := biUnion_subset.mpr fun j _ => inter_subset_left.trans (ht j)
  have hbt (j) : B j ⊆ T := (hB j).trans (sdiff_subset.trans (ht j))
  have hf (i) : (univ.filter fun j => i ∈ B j).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro j k hj hk
    obtain ⟨_,hj⟩ := mem_sdiff.mp (hB j (mem_filter.mp hj).2)
    have hk := (mem_sdiff.mp (hB k (mem_filter.mp hk).2)).1
    by_contra hne
    exact hj (mem_biUnion.mpr ⟨k,mem_erase.mpr ⟨Ne.symm hne,mem_univ _⟩,hk⟩)
  exact Nat.not_succ_le_self _ (range_sensitive B hS hr hz hbt hv hc hf hJ.le)

end LogRank.MixedAnd.Private
