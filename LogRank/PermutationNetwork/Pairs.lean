module
public import LogRank.PermutationNetwork.Run
public import Mathlib.Combinatorics.Hall.Finite

/-!
# Routing across two halves, allowing an unpaired point

The smaller half indexes disjoint pairs. The image of k pairs
contains 2k points. At most one falls outside the destination pairs,
so at least k destination pairs are touched. Hall's theorem then
assigns each source pair a distinct destination pair.
-/

@[expose] public section
noncomputable section
namespace LogRank.PermutationNetwork
open Equiv Finset
open scoped Classical

variable {X : Type} [DecidableEq X]

structure Pairing (S : Finset X) where
  left : Finset X
  sub : left ⊆ S
  size : left.card = S.card / 2
  other : left ↪ X
  mem : ∀ i, other i ∈ S \ left

namespace Pairing

theorem exists_pairing (S : Finset X) : Nonempty (Pairing S) := by
  obtain ⟨B,hB,hc⟩ := exists_subset_card_eq (show S.card / 2 ≤ S.card by omega)
  obtain ⟨C,hC,hc'⟩ := exists_subset_card_eq (show B.card ≤ (S \ B).card by
    rw [card_sdiff_of_subset hB]; omega)
  let e : B ≃ C := Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,hc'])
  exact ⟨⟨B,hB,hc,⟨fun i => (e i).val,Subtype.val_injective.comp e.injective⟩,
    fun i => hC (e i).property⟩⟩

variable {S : Finset X} (D : Pairing S)

def block (i : D.left) := ({i.val,D.other i} : Finset X)

def pairs : List (Finset X) := (univ : Finset D.left).toList.map D.block

lemma distinct (i j : D.left) : i.val ≠ D.other j := fun h =>
  (mem_sdiff.mp (D.mem j)).2 (h ▸ i.property)

lemma card_block (i : D.left) : (D.block i).card = 2 := card_pair (D.distinct i i)

lemma first (i : D.left) : i.val ∈ D.block i := mem_insert_self _ _

lemma disjoint {i j : D.left} (hij : i ≠ j) : Disjoint (D.block i) (D.block j) := by
  rw [disjoint_left]
  intro x hx hy
  simp only [block,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with h|h
  · exact hij (Subtype.ext h)
  · exact D.distinct _ _ h
  · exact D.distinct _ _ h.symm
  · exact hij (D.other.injective h)

lemma ins (i : D.left) : D.block i ⊆ S := by
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · exact D.sub i.property
  rw [mem_singleton.mp hx]
  exact (mem_sdiff.mp (D.mem i)).1

lemma good : Good 2 2 D.pairs := by
  refine ⟨List.pairwise_map.mpr (List.Pairwise.imp (fun h => D.disjoint h)
    (List.nodup_iff_pairwise_ne.mp (nodup_toList _))),fun b hb => ?_⟩
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
  simp [D.card_block]

lemma area_sub : area D.pairs ⊆ S := by
  intro x hx
  obtain ⟨b,hb,hx⟩ := mem_area.mp hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
  exact D.ins i hx

lemma card_blocks (T : Finset D.left) : (T.biUnion D.block).card = 2 * T.card := by
  rw [card_biUnion (fun _ _ _ _ h => D.disjoint h)]
  simp [D.card_block,Nat.mul_comm]

lemma spare : (S \ univ.biUnion D.block).card ≤ 1 := by
  have hS : univ.biUnion D.block ⊆ S := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact D.ins i hi
  rw [card_sdiff_of_subset hS,D.card_blocks,card_univ,Fintype.card_coe,D.size]
  omega

variable [Fintype X] {σ : Perm X}

theorem matching (hs : ∀ x ∈ S, σ x ∈ S) :
    ∃ j : Perm D.left, ∀ i : D.left, ∃ x ∈ D.block i, σ x ∈ D.block (j i) := by
  let N (i : D.left) := univ.filter (fun j => ∃ x ∈ D.block i, σ x ∈ D.block j)
  have hN (T : Finset D.left) : T.card ≤ (T.biUnion N).card := by
    have h : (T.biUnion D.block).map σ.toEmbedding ⊆
        (T.biUnion N).biUnion D.block ∪ (S \ univ.biUnion D.block) := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
      change σ x ∈ _
      apply mem_union.mpr
      by_cases hh : σ x ∈ univ.biUnion D.block
      · obtain ⟨j,_,hj⟩ := mem_biUnion.mp hh
        exact Or.inl (mem_biUnion.mpr ⟨j,mem_biUnion.mpr
          ⟨i,hi,mem_filter.mpr ⟨mem_univ _,x,hx,hj⟩⟩,hj⟩)
      exact Or.inr (mem_sdiff.mpr ⟨hs x (D.ins i hx),hh⟩)
    have he := (card_le_card h).trans (card_union_le _ _)
    rw [card_map,D.card_blocks,D.card_blocks] at he
    have h₀ := D.spare
    omega
  obtain ⟨j,hj,he⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hN
  exact ⟨Equiv.ofBijective j (Finite.injective_iff_bijective.mp hj),
    fun i => (mem_filter.mp (he i)).2⟩


lemma orient_list (v : D.left → X) (hv : ∀ i, v i ∈ D.block i)
    (L : List D.left) (hL : L.Nodup) :
    ∃ τ : Perm X, free (L.map D.block) τ ∧ ∀ i ∈ L, τ i.val = v i := by
  induction L with
  | nil => exact ⟨1,Runs.nil,by simp⟩
  | cons i L ih =>
    obtain ⟨hnot,hn⟩ := List.nodup_cons.mp hL
    obtain ⟨τ,ht,h⟩ := ih hn
    have hswap : (swap i.val (v i)).support ⊆ D.block i := by
      by_cases he : i.val = v i
      · simp [he]
      rw [Perm.support_swap he]
      exact insert_subset (D.first i) (singleton_subset_iff.mpr (hv i))
    refine ⟨swap i.val (v i) * τ,Runs.cons ⟨trivial,hswap⟩ ht,fun j hj => ?_⟩
    rw [Perm.mul_apply]
    rcases List.mem_cons.mp hj with rfl|hj
    · rw [outside ht.support,swap_apply_left]
      intro hx
      obtain ⟨b,hb,hx⟩ := mem_area.mp hx
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hb
      exact disjoint_left.mp (D.disjoint (fun he : j = k => hnot (he.symm ▸ hk))) (D.first _) hx
    rw [h j hj]
    exact outside hswap (disjoint_right.mp (D.disjoint (fun he : i = j => hnot (he.symm ▸ hj))) (hv j))

theorem orient (v : D.left → X) (hv : ∀ i, v i ∈ D.block i) :
    ∃ τ : Perm X, free D.pairs τ ∧ ∀ i : D.left, τ i.val = v i := by
  obtain ⟨τ,hτ,he⟩ := D.orient_list v hv univ.toList (nodup_toList _)
  exact ⟨τ,hτ,fun i => he i (mem_toList.mpr (mem_univ _))⟩

/-- Forward and backward switches turn the middle permutation into
one preserving both halves. The slot locations are fixed by D. -/
theorem route (hs : σ.support ⊆ S) :
    ∃ a w b : Perm X, free D.pairs a ∧ free D.pairs b ∧ w.support ⊆ S ∧
      (∀ x, w x ∈ D.left ↔ x ∈ D.left) ∧ σ = a * w * b := by
  obtain ⟨j,hj⟩ := D.matching (σ := σ) (fun x => (Perm.isInvariant_of_support_le hs x).mpr)
  choose v hv hv' using hj
  obtain ⟨c,hc,he⟩ := D.orient v hv
  obtain ⟨a,ha,hf⟩ := D.orient (fun i => σ (v (j.symm i))) (fun i => by
    simpa only [j.apply_symm_apply] using hv' (j.symm i))
  let w := a⁻¹ * σ * c
  have hw (i : D.left) : w i.val = (j i).val := by
    simp only [w,Perm.mul_apply,he]
    apply a.injective
    simp [hf]
  refine ⟨a,w,c⁻¹,ha,free_inv hc D.good.disjoint,
    supported_same (supported_same (supported_inv (ha.support.trans D.area_sub)) hs)
      (hc.support.trans D.area_sub),fun x => ?_,?_⟩
  · constructor
    · intro h
      let y : D.left := ⟨w x,h⟩
      have eq : w (j.symm y).val = w x := by rw [hw,j.apply_symm_apply]
      exact w.injective eq ▸ (j.symm y).property
    exact fun h => hw ⟨x,h⟩ ▸ (j ⟨x,h⟩).property
  unfold w
  simp [mul_assoc]

end Pairing
end LogRank.PermutationNetwork
