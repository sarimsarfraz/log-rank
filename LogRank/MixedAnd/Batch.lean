module
public import LogRank.MixedAnd.Residual
public import LogRank.MixedAnd.Cover

/-!
# Batching probes measured against a single node

We use the *initial* frequencies of the batch. Each failed probe
therefore works on its own, without testing any preceding probes.
Success removes one more member of the public difference catalog.
-/
@[expose] public section
noncomputable section
namespace LogRank.MixedAnd
open Finset MixedSampling
open scoped Classical

def batchBits (d : ℕ) := d * (t d + 1) + 1
def width (d : ℕ) := 4 * M d
def labels (d : ℕ) := width d * batchBits d

lemma width_pos {d : ℕ} (hd : 1 ≤ d) : 0 < width d := by
  unfold width M
  positivity

namespace Node
variable {I X Y A : Type} [DecidableEq I] {G : Game I X Y A} (N : Node G)

private lemma exhaust (C : ℕ) (F : Finset (Finset I)) (W : Finset I) :
    ∃ D : Finset (Finset I), D.card ≤ F.card ∧
      (∀ u ∈ D, N.L < C * N.freq u) ∧
      ∀ K ∈ F, (K \ (W ∪ D.biUnion id)).Nonempty →
        C * N.freq (K \ (W ∪ D.biUnion id)) ≤ N.L := by
  induction F using Finset.strongInductionOn generalizing W with
  | _ F ih =>
    by_cases h : ∃ K ∈ F, (K \ W).Nonempty ∧ N.L < C * N.freq (K \ W)
    · obtain ⟨K,hK,_,hf⟩ := h
      obtain ⟨D,hD,hh,hr⟩ := ih (F.erase K) (erase_ssubset hK) (W ∪ K \ W)
      refine ⟨insert (K \ W) D,?_,?_,?_⟩
      · exact (card_insert_le ..).trans (Nat.succ_le_of_lt
          (hD.trans_lt (card_lt_card (erase_ssubset hK))))
      · intro u hu
        rcases mem_insert.mp hu with rfl|hu
        · exact hf
        exact hh u hu
      intro u hu
      rw [biUnion_insert,id,← union_assoc]
      by_cases he : u = K
      · subst u
        rintro ⟨i,hi⟩
        obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
        apply False.elim
        apply hn
        apply mem_union_left
        by_cases hw : i ∈ W
        · exact mem_union_left _ hw
        exact mem_union_right _ (mem_sdiff.mpr ⟨hi,hw⟩)
      exact hr u (mem_erase.mpr ⟨he,hu⟩)
    refine ⟨∅,by simp,by simp,?_⟩
    simp only [biUnion_empty,union_empty]
    exact fun K hK hn => le_of_not_gt fun hf => h ⟨K,hK,hn,hf⟩

lemma batch {d : ℕ} (hd : 1 ≤ d) (hc : G.K.card + 1 ≤ 2^d) :
    ∃ D : Finset (Finset I), D.card < 2^batchBits d ∧
      (∀ u ∈ D, N.L < width d * N.freq u) ∧
      Covered G.K G.T (D.biUnion id) (labels d) ∧
      (4 * (N.shift (D.biUnion id)).L ≤ 3 * N.L ∨ (N.shift (D.biUnion id)).Smooth d) := by
  obtain ⟨D,hD,hf,hr⟩ := N.exhaust (width d) (catalog N.S (t d)) ∅
  simp only [empty_union] at hr
  have hs := (Nat.succ_le_succ N.card).trans hc
  have hb : D.card < 2^batchBits d := by
    refine (hD.trans (card_catalog hs _)).trans_lt ?_
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  refine ⟨D,hb,hf,N.cover_batch hf (width_pos hd) hb,or_iff_not_imp_left.mpr ?_⟩
  intro h u hu
  have hn := hu
  obtain ⟨_,_,_,_,_,_,hnu⟩ := hn
  obtain ⟨K,hK,rfl⟩ := N.lift_difference hu
  have he := hr K hK hnu
  have hm := Nat.mul_le_mul_left (width d) (N.shift_freq (D.biUnion id) (K \ D.biUnion id))
  unfold width at hm he
  rw [Nat.mul_assoc] at he
  rw [Nat.mul_assoc,Nat.mul_assoc] at hm
  rw [Nat.mul_assoc]
  omega

end Node
end LogRank.MixedAnd
