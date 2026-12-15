module
public import LogRank.Heat.ShortSpec

/-!
# A symmetric step for an arbitrary input law

The two laws enter the information argument separately. The coupling
and the no-fold hypothesis use the original law throughout.
-/

@[expose] public section
noncomputable section
namespace LogRank.Heat
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G] (η : Law G)

/-- Average the two orientations of a random step. -/
def symmetrize : Law G where
  mass a := (η a + η (-a)) / 2
  nn _ := div_nonneg (add_nonneg (η.nn _) (η.nn _)) zero_le_two
  total := by
    have he : ∑ a, η (-a) = 1 := (Equiv.sum_comp (Equiv.neg G) η).trans η.total
    rw [← sum_div,sum_add_distrib,he,η.total]
    norm_num

theorem symmetrize_neg (a : G) : symmetrize η (-a) = symmetrize η a := by
  change (η (-a) + η (- -a))/2 = (η a + η (-a))/2
  rw [neg_neg,add_comm]

theorem symmetrize_dom (a : G) : η a ≤ 2 * symmetrize η a := by
  change η a ≤ 2 * ((η a + η (-a))/2)
  linarith [η.nn (-a)]

theorem symmetrize_support {K d : ℝ} {S : Finset G} (hK : 2 ≤ K)
    (hs : ∀ x, 0 < η x → x ∈ S) (hc : (S.card:ℝ) ≤ K^d) :
    ∃ T : Finset G, (∀ x, 0 < symmetrize η x → x ∈ T) ∧ (T.card:ℝ) ≤ K^(d+1) := by
  let T := S ∪ S.image (fun x => -x)
  refine ⟨T,?_,?_⟩
  · intro x hx
    change 0 < (η x + η (-x))/2 at hx
    rw [mem_union]
    by_cases ha : 0 < η x
    · exact Or.inl (hs _ ha)
    exact Or.inr (mem_image.mpr ⟨-x,hs _ (by linarith),neg_neg _⟩)
  have hp : 0 < K := lt_of_lt_of_le (by norm_num) hK
  have ht : T.card ≤ S.card + S.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  rw [rpow_add hp,rpow_one]
  calc
    _ ≤ (S.card:ℝ) + S.card := by exact_mod_cast ht
    _ ≤ K^d * 2 := by linarith
    _ ≤ K^d * K := mul_le_mul_of_nonneg_left hK (by positivity)

end LogRank.Heat
