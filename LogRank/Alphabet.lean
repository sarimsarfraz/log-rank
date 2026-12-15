module
public import LogRank.Alphabet.Abelian
public import LogRank.Alphabet.Xor
public import LogRank.Alphabet.Closure
public import LogRank.Alphabet.Cover
public import LogRank.Structural
public import LogRank.Layers
public import LogRank.Solvable

/-! Finite ranges, multiplication and ordered subgroup products. -/
public section
namespace LogRank
open Alphabet Products Real
open scoped Classical

lemma solvable_budget : RankBudget SolvableGroups (Alphabet.cost (10^17)) := by
  intro G _ _ hG
  let : Group.IsSolvable G := hG
  exact solvable_two_thirds G

lemma structural_budget : RankBudget StructuralGroups (Alphabet.cost (10^23)) :=
  fun G _ _ hG => structural_two_thirds G hG

theorem structural_cover_two_thirds_on : StructuralCoverTwoThirdsOn := by
  intro G X Y _ _ a c l m t s ha hc f
  obtain ⟨k,hk,h⟩ := budget_cover (cost_mono (by norm_num : (0:ℝ) ≤ 10^23))
    (fun _ => (exp_pos _).le) (OnFactors.closed StructuralFactor) structural_budget ha hc f
  refine ⟨k,hk,?_⟩
  rw [← Nat.cast_pow]
  exact h

theorem structural_cover_two_thirds : StructuralCoverTwoThirds := by
  intro G _ _ l t h f
  rw [two_mul, show 4*l = 2*(l+l) by omega]
  exact structural_cover_two_thirds_on G G G id id l l t t h h f

theorem solvable_alphabet : GroupAlphabet SolvableGroups (10^17) :=
  group_of_sign (by norm_num) solvable_budget

theorem structural_alphabet : GroupAlphabet StructuralGroups (10^23) :=
  group_of_sign (by norm_num) structural_budget

theorem solvable_real_alphabet : RealGroupAlphabet SolvableGroups (10^17) :=
  real_of_complex solvable_alphabet

theorem structural_real_alphabet : RealGroupAlphabet StructuralGroups (10^23) :=
  real_of_complex structural_alphabet

theorem solvable_alphabet_cover : AlphabetCover SolvableGroups (10^17) :=
  Alphabet.cover (by norm_num) solvable_productClosed solvable_budget

theorem structural_alphabet_cover : AlphabetCover StructuralGroups (10^23) :=
  Alphabet.cover (by norm_num) (OnFactors.closed StructuralFactor) structural_budget

theorem solvable_real_alphabet_cover : RealAlphabetCover SolvableGroups (10^17) :=
  real_cover solvable_alphabet_cover

theorem structural_real_alphabet_cover : RealAlphabetCover StructuralGroups (10^23) :=
  real_cover structural_alphabet_cover

theorem alphabets_of_simple_order (h : SimpleOrderBound) : AllGroupAlphabets :=
  all_of_sign (finite_group_of_simple_order h)

theorem alphabets_of_structure (h : SimpleStructure) : AllGroupAlphabets :=
  all_of_sign (finite_group_of_structure h)

end LogRank
