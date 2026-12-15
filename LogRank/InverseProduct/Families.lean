module
public import LogRank.InverseProduct.FamiliesSpec
public import LogRank.InverseProduct.Stretched
public import LogRank.Alphabet.Closure
public import LogRank.SimpleDegree.Exceptional.Protocol
public import LogRank.TwoThirds

/-! All structural requirements apply to the individual maximal groups. -/
@[expose] public section
noncomputable section
namespace LogRank.InverseProduct
open Finset
open scoped Classical Pointwise


open Real

theorem solvable_maximal (hr : Reduction) : SolvableMaximal := by
  intro S _ _ _ _ h f
  apply stretched_local hr (by norm_num : (1:ℝ) ≤ 10^17) _ f
  intro e φ
  let _ := h e
  exact solvable_two_thirds _ φ

theorem structural_maximal (hr : Reduction) : StructuralMaximal := by
  intro S _ _ _ _ h f
  exact stretched_local hr (by norm_num : (1:ℝ) ≤ 10^23)
    (fun e => structural_two_thirds _ ((h e).prod (h e))) f

theorem concrete_maximal (hr : Reduction) : ConcreteMaximal := by
  intro S _ _ _ _ h f
  exact stretched_local hr (by norm_num : (1:ℝ) ≤ 10^23)
    (fun e => concrete_two_thirds _ ((h e).prod (h e))) f

theorem stretched_of_classification (hr : Reduction) (h : ConcreteClassification) :
    Stretched :=
  stretched_of_group hr (finite_group_of_concrete_classification h)

end LogRank.InverseProduct
