module

public import LogRank.GroupFourier.Budget
public import LogRank.GroupInverse
public import LogRank.GroupProtocol

/-!
# Communication for finite-group products

The uniform theorem can be used with any complete table. The intrinsic
version uses the maximum over all active irreducible matrix representations.
-/
public section
open scoped Classical
namespace LogRank

open GroupBranch GroupEntropy

theorem group_bound : GroupProtocolBound Controlled :=
  group_protocol_of_cosets inherited (cheap group_inverse)

theorem finite_group : FiniteGroupBound := by
  intro ε hε
  obtain ⟨C,hc,h⟩ := group_bound ε hε
  refine ⟨C,hc,?_⟩
  intro G _ _ f
  exact h (imageParameter f) (parameter_one f) G f
    ⟨Fin (tableSize G), inferInstance, unitaryTable G, parameter_images (unitaryTable G) f⟩

end LogRank
