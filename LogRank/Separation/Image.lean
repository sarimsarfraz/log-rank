module
public import LogRank.Separation.Indexed

/-! Separation is preserved under homomorphisms detecting the distinguished element. -/
@[expose] public section
noncomputable section
namespace LogRank.Separation
open Real Finset Subgroup
open scoped Classical Matrix

variable {G S I : Type} [Group G] [Group S]

theorem through [Finite I] [Nonempty I] (H : Subgroup G) [IsMulCommutative H]
    {z : G} (hz : z ∈ H) (p : G →* S) (hne : p z ≠ 1) (g : I → G)
    (ht : ∀ i j, i ≠ j → ∃ t : G, ∃ h ∈ H,
      t * g i = g i * h ∧ t * g j = g j * (h * z))
    (hc : log (Nat.card S:ℝ) ≤ 10^6 * log (2*(Nat.card I:ℝ))^2) : ManySeparated S := by
  refine indexed (H.map p) (p z) (mem_map_of_mem p hz) hne (p ∘ g) ?_ hc
  intro i j hij
  obtain ⟨t,h,hh,hi,hj⟩ := ht i j hij
  refine ⟨p t,p h,mem_map_of_mem p hh,?_,?_⟩
  · simpa only [Function.comp_apply,map_mul] using congrArg p hi
  · simpa only [Function.comp_apply,map_mul] using congrArg p hj

end LogRank.Separation
