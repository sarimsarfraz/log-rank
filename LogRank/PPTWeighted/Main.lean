module
public import LogRank.PPTWeighted.Directional

/-!
# Universal coupling with directional costs
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Weighted Limit

theorem directional_universal : DirectionalUniversal := by
  intro X I _ _ _ μ ρ m hm
  obtain ⟨p,hp,hi,hs⟩ := path (restricted μ) (fun x => ρ x.val)
    m hm (fun x => x.property)
  refine ⟨expand μ p,expand_coupling μ p hp,?_,?_⟩
  · rw [expand_info,← restricted_holevo μ ρ]
    exact hi
  intro J _ _ σ T B ht
  rw [expand_E,← restricted_holevo μ σ,← restricted_E μ (fun x => score T (ρ x) (σ x))]
  exact hs.directional (restrict_directional ht)

end LogRank.PPT

#print axioms LogRank.PPT.directional_universal
