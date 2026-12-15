module
public import LogRank.PPTLimit.Full
public import LogRank.PPTLimit.Support

/-!
# Universal coupling without positivity assumptions
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Limit

theorem limit_universal (h : PositiveUniversal) : Universal := by
  intro X I _ _ _ μ ρ m hm
  obtain ⟨p,hp,hi,hs⟩ := on_full_support h (restricted μ) (fun x => ρ x.val)
    m hm (fun x => x.property)
  refine ⟨expand μ p,expand_coupling μ p hp,?_,?_⟩
  · rw [expand_info,← restricted_holevo μ ρ]
    exact hi
  intro J _ _ σ T ht
  rw [expand_E,← restricted_holevo μ σ,← restricted_E μ (fun x => score T (ρ x) (σ x))]
  exact hs (fun x => σ x.val) T ht

end LogRank.PPT

