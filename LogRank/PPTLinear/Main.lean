module
public import LogRank.PPTLinear.Limit

/-!
# A universal symmetric coupling and its infinitesimal estimate
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Weighted Limit

theorem linear_universal : LinearUniversal := by
  intro X I _ _ _ μ ρ m hm
  obtain ⟨p,hp,hi,hs⟩ := path (restricted μ) (fun x => ρ x.val)
    m hm (fun x => x.property)
  refine ⟨expand μ p,expand_coupling μ p hp,?_,?_,?_⟩
  · rw [expand_info,← restricted_holevo μ ρ]
    exact hi
  · intro J _ _ σ T B ht
    rw [expand_E,← restricted_holevo μ σ,← restricted_E μ (fun x => score T (ρ x) (σ x))]
    exact hs.directional (restrict_directional ht)
  intro J _ _ τ ht H hH T B hT
  rw [expand_E,← Linear.restricted_variance μ τ H,
    ← restricted_E μ (fun x => linearScore T (ρ x) (H x))]
  rw [← restricted_mean μ ρ] at hT
  have he := Linear.path_linear hs ht (H:=fun x => H x.val) (fun x => hH x.val) hT
  unfold Linear.difference at he
  exact he

end LogRank.PPT

#print axioms LogRank.PPT.linear_universal
