module
public import LogRank.PPTLimitMany.Product
public import LogRank.PPTLimitMany.Ensemble

/-! The spectator and one-site marginals of finite mixtures, and their positive-weight representations. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open scoped MatrixOrder

namespace Correction
open Sites

variable {A X : Type} {B R S : X → Type}
    [Fintype A] [Fintype X] [DecidableEq X] [∀ j, Fintype (B j)]
    [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]

variable {Y : Type} [Fintype Y] (μ : Law Y) (α : Y → State A) (β : ∀ j, Y → State (B j))

def family (R : X → Type) [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)] :=
  mean μ (fun y => productState R (α y) (fun j => β j y))

lemma family_mem : (family μ α β R).A ∈ convexHull ℝ (powers A B R) := by
  exact (convex_convexHull ℝ (powers A B R)).sum_mem (w := μ)
    (z := fun y => power R (α y) (fun j => β j y))
    (fun y _ => μ.nn y) μ.total (fun y _ =>
      subset_convexHull ℝ _ ⟨(α y,fun j => β j y),rfl⟩)

lemma family_left : (family μ α β R).leftMarg = mean μ α := by
  change (family μ α β R).retain (Equiv.refl _) = _
  rw [family,mean_retain]
  exact congrArg _ (funext fun y => power_left _ _)

lemma family_right (j : X) (s : R j) :
    (Sites.one (family μ α β R) j s).rightMarg = mean μ (β j) := by
  change (Sites.one (family μ α β R) j s).retain (Equiv.prodComm _ _) = _
  rw [Sites.one,family,mean_retain,mean_retain]
  exact congrArg _ (funext fun y => power_right _ _ j s)

lemma representation {M : Mat (System A B R)} (hm : M ∈ convexHull ℝ (powers A B R)) :
    ∃ (Y : Type) (_ : Fintype Y) (μ : Law Y) (α : Y → State A)
      (β : ∀ j, Y → State (B j)), (∀ y, 0 < μ y) ∧ (family μ α β R).A = M := by
  obtain ⟨Y,fy,z,w,hz,_,hw,hs,hM⟩ := eq_pos_convex_span_of_mem_convexHull hm
  let ρ : Law Y := ⟨w,fun y => (hw y).le,hs⟩
  have h (y : Y) : ∃ p : State A × (∀ j, State (B j)), power R p.1 p.2 = z y :=
    hz ⟨y,rfl⟩
  choose p hp using h
  refine ⟨Y,fy,ρ,fun y => (p y).1,fun j y => (p y).2 j,hw,?_⟩
  exact Eq.trans (sum_congr rfl (fun y _ => congrArg (w y • ·) (hp y))) hM

end Correction

end LogRank.PPT
