module
public import LogRank.PPTLayers.Bundle

/-! Extracting one coordinate from each layer of an independent product. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Sites
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A X T U : Type} {B R S : X → Type}
    [Fintype A] [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]
    [∀ j, Fintype (B j)] [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]
    [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]


def single (β : State (Layer B)) (j : X) : State (B j) :=
  (β.pull (Equiv.piSplitAt j B).symm).leftMarg

def fill (x : Coords B R) (p : Sigma R) (u : Unused B p.1) : Layer B :=
  (Equiv.piSplitAt p.1 B).symm (x p.1 p.2,u)

lemma sum_extract (β : State (Layer B)) (x y : Coords B R) :
    (∑ u : Extras B R, ∏ p, β.A (fill x p (u p)) (fill y p (u p))) =
      ∏ j, ∏ r, (single β j).A (x j r) (y j r) := by
  rw [← Fintype.prod_sum (fun p : Sigma R => fun u : Unused B p.1 =>
    β.A (fill x p u) (fill y p u)),Fintype.prod_sigma]
  simp only [single,State.leftMarg_apply,State.pull_apply]
  rfl

lemma extract_power (α : State A) (β : State (Layer B)) :
    reduce (chooseLayers A B R) (Site.power (Sigma R) α β) =
      power R α (single β) := by
  ext x y
  rw [reduce_apply,power,of_apply,← sum_extract,Finset.mul_sum]
  rfl

lemma extract_hull {M : Mat (A × (Sigma R → Layer B))}
    (h : M ∈ convexHull ℝ (Site.powers A (Layer B) (Sigma R))) :
    reduce (chooseLayers A B R) M ∈ convexHull ℝ (powers A B R) := by
  have hl : IsLinearMap ℝ (reduce (chooseLayers A B R)) := ⟨reduce_add _,reduce_smul _⟩
  have hi : reduce (chooseLayers A B R) '' Site.powers A (Layer B) (Sigma R) ⊆ powers A B R := by
    rintro _ ⟨_,⟨⟨α,β⟩,rfl⟩,rfl⟩
    exact ⟨⟨α,single β⟩,(extract_power α β).symm⟩
  apply convexHull_mono hi
  rw [← hl.image_convexHull]
  exact ⟨M,h,rfl⟩

end LogRank.PPT.Sites
