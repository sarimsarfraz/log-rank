module
public import LogRank.PPTSites.Density
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Compact convex hulls in finite dimensions via finite convex combinations. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C D I J K L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]


section
variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]

def probabilityVector (n : ℕ) : Set (Fin n → ℝ) :=
  Set.Icc 0 1 ∩ {w | ∑ i, w i = 1}

def weightedImage (s : Set E) (n : ℕ) : Set E :=
  (fun x : (Fin n → ℝ) × (Fin n → E) => ∑ i, x.1 i • x.2 i) ''
    (probabilityVector n ×ˢ Set.univ.pi (fun _ => s))

lemma probabilityVector_compact (n : ℕ) : IsCompact (probabilityVector n) :=
  isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

omit [FiniteDimensional ℝ E] in
lemma weightedImage_compact {s : Set E} (hs : IsCompact s) (n : ℕ) :
    IsCompact (weightedImage s n) := by
  apply ((probabilityVector_compact n).prod (isCompact_univ_pi fun _ => hs)).image
  fun_prop

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma weightedImage_union (s : Set E) :
    convexHull ℝ s = ⋃ n ∈ Set.Iic (Module.finrank ℝ E + 1), weightedImage s n := by
  ext x
  constructor
  · intro hx
    obtain ⟨ι,fi,z,w,hz,hi,hw,hs,hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
    let e := (Fintype.equivFin ι).symm
    have hc : Fintype.card ι ≤ Module.finrank ℝ E + 1 :=
      hi.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
    apply Set.mem_iUnion₂.mpr
    refine ⟨Fintype.card ι,hc,⟨w ∘ e,z ∘ e⟩,⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
    · exact fun i => (hw (e i)).le
    · intro i
      exact (single_le_sum (f := w) (fun j _ => (hw j).le) (mem_univ (e i))).trans_eq hs
    · exact (Equiv.sum_comp e w).trans hs
    · exact fun i _ => hz (Set.mem_range_self (e i))
    · exact (Equiv.sum_comp e (fun i => w i • z i)).trans hx
  · intro hx
    obtain ⟨n,_,⟨w,z⟩,⟨⟨⟨hn,_⟩,hs⟩,hz⟩,rfl⟩ := Set.mem_iUnion₂.mp hx
    exact (convex_convexHull ℝ s).sum_mem (w := w) (z := z) (fun i _ => hn i) hs
      (fun i _ => subset_convexHull ℝ s (hz i (Set.mem_univ i)))

lemma compact_convexHull {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  rw [weightedImage_union]
  exact (Set.finite_Iic _).isCompact_biUnion fun n _ => weightedImage_compact hs n

lemma extreme_subset_hull [T2Space E] [LocallyConvexSpace ℝ E] {s t : Set E}
    (hs : IsCompact s) (hc : Convex ℝ s) (ht : IsCompact t) (he : s.extremePoints ℝ ⊆ t) :
    s ⊆ convexHull ℝ t := by
  rw [← closure_convexHull_extremePoints hs hc]
  exact closure_minimal (convexHull_mono he) (compact_convexHull ht).isClosed

end

end LogRank.PPT
