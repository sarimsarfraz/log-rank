module
public import LogRank.PPTDual.Spec
public import Mathlib.Topology.Sion

/-! Simultaneous selection by compactness and Sion's finite minimax lemma. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Dual
open Finset
open scoped Classical ComplexConjugate
open PPTStrip

open Set

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- For every continuous convex excess with an analytic certificate,
one point of the original compact set makes the excess nonpositive.
The same point is used for all excesses. -/
theorem simultaneous (K : Set E) (hc : Convex ℝ K) (hk : IsCompact K) (r : ℂ → E)
    (hr : ∀ z : ℂ, z.re = 1/2 → r z ∈ K) :
    ∃ x ∈ K, ∀ f : E → ℝ, Continuous f → ConvexOn ℝ K f →
      Certificate (fun z => f (r z)) 0 → f x ≤ 0 := by
  have hne : K.Nonempty := ⟨_,hr (1/2) (by norm_num)⟩
  let Y := {f : E → ℝ | Continuous f ∧ ConvexOn ℝ K f ∧ Certificate (fun z => f (r z)) 0}
  have hy : Convex ℝ Y := by
    intro f hf g hg a b ha hb _
    refine ⟨(hf.1.const_smul a).add (hg.1.const_smul b),
      (hf.2.1.smul ha).add (hg.2.1.smul hb),?_⟩
    simpa only [mul_zero,zero_add] using! (hf.2.2.scale ha).add (hg.2.2.scale hb)
  by_contra! h
  let U (f : E → ℝ) := {x | 0 < f x}
  have ho : ∀ f ∈ Y, IsOpen (U f) :=
    fun f hf => isOpen_lt continuous_const hf.1
  have hu : K ⊆ ⋃ f ∈ Y, U f := by
    intro x hx
    obtain ⟨f,hf,hc',hf',hp⟩ := h x hx
    exact mem_iUnion₂.mpr ⟨f,⟨hf,hc',hf'⟩,hp⟩
  obtain ⟨S,hS,hfin,hs⟩ := hk.elim_finite_subcover_image ho hu
  have hpos : ∀ x ∈ K, ∃ f ∈ S, 0 < f x := by
    intro x hx
    obtain ⟨f,hf,hp⟩ := mem_iUnion₂.mp (hs hx)
    exact ⟨f,hf,hp⟩
  have hev (x : E) : ConcaveOn ℝ Y (fun f => f x) :=
    ⟨hy,by intros; exact le_rfl⟩
  obtain ⟨f,hf,hall⟩ := Sion.exists_lt_iInf_of_lt_iInf_of_finite
    (Y := Y) (f := fun x g => g x) hne hk
    (fun _ h => h.1.continuousOn.lowerSemicontinuousOn)
    (fun _ h => h.2.1.quasiconvexOn) hy
    (fun x _ => (continuous_apply x).continuousOn.upperSemicontinuousOn)
    (fun x _ => (hev x).quasiconcaveOn) hc hfin hS hpos
  obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn hne hf.1.continuousOn
  have hbad := hf.2.2.bound (c := f x) (fun z hz => hmin (hr z hz))
  exact (hall x hx).not_ge (by simpa using hbad)

end LogRank.PPT.Dual
