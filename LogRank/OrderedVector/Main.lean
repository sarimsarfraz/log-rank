module
public import LogRank.OrderedVector.Spec
public import LogRank.Ordered.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Displacement vectors via one scalar projection

Only the finite set of final displacements needs to be separated.
The number of heights on any individual path can only decrease
under projection. This works even in an infinite-dimensional space.
-/
@[expose] public section
noncomputable section
namespace LogRank.Ordered
open Finset
open scoped Classical

variable {X Y V : Type} [AddCommGroup V]

section Projection
variable (K : Type) [Field K] [Infinite K] [Module K V]

lemma nonzero_on (S : Finset V) : ∃ L : V →ₗ[K] K, ∀ x ∈ S, x ≠ 0 → L x ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,fun x hx => (notMem_empty _ hx).elim⟩
  | @insert x S _ ih =>
    obtain ⟨L,hL⟩ := ih
    by_cases hx : x = 0 ∨ L x ≠ 0
    · refine ⟨L,fun y hy h => ?_⟩
      rcases mem_insert.mp hy with rfl|hy
      · exact hx.resolve_left h
      exact hL _ hy h
    push Not at hx
    obtain ⟨P,hP⟩ := Module.Projective.exists_dual_ne_zero K hx.1
    obtain ⟨a,ha⟩ := (insert 0 (S.image fun y => -L y / P y)).exists_notMem
    rw [mem_insert,not_or] at ha
    refine ⟨L + a • P,fun y hy h => ?_⟩
    rw [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    rcases mem_insert.mp hy with rfl|hy
    · rw [hx.2,zero_add]
      exact mul_ne_zero ha.1 hP
    by_cases hp : P y = 0
    · rw [hp,mul_zero,add_zero]
      exact hL y hy h
    intro he
    exact ha.2 (mem_image.mpr ⟨y,hy,(div_eq_iff hp).mpr (neg_eq_of_add_eq_zero_right he)⟩)

theorem separate (S : Finset V) : ∃ L : V →ₗ[K] K, Set.InjOn L S := by
  obtain ⟨L,hL⟩ := nonzero_on K ((S ×ˢ S).image fun p => p.1 - p.2)
  refine ⟨L,fun x hx y hy he => ?_⟩
  by_contra hn
  have ht := hL (x-y) (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩) (sub_ne_zero.mpr hn)
  exact ht (by rw [map_sub,he,sub_self])

end Projection

variable [Module ℝ V]

lemma decode [Fintype X] [Fintype Y] (f : X → Y → V) :
    ∃ (L : V →ₗ[ℝ] ℝ) (g : ℝ → V), ∀ x y, g (L (f x y)) = f x y := by
  obtain ⟨L,hL⟩ := separate ℝ ((univ : Finset (X × Y)).image fun p => f p.1 p.2)
  exact ⟨L,_,fun x y => hL.leftInvOn_invFunOn
    (show f x y ∈ _ from mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩)⟩

theorem vector_sums (h : OrderedSums) : VectorSums := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  intro X Y V _ _ _ _ m c k s h0 hs hk
  obtain ⟨L,g,hg⟩ := decode (s m)
  let t (i : ℕ) (x : X) (y : Y) := L (s i x y)
  have ht : Steps t m c := by
    intro i hi
    simpa only [t,map_sub] using (hs i hi).map (fun z _ => L z)
  have hh : FewHeights t univ univ 0 m k := by
    intro x _ y _
    have h' := card_image_le (s := (Icc 0 m).image fun i => s i x y) (f := L)
    rw [image_image] at h'
    exact h'.trans (hk x y)
  have hp := hC m c k t (fun x y => by simp [t,h0]) ht hh
  simpa only [t,hg] using hp.map (fun a _ => g a)

end LogRank.Ordered
