module

public import LogRank.MultiplicativeWalk.TraceSpec
public import LogRank.MultiplicativeWalk.Reduce

/-!
# Rank of a sum of kernels of restrictions
-/

@[expose] public section
noncomputable section
namespace LogRank.MultiplicativeWalk
open Finset Module
open scoped Classical

variable {I X Y : Type}

namespace Traces
open Fractional Real
variable {W Z : Submodule ℝ (X → ℝ)} {S A : Finset X} {T : Finset Y}
  {g : X → Bool} {f : X → Y → Bool} {k N d L n B : ℕ} {R : Fin k → Finset X}
  {δ : ℝ}

lemma cut_cut (W : Submodule ℝ (X → ℝ)) (ha : A ⊆ S) :
    cut (cut W S) A = cut W A := by
  have he : (mask A).comp (mask S) = mask A := by
    ext u x
    change (if x ∈ A then if x ∈ S then u x else 0 else 0) = _
    by_cases hx : x ∈ A
    · exact (ite_eq_left hx).trans ((ite_eq_left (ha hx)).trans (ite_eq_left hx).symm)
    exact (ite_eq_right hx).trans (ite_eq_right hx).symm
  unfold cut
  rw [← Submodule.map_comp,he]

def combine (V : Submodule ℝ (X → ℝ)) (R : Fin k → Finset X) :
    ((i : Fin k) → vanish V (R i)) →ₗ[ℝ] (X → ℝ) where
  toFun w := ∑ i, (w i).val
  map_add' u v := by simp [sum_add_distrib]
  map_smul' c u := by simp [Finset.smul_sum]

lemma Decomposition.fits (h : Decomposition W A g R) :
    Fits A (cut W A) (fun x => sign (g x)) := by
  obtain ⟨w,hw,he⟩ := h
  exact (show Fits A W (fun x => sign (g x)) from
    ⟨∑ i, w i,W.sum_mem (fun i _ => (hw i).1),fun x hx => by simp only [Finset.sum_apply,he x hx]⟩).project
      Subset.rfl

lemma Decomposition.combined (h : Decomposition W A g R) (ha : ∀ i, R i ⊆ A) :
    Fits A (combine (cut W A) R).range (fun x => sign (g x)) := by
  obtain ⟨w,hw,he⟩ := h
  have hm (i) : mask A (w i) ∈ vanish (cut W A) (R i) := by
    refine mem_vanish (Submodule.mem_map.mpr ⟨_,(hw i).1,rfl⟩) (fun x hx => ?_)
    exact (ite_eq_left (ha i hx)).trans ((hw i).2 x hx)
  let u (i) : vanish (cut W A) (R i) := ⟨_,hm i⟩
  refine ⟨_,LinearMap.mem_range_self _ u,fun x hx => ?_⟩
  change (∑ i, mask A (w i)) x = _
  simp only [Finset.sum_apply,← he x hx]
  exact sum_congr rfl (fun i _ => ite_eq_left hx)

variable [Fintype X]

lemma dim_mono (W : Submodule ℝ (X → ℝ)) (ha : A ⊆ S) : dim W A ≤ dim W S := by
  unfold dim
  rw [← cut_cut W ha]
  exact Submodule.finrank_map_le _ _

lemma combined_bound (ha : ∀ i, R i ⊆ A)
    (hr : ∀ i, (1-δ)*dim W A < dim W (R i)) :
    (finrank ℝ (combine (cut W A) R).range : ℝ) ≤ k*δ*dim W A := by
  have he := LinearMap.finrank_range_le (combine (cut W A) R)
  rw [finrank_pi_fintype] at he
  apply (Nat.cast_le (α := ℝ) |>.mpr he).trans
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ : Fin k, δ * dim W A := by
      refine sum_le_sum fun i _ => ?_
      have h := vanishing_bound (cut W A) (R i)
      rw [cut_cut _ (ha i)] at h
      have hc : (dim W (R i):ℝ) + finrank ℝ (vanish (cut W A) (R i)) ≤ dim W A := by
        exact_mod_cast h
      linarith only [hr i,hc]
    _ = _ := by simp [mul_assoc]

theorem named (ht : Terminal (k*δ*d) B) (hd : dim W A ≤ d) (hδ : 0 < δ)
    (ha : ∀ i, R i ⊆ A) (hr : ∀ i, (1-δ)*dim W A < dim W (R i))
    (hp : ∀ y ∈ T, Decomposition W A (fun x => f x y) R) :
    On f A T B := by
  have he := rank_le (S := A) (V := (combine (cut W A) R).range)
    (fun (x : X) (y : T) => sign (f x y.val)) (fun y => (hp _ y.property).combined ha)
  have hh := (combined_bound ha hr).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hd) (show 0 ≤ k*δ by positivity))
  exact lift_on (ht _ ((Nat.cast_le.mpr he).trans hh))

#print axioms named

end Traces

end LogRank.MultiplicativeWalk
