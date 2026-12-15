module
public import LogRank.DyadicSquare.Omission

/-!
# Replacing nearly unit coefficients and deleting the rest

A single application of the weighted estimate handles both errors.
-/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

variable {p w : Law G} {N : ℕ} {B : ℝ} {u v : G → ℝ}

def cutScale (x : ℝ) : ℝ := if |x-1| ≤ 1/2 then (1-x)/x else -1

lemma cutScale_eq (x s t : ℝ) :
    (if |x-1| ≤ 1/2 then s*t else 0) - x*s*t = x*s*t*cutScale x := by
  unfold cutScale
  split
  · next h =>
    have hx : 0 < x := by linarith [(abs_le.mp h).1]
    field_simp
  · ring

lemma far_sq {x : ℝ} (h : 1/2 < |x-1|) : 1 ≤ 4 * (x-1)^2 := by
  simpa only [sq_abs] using (show 1 ≤ 4 * |x-1|^2 by nlinarith)

lemma cutScale_sq (x : ℝ) : cutScale x ^ 2 ≤ 4 * (x-1)^2 := by
  unfold cutScale
  split
  · next h =>
    have hx : 1/2 ≤ x := by linarith [(abs_le.mp h).1]
    have hx' : 0 < x := by linarith
    rw [div_pow, div_le_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_left (show 1 ≤ 4*x^2 by nlinarith) (sq_nonneg (x-1))
    linarith
  · next h => simpa using far_sq (lt_of_not_ge h)

def defect (p w : Law G) (N : ℕ) : ℝ :=
  (tilt p w N).E fun b => (tilt p w N).E fun a => (k w N a b - 1)^2

theorem far_mass (p w : Law G) (N : ℕ) :
    pairMass (tilt p w N) (fun a b => 1/2 < |k w N a b - 1|) ≤ 4 * defect p w N := by
  unfold pairMass defect
  rw [← E_mul_left]
  refine E_mono _ fun b _ => ?_
  rw [← E_mul_left]
  refine E_mono _ fun a _ => ?_
  split
  · exact far_sq ‹_›
  · positivity

lemma cutScale_average (p w : Law G) (N : ℕ) :
    (tilt p w N).E (fun b => (tilt p w N).E fun a => cutScale (k w N a b)^2) ≤
      4 * defect p w N := by
  unfold defect
  rw [← E_mul_left]
  refine E_mono _ fun b _ => ?_
  rw [← E_mul_left]
  exact E_mono _ fun a _ => cutScale_sq _

lemma shortList_sum (hu : ∀ a, u a ^ 2 = tilt p w N a) (h : G) :
    (∑ a ∈ shortList p w N h, u a * u (h-a)) =
      ∑ a ∈ univ.filter (fun a => |k w N a (h-a) - 1| ≤ 1/2), u a * u (h-a) := by
  refine sum_subset (fun a ha => mem_filter.mpr ⟨mem_univ _, (mem_shortList.mp ha).2⟩) ?_
  intro a ha hm
  by_contra hne
  have hh := mul_ne_zero_iff.mp hne
  exact hm (mem_shortList.mpr ⟨⟨(amplitude_support hu _).mp hh.1,
    (amplitude_support hu _).mp hh.2⟩, (mem_filter.mp ha).2⟩)

lemma shortList_error (hu : ∀ a, u a ^ 2 = tilt p w N a)
    (hv : ∀ h, (∑ a, k w N a (h-a) * u a * u (h-a)) = v h) (h : G) :
    (∑ a ∈ shortList p w N h, u a * u (h-a)) - v h =
      ∑ a, k w N a (h-a) * u a * u (h-a) * cutScale (k w N a (h-a)) := by
  rw [shortList_sum hu, ← hv h, sum_filter, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => cutScale_eq _ _ _

theorem SplitBound.truncate (hf : SplitBound p w N B) (hB : 0 < B)
    (hu : ∀ a, u a ^ 2 = tilt p w N a)
    (hv : ∀ h, (∑ a, k w N a (h-a) * u a * u (h-a)) = v h) :
    (∑ h, ((∑ a ∈ shortList p w N h, u a * u (h-a)) - v h)^2) ≤
      B * (4 * defect p w N) := by
  simp_rw [shortList_error hu hv]
  exact (hf.scaled hu (fun a b => cutScale (k w N a b))).trans
    (mul_le_mul_of_nonneg_left (cutScale_average p w N) hB.le)

end LogRank.Dyadic
