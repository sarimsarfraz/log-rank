module
public import LogRank.Restriction

/-! Elementary bounds for the Fourier algebra norm. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace LogRank
variable {G : Type} [AddCommGroup G] [Fintype G]

def spectralNorm (f : G → Bool) : ℝ := ∑ s : AddChar G ℂ, ‖coeff f s‖

lemma spectralNorm_eq (f : G → Bool) :
    spectralNorm f = ∑ s ∈ support f, ‖coeff f s‖ := by
  symm
  exact sum_filter_of_ne fun s _ hs => norm_ne_zero_iff.mp hs

lemma spectralNorm_one_le (f : G → Bool) : 1 ≤ spectralNorm f := by
  have h := norm_sum_le univ (fun s : AddChar G ℂ => coeff f s * s 0)
  rw [← fourier_inversion_full] at h
  simpa [spectralNorm] using h

lemma spectralNorm_le_sparsity (f : G → Bool) : spectralNorm f ≤ sparsity f := by
  rw [spectralNorm_eq]
  calc
    _ ≤ ∑ _s ∈ support f, (1 : ℝ) := by
      refine sum_le_sum fun s _ => ?_
      have h := single_le_sum (s := univ) (f := fun t => ‖coeff f t‖ ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ s)
      rw [parseval] at h
      nlinarith
    _ = _ := by simp [sparsity]

lemma spectralNorm_slice_le (f : G → Bool) (H : AddSubgroup G) (a : G) :
    spectralNorm (slice f H a) ≤ spectralNorm f := by
  rw [spectralNorm, spectralNorm_eq f, ← sum_fiberwise (support f) (res H)]
  refine sum_le_sum fun t _ => ?_
  rw [coeff_slice]
  simpa only [norm_mul, AddChar.norm_apply, mul_one] using
    norm_sum_le ((support f).filter fun s => res H s = t) (fun s => coeff f s * s a)

end LogRank
