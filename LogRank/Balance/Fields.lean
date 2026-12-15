module
public import LogRank.MonoidRows.Increment

/-!
# The finite entropy potential

We average the gradient of the entropy of a convolution power at a
mixture of two laws. The centering by the preceding entropy is constant
in the letter, so makes no contribution along the probability simplex.
-/
@[expose] public section
noncomputable section
namespace LogRank.Balance
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {M : Type} [Fintype M] [AddCommMonoid M]

def avg (N : ℕ) (f : ℕ → ℝ) : ℝ := (∑ i ∈ range N, f i) / (N:ℝ)

def field (θ : Law M) (N : ℕ) (a : M) : ℝ :=
  avg N fun i => (MonoidHeat.walk θ i).E (fun q =>
    -log (MonoidHeat.walk θ (i+1) (a+q))) - (MonoidHeat.walk θ i).H

omit [AddCommMonoid M] in
def blend (p q : Law M) : Law M where
  mass a := (p a + q a) / 2
  nn a := div_nonneg (add_nonneg (p.nn _) (q.nn _)) zero_le_two
  total := by rw [← sum_div,sum_add_distrib,p.total,q.total]; norm_num

omit [AddCommMonoid M] in
@[simp] theorem blend_apply (p q : Law M) (a : M) :
    blend p q a = (p a + q a)/2 := rfl

end LogRank.Balance
