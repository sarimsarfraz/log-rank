module
public import LogRank.Heat.Noise
public import LogRank.Heat.Posterior

/-!
# Total variation and finite labelled transitions

All entropies and logarithms in this module use natural units. The
two labels have prescribed individual laws. They may be dependent
on each other and on the target.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {Ω G : Type} [Fintype Ω] [Fintype G]

def tv (p q : Law G) : ℝ := (∑ x, |p x - q x|) / 2

theorem tv_nonneg (p q : Law G) : 0 ≤ tv p q :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem tv_comm (p q : Law G) : tv p q = tv q p := by
  unfold tv
  simp only [abs_sub_comm (p _) (q _)]

theorem tv_triangle (p q r : Law G) : tv p r ≤ tv p q + tv q r := by
  rw [tv, tv, tv, ← add_div, ← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => abs_sub_le _ _ _) (by norm_num)

variable [AddCommGroup G]

theorem tv_shift (ν : Law G) (x y : G) :
    tv ν (ν.shift (y - x)) = tv (ν.shift x) (ν.shift y) := by
  unfold tv
  rw [← (Equiv.subRight x).sum_comp (fun z => |ν z - ν.shift (y - x) z|)]
  simp only [shift_apply, Equiv.subRight_apply, sub_sub_sub_cancel_right]

namespace Hidden

/-- A single transition out of x. -/
structure Move (P Q : Law G) (x : G) (μ : Law Ω) (Y a b : Ω → G) : Prop where
  left : μ.push a = P
  right : μ.push b = Q
  step : ∀ w, 0 < μ w → Y w - x = b w - a w

end Hidden
end LogRank.Interaction
