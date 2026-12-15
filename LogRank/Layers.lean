module
public import LogRank.Layers.Principle
public import LogRank.Charts

/-!
# The finite group theorem conditional on a simple order estimate

All choices of constants are uniform in the group. The group-theoretic
hypotheses are defined separately in SimpleOrderSpec.
-/
@[expose] public section
noncomputable section
namespace LogRank
open AltChart GroupEntropy Layers Charts Real
open scoped Classical Matrix

namespace Layers

def uniform (c : ℕ) : ℕ := max (2+(40962+1)) c

lemma degree_scale {d : ℕ} (hd : 0 < d) (c : ℕ) :
    d^(2+(40962+1)) ≤ (2*d)^(uniform c) := by
  have h : d ≤ 2*d := by omega
  exact (pow_le_pow_left₀ (Nat.zero_le _) h _).trans
    (pow_le_pow_right₀ (hd.trans_le h) (le_max_left _ _))

lemma standard {d c : ℕ} (hd : 0 < d) : (L d)^c ≤ (L d)^(uniform c) :=
  pow_le_pow_right₀ (one hd) (le_max_right _ _)

end Layers

theorem polynomial_charts_of_simple_order (hs : SimpleOrderBound) : PolynomialCharts := by
  obtain ⟨c,hc⟩ := dichotomy hs
  refine ⟨uniform (exponent c),?_⟩
  intro P ι _ _ _ _ _ ρ hi hu
  let U : URep P ι := ⟨ρ,hu⟩
  have hd := Fintype.card_pos (α := ι)
  obtain ⟨Γ,_,_,a,ha,hb,W,hw,hW⟩ := charts U hi (hc _ hd)
  exact ⟨Γ,inferInstance,inferInstance,a,W,ha,hb.mono (standard hd),hw,
    hW.trans (degree_scale hd _)⟩

theorem finite_group_of_simple_order (hs : SimpleOrderBound) : FiniteGroupTwoThirds :=
  finite_group_of_charts (polynomial_charts_of_simple_order hs)

theorem finite_group_of_quadratic_order (hs : SimpleOrderQuadratic) : FiniteGroupTwoThirds :=
  finite_group_of_simple_order (quadratic hs)

end LogRank
