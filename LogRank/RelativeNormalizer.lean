module

public import LogRank.RelativeNormalizer.Reduction
public import LogRank.RelativeNormalizer.Linear
public import LogRank.RelativeNormalizer.PrimitivePerm
public import LogRank.RelativeNormalizer.Index

/-!
# A relative normalizer estimate without classification
-/

@[expose] public section
noncomputable section
namespace LogRank.RelativeNormalizer
open GroupEntropy Interaction.Clifford LinearNormalizer Finset Subgroup
open Chief Sections MulAction Imprimitive
open scoped Classical Matrix commutatorElement

variable {r : ℕ} {B : ℝ}

theorem bound_of_threshold (hb : 1 ≤ B) (hc : 10^4 * (1 + Real.log (r:ℝ))^2 ≤ B) :
    Bound r B (primitiveBudget r B) :=
  reduce (stable_of_threshold hc) (primitiveLinear hb) (primitive_perm hb)

lemma le_lowBudget (r : ℕ) (B : ℝ) : B ≤ lowBudget r B := by
  unfold lowBudget
  exact le_add_of_nonneg_right (by positivity)

lemma stable (hb : 1 ≤ B) : Stable r (lowBudget r B) := by
  intro G _ _ h U hi
  apply (h.low_index U hi).mono
  rw [max_le_iff]
  constructor
  · exact le_rfl
  unfold lowBudget
  exact le_add_of_nonneg_left (by linarith)

/-- No assumption is made on the ambient group. The composition profile
of the irreducible normal subgroup suffices for the quotient estimate. -/
theorem bound (hb : 1 ≤ B) : Bound r B (primitiveBudget r (lowBudget r B)) := by
  have hl := hb.trans (le_lowBudget r B)
  have h := reduce (stable (r := r) hb) (primitiveLinear hl) (primitive_perm hl)
  intro D δ _ _ _ _ _ U hu hr T _ ht hp
  exact h D δ U hu hr T ht (hp.mono (le_lowBudget r B))

end LogRank.RelativeNormalizer
