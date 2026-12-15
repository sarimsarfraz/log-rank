module
public import LogRank.PPTWedge.Triple

/-! Dualizing the triple estimate and summing it over arbitrary mixtures. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {A B H R : Type} [Fintype A] [Fintype B] [Fintype H] [Fintype R]

lemma bracket_adj (T : Matrix A B ℂ) (x : B → ℂ) (y : A → ℂ) :
    bracket (Tᴴ *ᵥ y) x = bracket y (T *ᵥ x) := by
  change star (Tᴴ *ᵥ y) ⬝ᵥ x = star y ⬝ᵥ T *ᵥ x
  rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]

variable {T : Matrix (H × H) H ℂ}

lemma Alt.dual (h : Alt T) (x : H × H → ℂ) : 3 * sqSum (Tᴴ *ᵥ x) ≤ mass T * sqSum x := by
  let v := Tᴴ *ᵥ x
  by_cases hz : sqSum v = 0
  · change 3 * sqSum v ≤ _
    rw [hz, mul_zero]
    exact mul_nonneg (mass_nonneg _) (sqSum_nn _)
  have hs := bracket_cs x (T *ᵥ v)
  rw [← bracket_adj, bracket_norm] at hs
  have hb := mul_le_mul_of_nonneg_left (h.bound v) (sqSum_nn x)
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (sqSum_nn _) (Ne.symm hz))
  change 3 * sqSum v * sqSum v ≤ _
  calc
    _ = 3 * sqSum v ^ 2 := by ring
    _ ≤ 3 * (sqSum x * sqSum (T *ᵥ v)) := by gcongr
    _ = sqSum x * (3 * sqSum (T *ᵥ v)) := by ring
    _ ≤ _ := hb.trans_eq (by ring)

variable [DecidableEq H]

lemma Alt.positive (h : Alt T) :
    (mass T • (1 : Mat (H × H)) - (3 : ℝ) • (T * Tᴴ)).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · exact (isHermitian_one.smul (by exact (star_trivial _))).sub
      ((posSemidef_self_mul_conjTranspose T).isHermitian.smul (by exact (star_trivial _)))
  rw [sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, dotProduct_sub,
    dotProduct_smul, dotProduct_smul]
  change 0 ≤ mass T • bracket x x - (3 : ℝ) • bracket x (T *ᵥ Tᴴ *ᵥ x)
  rw [← bracket_adj, bracket_self, bracket_self, Complex.real_smul, Complex.real_smul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (h.dual x), rfl⟩

lemma mixture (u : R → Matrix (H × H) H ℂ) (hu : ∀ r, Alt (u r))
    (M : State (H × H)) (he : M.A = ∑ r, u r * (u r)ᴴ) :
    ((1 : Mat (H × H)) - (3 : ℝ) • M.A).PosSemidef := by
  have hw : ∑ r, mass (u r) = 1 := by
    have ht := M.tr
    rw [he, trace_sum] at ht
    simp only [mass, hs, trace_mul_comm (conjTranspose _), ← Complex.re_sum, ht, Complex.one_re]
  have hp := posSemidef_sum univ fun r _ => (hu r).positive
  rw [sum_sub_distrib, ← Finset.sum_smul, ← Finset.smul_sum, hw, one_smul, ← he] at hp
  exact hp

end LogRank.PPT.Wedge
