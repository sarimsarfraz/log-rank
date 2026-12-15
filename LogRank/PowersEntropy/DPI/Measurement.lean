module
public import LogRank.PowersEntropy.DPI.Diagonal

/-! Every finite orthogonal projective measurement satisfies data processing. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq ι]

omit [DecidableEq ι] in
lemma psd_of_projection {F : Mat ι} (hs : Fᵀ = F) (he : F * F = F) :
    F.PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial,hs,he] using
    posSemidef_conjTranspose_mul_self F

lemma contractive_of_projection {F : Mat ι} (hs : Fᵀ = F) (he : F * F = F) :
    Contractive F := by
  refine ⟨psd_of_projection hs he,psd_of_projection ?_ ?_⟩
  · rw [transpose_sub,transpose_one,hs]
  rw [sub_mul,one_mul,mul_sub,Matrix.mul_one,he,sub_self,sub_zero]

lemma Contractive.le {F : Mat ι} (h : Contractive F) (v : ι → ℝ) : quad F v ≤ v ⬝ᵥ v := by
  have hh := quad_nonneg h.2 v
  rw [quad_sub,quad_one] at hh
  exact sub_nonneg.mp hh

namespace Measurement

variable (M : Measurement J ι) (ρ σ : State ι)

lemma contractive (j : J) : Contractive (M.F j) :=
  contractive_of_projection (M.symm j) (M.idem j)

lemma mass_sum (j : J) : M.mass ρ j = ∑ i, quad ρ.A ((M.F j).col i) := by
  simp only [quad_col,M.symm]
  change _ = ((M.F j) * ρ.A * M.F j).trace
  rw [trace_mul_cycle,M.idem,mass]

lemma mass_nn (j : J) : 0 ≤ M.mass ρ j := by
  rw [mass_sum]
  exact sum_nonneg fun _ _ => quad_nonneg ρ.psd _

lemma mass_total : ∑ j, M.mass ρ j = 1 := by
  simp only [mass,← trace_sum,← Finset.sum_mul,M.total,one_mul,ρ.tr]

def law : Law J := ⟨M.mass ρ,M.mass_nn ρ,M.mass_total ρ⟩

lemma law_ac {ρ σ : State ι} (h : ρ.AC σ) : (M.law ρ).AC (M.law σ) := by
  intro j hj
  change 0 < M.mass ρ j at hj
  change 0 < M.mass σ j
  refine lt_of_le_of_ne (M.mass_nn _ j) fun he => hj.ne' ?_
  rw [mass_sum] at he ⊢
  exact sum_eq_zero fun i hi => h _ ((sum_eq_zero_iff_of_nonneg
    (fun i _ => quad_nonneg σ.psd ((M.F j).col i))).mp he.symm i hi)

/-- Pull a real function on outcomes back to a symmetric observable. -/
def lift (y : J → ℝ) : Mat ι := ∑ j, y j • M.F j

lemma lift_transpose (y : J → ℝ) : (M.lift y)ᵀ = M.lift y := by
  simp only [lift,transpose_sum,transpose_smul,M.symm]

lemma lift_mul (y z : J → ℝ) : M.lift y * M.lift z = M.lift (fun j => y j * z j) := by
  rw [lift,lift,lift,Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum,Finset.sum_eq_single_of_mem j (mem_univ _)]
  · rw [Matrix.smul_mul,Matrix.mul_smul,M.idem,mul_smul]
  intro k _ hk
  rw [Matrix.smul_mul,Matrix.mul_smul,M.orth _ _ hk.symm,smul_zero,smul_zero]

lemma trace_lift (y : J → ℝ) :
    (M.lift y * ρ.A).trace = ∑ j, y j * M.law ρ j := by
  simp only [lift,Finset.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,
    smul_eq_mul,law,mass]

theorem dpi {ρ σ : State ι} (h : ρ.AC σ) : (M.law ρ).KL (M.law σ) ≤ ρ.rel σ := by
  rw [← asState.rel]
  apply DPI.dpi_of_value h (asState.ac (M.law_ac h))
  intro t ht ht' Y
  refine ⟨M.lift (fun j => Y j j),?_⟩
  simp only [DPI.value,M.lift_transpose,M.lift_mul,M.trace_lift,← sq]
  rw [asState.tr]
  exact sub_le_sub (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
    (asState.diag_le _ _) (sub_nonneg.mpr ht'.le))) (mul_le_mul_of_nonneg_left
      (asState.diag_le' _ _) ht.le)

end Measurement
end LogRank.PowersEntropy
