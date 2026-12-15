module

public import LogRank.TangentBalance.Spec
public import LogRank.ScaleCuts.Order
public import LogRank.ScaleAlgebra.Pair

/-!
# Relative tensor comparison for the fixed side
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentBalance
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra ScaleTransfer TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open ScaleModel (Op)
variable {Y V : Type} [Fintype Y] [Fintype V]
  {μ : Law Y} {s : Y → V → ℝ}
  {K C M η : ℝ} {D L : ℕ}

omit [Fintype V] in
lemma independent_second (μ : Law Y) (s : Y → V → ℝ) :
    second μ s ⊗ₖ second μ s =
      ∑ x, μ x • second μ (fun y => prodVec (s y) (s x)) := by
  ext i j
  simp only [kron_entry,second,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,projector,vecMulVec_apply,prodVec,Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

lemma measured_energy (μ : Law Y) (v : Y → V → ℝ) (A : Mat V) :
    (μ.E fun y => vnorm (A *ᵥ v y)^2) = (Aᵀ * A * second μ v).trace := by
  simp only [← trace_second,quad_gram,vnorm_sq]

lemma independent_energy (μ : Law Y) (s : Y → V → ℝ) (A : Mat (V × V)) :
    (μ.E fun x => μ.E fun y => vnorm (A *ᵥ prodVec (s y) (s x))^2) =
      (Aᵀ * A * (second μ s ⊗ₖ second μ s)).trace := by
  rw [independent_second]
  simp only [measured_energy]
  simp only [Law.E,Finset.mul_sum,Matrix.mul_smul,
    trace_sum,trace_smul,smul_eq_mul]

def halved (s : Y → V → ℝ) (y : Y) : V → ℝ := (1/2:ℝ) • s y

omit [Fintype Y] in
lemma halved_bound (hs : ∀ y, vnorm (s y) ≤ 2) (y : Y) : vnorm (halved s y) ≤ 1 := by
  rw [halved,vnorm_scale,abs_of_pos (by norm_num)]
  linarith only [hs y]

omit [Fintype Y] in
lemma halved_energy (s : Y → V → ℝ) (A : Mat (V × V)) (x y : Y) :
    vnorm (A *ᵥ prodVec (halved s y) (halved s x))^2 =
      (1/16:ℝ) * vnorm (A *ᵥ prodVec (s y) (s x))^2 := by
  rw [halved,halved,ScaleAlgebra.prodVec_scale,mulVec_smul,vnorm_scale,mul_pow,
    sq_abs]
  ring

/-- By testing all orthogonal projections it suffices to pay one trace error.
The factor on the independent covariance is uniform over the desired accuracy. -/
lemma relative_of_energies (hm : 1 ≤ M) (hη : 0 ≤ η)
    (h : ∀ A : Mat (V × V), Small A →
      (μ.E fun x => vnorm (A *ᵥ prodVec (halved s x) (halved s x))^2) ≤
        M * (μ.E fun x => μ.E fun y =>
          vnorm (A *ᵥ prodVec (halved s y) (halved s x))^2) + (η/4)^2) :
    Relative μ s M η := by
  refine ⟨hm,hη,?_⟩
  unfold doubleSample
  rw [sample_gram]
  refine ScaleCuts.order_of_trace (second_psd _ _) (kron_psd (second_psd _ _) (second_psd _ _))
    (by linarith : 0 ≤ M) ?_
  intro A hA
  have he := h A hA
  simp only [halved_energy,Law.E_mul_left] at he
  rw [independent_energy,measured_energy] at he
  linarith only [he]

end LogRank.TangentBalance
