module
public import LogRank.TangentOptimize.Lifted

/-! Contraction of a Richardson step on the entire program space. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


def relax (H η : ℝ) (T : Matrix Z V ℝ) (J : Matrix Y V ℝ) : Mat V :=
  1 - η • normal H T J

variable {H R L η : ℝ} {T : Matrix Z V ℝ} {J : Matrix Y V ℝ}

lemma relax_op (hη : 0 < η) (hη' : η ≤ 1) (hh : η*L^2 ≤ 1)
    (hs : Op (normal H T J) L) : Op (relax H η T J) (1-η/2) := by
  let M := normal H T J
  have hp : 0 ≤ 1-η/2 := by linarith
  refine ⟨hp,fun v => le_of_sq_le_sq ?_ (mul_nonneg hp (vnorm_nn _))⟩
  have h₁ := hs.quad v
  rw [← vnorm_sq,← vnorm_sq] at h₁
  change vnorm (M *ᵥ v)^2 ≤ L^2*vnorm v^2 at h₁
  have h₂ : η^2 * vnorm (M *ᵥ v)^2 ≤ η*vnorm v^2 := by
    refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans ?_
    rw [sq η,mul_assoc,← mul_assoc η (L^2)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hh) hη.le
  have h₃ : vnorm v ^ 2 ≤ v ⬝ᵥ (M *ᵥ v) := normal_lower T J H v
  change vnorm ((1 - η • M) *ᵥ v) ^ 2 ≤ _
  rw [vnorm_sq,sub_mulVec,one_mulVec,smul_mulVec,dot_sub_sq,← vnorm_sq,← vnorm_sq,
    vnorm_scale,abs_of_pos hη,mul_pow,dotProduct_smul,smul_eq_mul]
  nlinarith only [h₂,mul_le_mul_of_nonneg_left h₃ hη.le,sq_nonneg (η*vnorm v)]

lemma normal_op (hr : 100 ≤ R) (hH : 1 ≤ H) (hh : H ≤ R)
    (ht : Op T R) (hj : Op J (R^3)) : Op (normal H T J) (R^9) := by
  have h₁ := (ht.transpose.comp ht).scale (by norm_num : (0:ℝ) ≤ 4)
  have h₂ := (hj.transpose.comp hj).scale (sq_nonneg H)
  refine (((Op.one V).add h₁).add h₂).mono ?_
  have h : 1 ≤ R := by linarith
  have hc : H^2 * (R^3*R^3) ≤ R^8 := by
    convert mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hh 2)
      (by positivity : 0 ≤ R^3*R^3) using 1
    ring
  nlinarith only [hc,one_le_pow₀ h (n := 8),pow_le_pow_right₀ h (by decide : 2 ≤ 8),
    mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ R^8)]

lemma relax_eval {B : Matrix Y (V × S) ℝ} {s : S → ℝ} (hs : s ⬝ᵥ s = 1)
    (he : ∀ v, B *ᵥ prodVec v s = J *ᵥ v) (H η : ℝ) (T : Matrix Z V ℝ) :
    evaluate (relax H η (T ⊗ₖ (1 : Mat S)) B) s = relax H η T J := by
  rw [relax,evaluate_sub,@evaluate_one _ _ _ V _ (fun _ _ => Classical.propDecidable _) hs,
    evaluate_scale,evaluate_normal hs he]
  rfl

end LogRank.TangentOptimize
