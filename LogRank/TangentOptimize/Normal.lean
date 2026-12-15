module
public import LogRank.TangentOptimize.Models

/-! The scaled normal equation and uniform bounds on both transported tests. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


def penaltyMap (T : Matrix Z V ℝ) : Mat V := 1 + (4:ℝ) • (Tᵀ * T)

def normal (H : ℝ) (T : Matrix Z V ℝ) (J : Matrix Y V ℝ) : Mat V :=
  penaltyMap T + H^2 • (Jᵀ * J)

def solve (H : ℝ) (T : Matrix Z V ℝ) (J : Matrix Y V ℝ) : Matrix V Z ℝ :=
  (normal H T J)⁻¹ * (H^2 • Tᵀ)

variable {H : ℝ} (T : Matrix Z V ℝ) (J : Matrix Y V ℝ)

omit [Fintype V] in
lemma normal_pd (H : ℝ) : (normal H T J).PosDef :=
  (PosDef.one.add_posSemidef ((gram_psd T).smul (by norm_num : (0:ℝ) ≤ 4))).add_posSemidef
    ((gram_psd J).smul (sq_nonneg H))

lemma normal_quad (H : ℝ) (v : V → ℝ) :
    PowersEntropy.quad (normal H T J) v =
      vnorm v^2 + 4*vnorm (T *ᵥ v)^2 + H^2*vnorm (J *ᵥ v)^2 := by
  rw [normal,penaltyMap,quad_plus,quad_plus,quad_one,quad_smul,quad_gram,quad_smul,quad_gram]
  simp only [vnorm_sq]

lemma normal_lower (H : ℝ) (v : V → ℝ) :
    vnorm v ^ 2 ≤ PowersEntropy.quad (normal H T J) v := by
  rw [normal_quad]
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

lemma normal_solve (H : ℝ) : normal H T J * solve H T J = H^2 • Tᵀ := by
  rw [solve,← Matrix.mul_assoc,right_inv (normal_pd T J H),Matrix.one_mul]

lemma solve_energy (hH : 1 ≤ H) (v : Z → ℝ) :
    vnorm (solve H T J *ᵥ v)^2 + vnorm ((J * solve H T J) *ᵥ v)^2 ≤
      (H^2 * vnorm v)^2 := by
  let w := solve H T J *ᵥ v
  have hh := normal_quad T J H w
  rw [PowersEntropy.quad] at hh
  have he : normal H T J *ᵥ w = (H^2 • Tᵀ) *ᵥ v := by
    rw [show w = solve H T J *ᵥ v from rfl,mulVec_mulVec,normal_solve]
  rw [he,smul_mulVec,dotProduct_smul,smul_eq_mul,mv_dot,transpose_transpose] at hh
  rw [← mulVec_mulVec]
  change vnorm w^2 + vnorm (J *ᵥ w)^2 ≤ _
  have hc := (le_abs_self _).trans (dot_bound (T *ᵥ w) v)
  nlinarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg H),hh,
    sq_nonneg (vnorm (T *ᵥ w) - H^2 * vnorm v),
    sq_nonneg (vnorm (T *ᵥ w)),sq_nonneg (H^2 * vnorm v),
    mul_le_mul_of_nonneg_right (one_le_pow₀ hH : 1 ≤ H^2) (sq_nonneg (vnorm (J *ᵥ w)))]

lemma solve_op (hH : 1 ≤ H) : Op (solve H T J) (H^2) := by
  refine ⟨sq_nonneg _,fun v => le_of_sq_le_sq ?_ (mul_nonneg (sq_nonneg _) (vnorm_nn _))⟩
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (solve_energy T J hH v)

lemma old_op (hH : 1 ≤ H) : Op (J * solve H T J) (H^2) := by
  refine ⟨sq_nonneg _,fun v => le_of_sq_le_sq ?_ (mul_nonneg (sq_nonneg _) (vnorm_nn _))⟩
  exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) (solve_energy T J hH v)

end LogRank.TangentOptimize
