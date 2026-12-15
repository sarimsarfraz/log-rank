module
public import LogRank.TangentFock.Energy

/-! One-step graded energy inequalities for the array and its projected square. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentFock
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {W U V I J : Type} [Fintype W] [Fintype U] [Fintype V] [Fintype I] [Fintype J]
  {a b n k : ℕ}

open TangentAlgebra
variable {R : Matrix (U × Mono W n) V ℝ} {P : Mat (V × V)} {s : ℝ}

/-- The incoming grade is empty at degree zero. -/
def incoming (j : ℕ) (R : Matrix (U × Mono W n) V ℝ) :=
  if j = 0 then 0 else part (j-1) R

omit [Fintype V] in
theorem step_grade (s : ℝ) (X : Matrix (Mono W n) V ℝ) (R : Matrix (U × Mono W n) V ℝ) (j : ℕ) :
    grade j (step s X R) = step s (grade j X) (incoming j R) := by
  cases j with
  | zero => rw [step_bottom,step]; simp [incoming]
  | succ i => simpa [incoming] using step_succ s X R i

lemma incoming_zero (R : Matrix (U × Mono W n) V ℝ) : fnorm (incoming 0 R) = 0 := by
  simp [incoming,fnorm,hs2]

omit [Fintype V] in
lemma incoming_succ (j : ℕ) (R : Matrix (U × Mono W n) V ℝ) : incoming (j+1) R = part j R := by
  simp [incoming]

theorem grade_energy (hs : 0 ≤ s) (X : Matrix (Mono W n) V ℝ)
    (R : Matrix (U × Mono W n) V ℝ) (j : ℕ) :
    fnorm (grade j (step s X R))^2 ≤ fnorm (grade j X)^2 + s * fnorm (incoming j R)^2 := by
  rw [step_grade]
  exact step_energy hs _ _

theorem projected_energy (hp : Small P) (hs : 0 ≤ s) (X : Matrix (Mono W n) V ℝ)
    (hr : Short R) (k : ℕ) :
    fnorm (grade k (bad P (step s X R)))^2 ≤
      fnorm (grade k (bad P X))^2 + 2*s*fnorm (incoming k (firstOrder P X R))^2 +
        2*s^2*(productBound n * fnorm R^2)^2 := by
  rw [bad_step P hs X hr,grade,slice_add,slice_smul,← grade,← grade,step_grade]
  apply (step_remainder hs _ _ (grade_fresh (fresh_bad P R) k)).trans
  exact add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (fnorm_nn _)
    (quadratic hp R k) 2) (by positivity)) _

end LogRank.TangentFock
