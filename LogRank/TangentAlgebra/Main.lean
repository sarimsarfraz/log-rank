module

public import LogRank.TangentAlgebra.Homogeneous

/-!
# The one-sided graded inequality
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {W V : Type} [Fintype W] [Fintype V] {a : ℕ} {X : Matrix (Graded W a) V ℝ}

/-- Retain the first pairing through homogenization. Only one side
undergoes a change of degree. -/
lemma homogenize_first (h : Symmetric X) (R : Mat V) :
    nuclear (X*R) ≤ a.factorial * nuclear (homog W a * X * R) := by
  obtain ⟨C,hc,he⟩ := homog_recover h
  have hp : 0 < (a.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos a
  have ht := contract_left (homog W a * X * R) hc
  rwa [← Matrix.mul_assoc,he,Matrix.smul_mul,ScaleNuclear.scale,
    abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp] at ht

lemma homogenize_gain (h : Symmetric X) (R : Mat V) (M : ℝ) :
    polynomialGain a M * nuclear (X*R)^2 ≤
      nuclear (homog W a * X * R)^2 / size a M^200 := by
  have hs := size_positive a M
  have ht := (homogenize_first h R).trans (mul_le_mul_of_nonneg_right
    ((factorial_base a M).trans (size_base _ _)) (ScaleNuclear.nonneg _))
  have hb : (size a M)^2 ≤ (size a M)^800 :=
    pow_le_pow_right₀ (size_one _ _) (by norm_num)
  rw [polynomialGain_eq,mul_comm 1000, pow_mul,← size,inv_mul_eq_div]
  calc
    _ ≤ (size a M * nuclear (homog W a * X * R))^2 / size a M ^ 1000 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (ScaleNuclear.nonneg _) ht _) (by positivity)
    _ ≤ (size a M ^ 800 * nuclear (homog W a * X * R)^2) / size a M ^ 1000 := by
      rw [mul_pow]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
        (by positivity)
    _ = _ := by field_simp

/-- For arbitrary symmetric graded arrays, the square norm against the
labelled side is bounded below by a multiple of the squared first pairing.
Both the multiplier and the admissible error use the same degree cost. -/
theorem one_sided : OneSided := by
  intro Y V W _ _ _ _ n M η μ s A hn hr hs he
  have h := homogenize_gain hs (thetaRoot μ s) M
  have hη := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (fnorm_nn _) (fnorm_small_left (homog_small (W := W) (n := n)) A) 2)
      hr.hη).trans (he.trans h)
  have hu := homogeneous hn hr (X := homog W n * A) (fun x v σ => homog_mul_symmetric A x σ v) hη
  rw [liftPair,← Matrix.mul_assoc (merge (Option W) n n),merge_square,
    Matrix.mul_assoc (homog W (n+n))] at hu
  have hk := contract_left (square A * (doubleSample μ s)ᵀ)
    (homog_small (W := W) (n := n+n))
  exact h.trans (hu.trans hk)

#print axioms one_sided

end LogRank.TangentAlgebra

