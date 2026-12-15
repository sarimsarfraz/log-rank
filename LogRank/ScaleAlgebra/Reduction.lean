module

public import LogRank.ScaleAlgebra.Homogenize

/-!
# Reduction of the graded square bound to one homogeneous degree
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {W V I A B : Type} {a b n : ℕ}

/-- Independent symmetry in the output slots and the input slots. -/
def BiSymmetric (F : Matrix (A → W) (B → V) ℝ) : Prop :=
  ∀ (x : A → W) (y : B → V) (σ : Equiv.Perm A) (τ : Equiv.Perm B),
    F (x ∘ σ) (y ∘ τ) = F x y

variable [Fintype W] [Fintype V]

/-- Symmetrize the tensor square in the output and input separately. -/
def tensorSquare (F : Matrix (Fin a → W) (Fin b → V) ℝ) :
    Matrix (Fin (a+a) → W) (Fin (b+b) → V) ℝ :=
  merge W a a * (F ⊗ₖ F) * (merge V b b)ᵀ

variable [Fintype I]

omit [Fintype I] in
lemma homog_mul_symmetric (X : Matrix (Graded W n) I ℝ)
    (x : Fin n → Option W) (σ : Equiv.Perm (Fin n)) (k : I) :
    (homog W n * X) (x ∘ σ) k = (homog W n * X) x k := by
  simp only [Matrix.mul_apply,homog_left]

lemma homog_bisymmetric (X : Matrix (Graded W n) I ℝ) (Y : Matrix (Graded V n) I ℝ) :
    BiSymmetric ((homog W n * X) * (homog V n * Y)ᵀ) := by
  intro x y σ τ
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [transpose_apply,homog_mul_symmetric]

omit [Fintype I] in
lemma merge_square (X : Matrix (Graded W n) I ℝ) :
    merge (Option W) n n * ((homog W n * X) ⊗ₖ (homog W n * X)) =
      homog W (n+n) * square X := by
  rw [mul_kronecker_mul,← Matrix.mul_assoc,merge_homog,Matrix.mul_assoc,square]

lemma tensorSquare_homog (X : Matrix (Graded W n) I ℝ) (Y : Matrix (Graded V n) I ℝ) :
    tensorSquare ((homog W n * X) * (homog V n * Y)ᵀ) =
      homog W (n+n) * (square X * (square Y)ᵀ) * (homog V (n+n))ᵀ := by
  rw [tensorSquare,mul_kronecker_mul,← Matrix.mul_assoc,merge_square,
    Matrix.mul_assoc (homog W (n+n) * square X),← kron_trans,← transpose_mul,
    merge_square,transpose_mul]
  simp only [Matrix.mul_assoc]

lemma factorial_cost (n : ℕ) :
    (2:ℝ)^(40*(n+n)^2) * (n.factorial:ℝ)^4 ≤ (2:ℝ)^(165*n^2) := by
  have hf : (n.factorial:ℝ) ≤ (2:ℝ)^(n^2) := by
    exact_mod_cast calc
      _ ≤ n^n := Nat.factorial_le_pow n
      _ ≤ (2^n)^n := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := n)).le n
      _ = _ := by rw [← pow_mul,sq]
  calc
    _ ≤ (2:ℝ)^(40*(n+n)^2) * ((2:ℝ)^(n^2))^4 := by gcongr
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      nlinarith

/-- The exact numerical loss from the homogeneous proposition fits the graded constant. -/
theorem graded_of_homogeneous
    {X : Matrix (Graded W n) I ℝ} {Y : Matrix (Graded V n) I ℝ}
    (hX : Symmetric X) (hY : Symmetric Y)
    (h : ((2:ℝ)^(40*(n+n)^2))⁻¹ *
      nuclear ((homog W n * X) * (homog V n * Y)ᵀ)^2 ≤
      nuclear (tensorSquare ((homog W n * X) * (homog V n * Y)ᵀ))) :
    ((2:ℝ)^(165*n^2))⁻¹ * nuclear (X * Yᵀ)^2 ≤ nuclear (square X * (square Y)ᵀ) := by
  rw [tensorSquare_homog] at h
  refine le_trans ?_ (h.trans (ScaleNuclear.contract _ homog_small homog_small.transpose))
  have ht := inv_anti₀ (by positivity) (factorial_cost n)
  calc
    _ ≤ ((2:ℝ)^(40*(n+n)^2) * (n.factorial:ℝ)^4)⁻¹ * nuclear (X * Yᵀ)^2 :=
      mul_le_mul_of_nonneg_right ht (sq_nonneg _)
    _ = ((2:ℝ)^(40*(n+n)^2))⁻¹ * ((n.factorial:ℝ)⁻¹^2 * nuclear (X * Yᵀ))^2 := by
      rw [mul_inv,← inv_pow]
      ring
    _ ≤ _ := by
      have hn := ScaleNuclear.nonneg (X * Yᵀ)
      gcongr
      exact homog_nuclear hX hY

#print axioms graded_of_homogeneous

end LogRank.ScaleAlgebra
