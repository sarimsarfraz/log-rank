module

public import LogRank.ScaleAlgebra.Pad

/-!
# Intertwining multiplication and homogenization
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {W I A J K : Type} {n a b i j : ℕ}

lemma kron_col (P : Matrix W I ℝ) (Q : Matrix J K ℝ) (x : I) (y : K) :
    (P ⊗ₖ Q).col (x,y) = prodVec (P.col x) (Q.col y) := rfl

lemma kron_push (f : I → J) (g : W → K) :
    push f ⊗ₖ push g = push (Prod.map f g) := by
  ext ⟨x,y⟩ ⟨i,j⟩
  simp only [kron_entry,push,of_apply,Prod.map_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

variable [Fintype A] [DecidableEq A]

lemma symm_entry (x y : A → W) :
    symm W A x y = (Fintype.card (Equiv.Perm A):ℝ)⁻¹ *
      ∑ σ : Equiv.Perm A, if x ∘ σ = y then (1:ℝ) else 0 := by
  simp only [symm,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,
    transpose_apply,push,of_apply]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  by_cases h : x ∘ σ = y <;> simp [h]

lemma symm_left (x y : A → W) (σ : Equiv.Perm A) :
    symm W A (x ∘ σ) y = symm W A x y := by
  simp only [symm_entry]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => if x ∘ τ = y then (1:ℝ) else 0)

lemma symm_right (x y : A → W) (σ : Equiv.Perm A) :
    symm W A x (y ∘ σ) = symm W A x y := by
  rw [← symm_tr,transpose_apply,transpose_apply,symm_left]

variable [Fintype W]

lemma fixed_right {M : Matrix I (A → W) ℝ}
    (h : ∀ i y (σ : Equiv.Perm A), M i (y ∘ σ) = M i y) :
    M * symm W A = M := by
  apply transpose_injective
  rw [transpose_mul,symm_tr]
  apply Matrix.ext_col
  intro j
  rw [col_mul]
  exact symm_fixed (h j)

/-- Symmetrized concatenation without the binomial factor. -/
def merge (W : Type) [Fintype W] (a b : ℕ) :
    Matrix (Fin (a+b) → W) ((Fin a → W) × (Fin b → W)) ℝ :=
  symm W (Fin (a+b)) * push (appendEquiv W a b)

lemma merge_symm_vec (v : (Fin i → W) → ℝ) (w : (Fin j → W) → ℝ) :
    merge W i j *ᵥ prodVec (symm W (Fin i) *ᵥ v) (symm W (Fin j) *ᵥ w) =
      merge W i j *ᵥ prodVec v w := by
  have hp : (0:ℝ) < √((i+j).choose j : ℝ) :=
    sqrt_pos_of_pos (by exact_mod_cast Nat.choose_pos (by omega))
  have ht := block_symm v w
  rw [block,smul_mulVec,smul_mulVec] at ht
  exact (smul_right_injective _ hp.ne') ht

lemma merge_symm :
    merge W a b * (symm W (Fin a) ⊗ₖ symm W (Fin b)) = merge W a b := by
  apply Matrix.ext_col
  rintro ⟨x,y⟩
  have ht := merge_symm_vec (Pi.single x 1) (Pi.single y 1)
  have he : prodVec (Pi.single x (1:ℝ)) (Pi.single y 1) = Pi.single (x,y) 1 := by
    funext ⟨u,v⟩
    simp only [prodVec,Pi.single_apply,Prod.mk.injEq]
    split_ifs <;> simp_all
  simp only [he,mulVec_single,MulOpposite.op_one,one_smul] at ht
  rw [col_mul,kron_col]
  exact ht

/-- Homogenization of the direct sum by the distinguished unit coordinate. -/
def homog (W : Type) [Fintype W] (n : ℕ) :
    Matrix (Fin n → Option W) (Graded W n) ℝ :=
  symm (Option W) (Fin n) * push pad *
    diagonal (fun x => (√(x.1.val.factorial:ℝ))⁻¹)

lemma homog_entry (x : Fin n → Option W) (y : Graded W n) :
    homog W n x y =
      symm (Option W) (Fin n) x (pad y) * (√(y.1.val.factorial:ℝ))⁻¹ := by
  rw [homog,mul_diagonal,mul_push_apply]

lemma homog_symm :
    symm (Option W) (Fin n) * homog W n = homog W n := by
  rw [homog,← Matrix.mul_assoc,← Matrix.mul_assoc,symm_idem]

lemma homog_left (x : Fin n → Option W) (y : Graded W n) (σ : Equiv.Perm (Fin n)) :
    homog W n (x ∘ σ) y = homog W n x y := by
  rw [homog_entry,homog_entry,symm_left]

lemma homog_grade (d : Fin (n+1)) :
    homog W n * grade W d * symm W (Fin d.val) = homog W n * grade W d := by
  apply fixed_right
  intro k y σ
  rw [grade,mul_push_apply,mul_push_apply,homog_entry,homog_entry]
  obtain ⟨τ,hτ⟩ := (pad_perm_iff (⟨d,y⟩ : Graded W n) ⟨d,y ∘ σ⟩).mpr
    (fun q => ⟨(Equiv.sum_comp σ (fun i => q (y i))).symm,rfl⟩)
  rw [← hτ,symm_right]

lemma merge_homog_entry (z : Fin (a+b) → Option W) (x : Graded W a) (y : Graded W b) :
    (merge (Option W) a b * (homog W a ⊗ₖ homog W b)) z (x,y) =
      symm (Option W) (Fin (a+b)) z (pad (appendWord x y)) *
        ((√(x.1.val.factorial:ℝ))⁻¹ * (√(y.1.val.factorial:ℝ))⁻¹) := by
  obtain ⟨σ,hσ⟩ := pad_append x y
  rw [homog,homog,mul_kronecker_mul,mul_kronecker_mul,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,merge_symm,diagonal_kronecker_diagonal,
    mul_diagonal,kron_push,mul_push_apply,merge,mul_push_apply]
  simp only [Prod.map_apply,← hσ,symm_right]

lemma factorial_scale (i j : ℕ) :
    √((i+j).choose j : ℝ) * (√((i+j).factorial:ℝ))⁻¹ =
      (√(i.factorial:ℝ))⁻¹ * (√(j.factorial:ℝ))⁻¹ := by
  have he : √((i+j).choose j : ℝ) * √(i.factorial:ℝ) * √(j.factorial:ℝ) =
      √((i+j).factorial:ℝ) := by
    rw [← sqrt_mul (by positivity),← sqrt_mul (by positivity)]
    exact congrArg Real.sqrt (by exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j)
  have hi := Nat.factorial_pos i
  have hj := Nat.factorial_pos j
  have ht := Nat.factorial_pos (i+j)
  field_simp
  linarith only [he]

/-- The homogeneous product is the symmetrized concatenation of padded factors. -/
theorem merge_homog :
    merge (Option W) a b * (homog W a ⊗ₖ homog W b) = homog W (a+b) * mul W a b := by
  ext z ⟨x,y⟩
  rw [merge_homog_entry]
  change _ = (homog W (a+b) * (grade W (addDegree x.1 y.1) * block W x.1.val y.1.val))
    z (x.2,y.2)
  rw [← Matrix.mul_assoc,block,Matrix.mul_smul,← Matrix.mul_assoc,homog_grade,
    Matrix.smul_apply,mul_push_apply,grade,mul_push_apply,homog_entry,smul_eq_mul]
  rw [← factorial_scale]
  unfold appendWord addDegree
  ring

#print axioms merge_homog

end LogRank.ScaleAlgebra
