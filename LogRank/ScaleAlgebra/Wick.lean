module

public import LogRank.ScaleAlgebra.Graded

/-!
# The matching formula for products of linear forms
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {W A : Type} {a b d i j : ℕ}

/-- Coefficients of an ordered product, before symmetrization. -/
def pureTensor [Fintype A] (f : A → W → ℝ) (x : A → W) : ℝ := ∏ k, f k (x k)

/-- Coefficient tensor of a product of linear forms, in the Gaussian normalization. -/
def pureSym [Fintype W] (f : Fin d → W → ℝ) : (Fin d → W) → ℝ :=
  √(d.factorial : ℝ) • (symm W (Fin d) *ᵥ pureTensor f)

lemma pureTensor_append (f : Fin i → W → ℝ) (g : Fin j → W → ℝ) (x : Fin (i+j) → W) :
    pureTensor (Fin.append f g) x =
      pureTensor f (x ∘ Fin.castAdd j) * pureTensor g (x ∘ Fin.natAdd i) := by
  simp [pureTensor,Fin.prod_univ_add]

variable [Fintype W]

lemma pureSym_invariant (f : Fin d → W → ℝ) (x : Fin d → W) (σ : Equiv.Perm (Fin d)) :
    pureSym f (x ∘ σ) = pureSym f x := by
  simp only [pureSym,Pi.smul_apply,symm_invariant]

lemma pureTensor_match [Fintype A] [DecidableEq A] (f g : A → W → ℝ) (σ : Equiv.Perm A) :
    ∑ x, pureTensor f (x ∘ σ) * pureTensor g x = ∏ k, f k ⬝ᵥ g (σ k) := by
  simp only [dotProduct]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl W)) _ _ fun x => ?_
  change _ = ∏ k, f k (x (σ k)) * g (σ k) (x (σ k))
  rw [prod_mul_distrib]
  exact congrArg (_ * ·) (Equiv.prod_comp σ (fun k => g k (x k))).symm

/-- Mixed second moments are sums over all matchings of factors. -/
theorem wick (f g : Fin d → W → ℝ) :
    pureSym f ⬝ᵥ pureSym g = ∑ σ : Equiv.Perm (Fin d), ∏ k, f k ⬝ᵥ g (σ k) := by
  rw [pureSym,pureSym,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← sq,sq_sqrt (by positivity),dotProduct_comm,symm_dot,dotProduct_comm]
  simp only [dotProduct,symm_apply,Fintype.card_perm,Fintype.card_fin,
    Finset.sum_mul,mul_assoc,← Finset.mul_sum]
  rw [sum_comm]
  simp only [pureTensor_match]
  rw [mul_inv_cancel_left₀ (by positivity)]
  rfl

/-- Slot permutation obtained by concatenating two permutations. -/
def appendPerm (σ : Equiv.Perm (Fin i)) (τ : Equiv.Perm (Fin j)) : Equiv.Perm (Fin (i+j)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ τ).trans finSumFinEquiv)

lemma appendPerm_left (σ : Equiv.Perm (Fin i)) (τ : Equiv.Perm (Fin j)) (k : Fin i) :
    appendPerm σ τ (Fin.castAdd j k) = Fin.castAdd j (σ k) := by
  simp [appendPerm]

lemma appendPerm_right (σ : Equiv.Perm (Fin i)) (τ : Equiv.Perm (Fin j)) (k : Fin j) :
    appendPerm σ τ (Fin.natAdd i k) = Fin.natAdd i (τ k) := by
  simp [appendPerm]

lemma join_precomp (v : (Fin i → W) → ℝ) (w : (Fin j → W) → ℝ)
    (σ : Equiv.Perm (Fin i)) (τ : Equiv.Perm (Fin j)) :
    push (appendEquiv W i j) *ᵥ prodVec (fun x => v (x ∘ σ)) (fun y => w (y ∘ τ)) =
      fun x => (push (appendEquiv W i j) *ᵥ prodVec v w) (x ∘ appendPerm σ τ) := by
  funext x
  simp only [push_apply,appendEquiv_symm,prodVec]
  congr 2
  · funext k
    simp [appendPerm_left]
  · funext k
    simp [appendPerm_right]

lemma prodVec_sum_left {K L J : Type} [Fintype J] (v : J → K → ℝ) (w : L → ℝ) :
    prodVec (∑ j, v j) w = ∑ j, prodVec (v j) w := by
  funext x
  simp only [prodVec,Finset.sum_apply,Finset.sum_mul]

lemma prodVec_sum_right {K L J : Type} [Fintype J] (v : K → ℝ) (w : J → L → ℝ) :
    prodVec v (∑ j, w j) = ∑ j, prodVec v (w j) := by
  funext x
  simp only [prodVec,Finset.sum_apply,Finset.mul_sum]

lemma prodVec_scale {K L : Type} (v : K → ℝ) (w : L → ℝ) (c e : ℝ) :
    prodVec (c • v) (e • w) = (c * e) • prodVec v w := by
  funext x
  simp only [prodVec,Pi.smul_apply,smul_eq_mul]
  ring

lemma symm_avg {A : Type} [Fintype A] [DecidableEq A] (v : (A → W) → ℝ) :
    symm W A *ᵥ v = (Fintype.card (Equiv.Perm A):ℝ)⁻¹ •
      ∑ σ : Equiv.Perm A, fun x => v (x ∘ σ) := by
  funext x
  simp only [symm_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]

lemma block_symm (v : (Fin i → W) → ℝ) (w : (Fin j → W) → ℝ) :
    block W i j *ᵥ prodVec (symm W (Fin i) *ᵥ v) (symm W (Fin j) *ᵥ w) =
      block W i j *ᵥ prodVec v w := by
  rw [symm_avg,symm_avg,prodVec_scale]
  simp only [block,smul_mulVec,← mulVec_mulVec,prodVec_sum_left,prodVec_sum_right,
    mulVec_smul,mulVec_sum,join_precomp,symm_precomp,sum_const,card_univ]
  simp only [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  congr 1
  field_simp

lemma block_pureSym (f : Fin i → W → ℝ) (g : Fin j → W → ℝ) :
    block W i j *ᵥ prodVec (pureSym f) (pureSym g) = pureSym (Fin.append f g) := by
  have hp : push (appendEquiv W i j) *ᵥ prodVec (pureTensor f) (pureTensor g) =
      pureTensor (Fin.append f g) := by
    funext x
    rw [push_apply,appendEquiv_symm,pureTensor_append]
    rfl
  rw [pureSym,pureSym,pureSym,prodVec_scale,mulVec_smul,block_symm,block,
    smul_mulVec,← mulVec_mulVec,hp,smul_smul]
  congr 1
  rw [← sqrt_mul (by positivity),← sqrt_mul (by positivity),mul_comm]
  exact congrArg Real.sqrt (by exact_mod_cast
    (mul_assoc _ _ _).symm.trans (Nat.add_choose_mul_factorial_mul_factorial i j))

/-- Multiplication of two Gaussian products concatenates their factors. -/
theorem mul_pureSym (d : Fin (a+1)) (e : Fin (b+1))
    (f : Fin d.val → W → ℝ) (g : Fin e.val → W → ℝ) :
    mul W a b *ᵥ prodVec (grade W d *ᵥ pureSym f) (grade W e *ᵥ pureSym g) =
      grade W (addDegree d e) *ᵥ pureSym (Fin.append f g) := by
  rw [mul_grade_vec,block_pureSym]

#print axioms wick
#print axioms mul_pureSym

end LogRank.ScaleAlgebra
