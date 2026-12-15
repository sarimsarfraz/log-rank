module

public import LogRank.ScaleAlgebra.Sym

/-!
# Multiplication of symmetric tensors through bounded degree
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {W I J : Type} {a b i j n : ℕ}

/-- All tensor words of lengths at most `n`. The zero degree has a single word. -/
abbrev Graded (W : Type) (n : ℕ) := Σ d : Fin (n+1), Fin d.val → W

/-- A coefficient array lies in the symmetric subspace separately in each degree. -/
def Symmetric (X : Matrix (Graded W n) I ℝ) : Prop :=
  ∀ d : Fin (n+1), ∀ (x : Fin d.val → W) (σ : Equiv.Perm (Fin d.val)) (k : I),
    X ⟨d, x ∘ σ⟩ k = X ⟨d,x⟩ k

/-- Include a homogeneous component into a graded array. -/
def grade (W : Type) {n : ℕ} (d : Fin (n+1)) : Matrix (Graded W n) (Fin d.val → W) ℝ :=
  push (fun x => ⟨d,x⟩)

/-- Degree of a product in the direct sum. -/
abbrev addDegree (d : Fin (a+1)) (e : Fin (b+1)) : Fin (a+b+1) :=
  ⟨d.val+e.val, by omega⟩

/-- Concatenation of two words. -/
def appendEquiv (W : Type) (i j : ℕ) :
    (Fin i → W) × (Fin j → W) ≃ (Fin (i+j) → W) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl W))

lemma appendEquiv_symm (x : Fin (i+j) → W) :
    (appendEquiv W i j).symm x = (x ∘ Fin.castAdd j, x ∘ Fin.natAdd i) := rfl

lemma appendEquiv_apply (x : Fin i → W) (y : Fin j → W) :
    appendEquiv W i j (x,y) = Fin.append x y := by
  apply (appendEquiv W i j).symm.injective
  rw [Equiv.symm_apply_apply,appendEquiv_symm]
  exact Prod.ext (funext fun k => (Fin.append_left _ _ k).symm)
    (funext fun k => (Fin.append_right _ _ k).symm)

variable [Fintype W]

/-- Product of a homogeneous `i`-tensor and `j`-tensor, in the Gaussian normalization. -/
def block (W : Type) [Fintype W] (i j : ℕ) :
    Matrix (Fin (i+j) → W) ((Fin i → W) × (Fin j → W)) ℝ :=
  √((i+j).choose j : ℝ) • (symm W (Fin (i+j)) * push (appendEquiv W i j))

/-- Linear multiplication map, with its two factors indexed by graded words. -/
def mul (W : Type) [Fintype W] (a b : ℕ) :
    Matrix (Graded W (a+b)) (Graded W a × Graded W b) ℝ :=
  Matrix.of fun x y =>
    (grade W (addDegree y.1.1 y.2.1) * block W y.1.1.val y.2.1.val) x (y.1.2,y.2.2)

/-- Coefficients of a pointwise tensor square. -/
def square (X : Matrix (Graded W n) I ℝ) : Matrix (Graded W (n+n)) (I × I) ℝ :=
  mul W n n * (X ⊗ₖ X)

lemma grade_small (d : Fin (n+1)) : Small (grade W d) := by
  apply push_small
  exact fun _ _ h => by simpa using h

lemma grade_tr (d : Fin (n+1)) (v : Graded W n → ℝ) (x : Fin d.val → W) :
    ((grade W d)ᵀ *ᵥ v) x = v ⟨d,x⟩ := push_tr_apply _ _ _

omit [Fintype W] in
lemma grade_prod (d : Fin (a+1)) (e : Fin (b+1)) :
    grade W d ⊗ₖ grade W e =
      push (fun x => ((⟨d,x.1⟩ : Graded W a), (⟨e,x.2⟩ : Graded W b))) := by
  ext ⟨k,x⟩ ⟨l,y⟩
  simp only [kron_entry,grade,push,of_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

lemma mul_grade (d : Fin (a+1)) (e : Fin (b+1)) :
    mul W a b * (grade W d ⊗ₖ grade W e) =
      grade W (addDegree d e) * block W d.val e.val := by
  rw [grade_prod]
  ext x y
  rw [mul_push_apply]
  rfl

lemma kron_prodVec {A B C D : Type} [Fintype C] [Fintype D]
    (P : Matrix A C ℝ) (Q : Matrix B D ℝ) (x : C → ℝ) (y : D → ℝ) :
    (P ⊗ₖ Q) *ᵥ prodVec x y = prodVec (P *ᵥ x) (Q *ᵥ y) := by
  ext ⟨i,j⟩
  simp only [mulVec_apply,dotProduct,Fintype.sum_prod_type,Matrix.row_apply,
    prodVec,kron_entry,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma mul_grade_vec (d : Fin (a+1)) (e : Fin (b+1))
    (v : (Fin d.val → W) → ℝ) (w : (Fin e.val → W) → ℝ) :
    mul W a b *ᵥ prodVec (grade W d *ᵥ v) (grade W e *ᵥ w) =
      grade W (addDegree d e) *ᵥ (block W d.val e.val *ᵥ prodVec v w) := by
  rw [← kron_prodVec,mulVec_mulVec,mul_grade,mulVec_mulVec]

lemma mul_apply (x : Graded W a × Graded W b → ℝ) :
    mul W a b *ᵥ x =
      ∑ d : Fin (a+1), ∑ e : Fin (b+1),
        (grade W (addDegree d e) * block W d.val e.val) *ᵥ
          (fun y => x (⟨d,y.1⟩,⟨e,y.2⟩)) := by
  funext i
  simp only [mulVec_apply,dotProduct,Fintype.sum_prod_type,Fintype.sum_sigma,
    Matrix.row_apply,Finset.sum_apply,mul,of_apply]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]

lemma dot_sum_le [Fintype I] (u : I → W → ℝ) :
    (∑ i, u i) ⬝ᵥ (∑ i, u i) ≤ (Fintype.card I : ℝ) * ∑ i, u i ⬝ᵥ u i := by
  simp only [dot_sq,Finset.sum_apply]
  rw [sum_comm (f := fun i j => u i j ^ 2),Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun i => u i j)

lemma block_bound (x : (Fin i → W) × (Fin j → W) → ℝ) :
    (block W i j *ᵥ x) ⬝ᵥ (block W i j *ᵥ x) ≤ (2:ℝ)^(i+j) * (x ⬝ᵥ x) := by
  rw [block,smul_mulVec,dot_scale,sq_sqrt (by positivity)]
  rw [← mulVec_mulVec]
  refine mul_le_mul ?_ ?_ (dot_nn _) (by positivity)
  · exact_mod_cast Nat.choose_le_two_pow (i+j) j
  rw [← push_mulVec_dot (appendEquiv W i j).injective x x]
  exact symm_small (A := Fin (i+j)) (W := W) _

lemma mul_bound {m : ℕ} (ha : a ≤ m) (hb : b ≤ m) (x : Graded W a × Graded W b → ℝ) :
    (mul W a b *ᵥ x) ⬝ᵥ (mul W a b *ᵥ x) ≤ (((m+1:ℕ):ℝ) * 2^m)^2 * (x ⬝ᵥ x) := by
  let u (d : Fin (a+1)) (e : Fin (b+1)) :=
    fun y : (Fin d.val → W) × (Fin e.val → W) => x (⟨d,y.1⟩,⟨e,y.2⟩)
  let v (d : Fin (a+1)) (e : Fin (b+1)) :=
    (grade W (addDegree d e) * block W d.val e.val) *ᵥ u d e
  have hv (d : Fin (a+1)) (e : Fin (b+1)) :
      v d e ⬝ᵥ v d e ≤ (2:ℝ)^(m+m) * (u d e ⬝ᵥ u d e) := by
    dsimp only [v]
    rw [← mulVec_mulVec]
    exact (grade_small _ _).trans ((block_bound _).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (dot_nn _)))
  have hu : ∑ d, ∑ e, u d e ⬝ᵥ u d e = x ⬝ᵥ x := by
    simp only [dotProduct,Fintype.sum_prod_type,Fintype.sum_sigma,u]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_comm]
  rw [mul_apply]
  refine (dot_sum_le (fun d => ∑ e, v d e)).trans ?_
  calc
    _ ≤ (Fintype.card (Fin (a+1)) : ℝ) * ∑ d,
        (Fintype.card (Fin (b+1)) : ℝ) * ∑ e, (2:ℝ)^(m+m) * (u d e ⬝ᵥ u d e) := by
      gcongr with d
      exact (dot_sum_le (v d)).trans (mul_le_mul_of_nonneg_left
        (sum_le_sum fun e _ => hv d e) (by positivity))
    _ = (((a+1:ℕ):ℝ) * (b+1:ℕ)) * (2^m)^2 * (x ⬝ᵥ x) := by
      simp only [Fintype.card_fin,← Finset.mul_sum,hu,pow_add]
      ring
    _ ≤ _ := by
      rw [mul_pow,sq ((m+1:ℕ):ℝ)]
      have := dot_nn x
      gcongr

lemma mul_small_of_le {m : ℕ} (ha : a ≤ m) (hb : b ≤ m) :
    Small (((((m+1:ℕ):ℝ) * 2^m)⁻¹) • mul W a b) := by
  intro x
  rw [smul_mulVec,dot_scale,inv_pow,inv_mul_le_iff₀ (by positivity)]
  exact mul_bound ha hb x

theorem mul_small (W : Type) [Fintype W] (a b : ℕ) :
    Small (((((a+b+1:ℕ):ℝ) * 2^(a+b))⁻¹) • mul W a b) :=
  mul_small_of_le (by omega) (by omega)

#print axioms mul_small_of_le

end LogRank.ScaleAlgebra
