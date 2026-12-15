module

public import LogRank.ScaleAlgebra.Merge
public import LogRank.ScaleNuclear.Dual

/-!
# Quantitative reversibility of homogenization
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {W I A J : Type} {n : ℕ}

lemma symm_nonneg [Fintype A] [DecidableEq A] (x y : A → W) : 0 ≤ symm W A x y := by
  rw [symm_entry]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by split <;> norm_num)

lemma symm_diag_lb (x : Fin n → W) :
    (n.factorial : ℝ)⁻¹ ≤ symm W (Fin n) x x := by
  rw [symm_entry,Fintype.card_perm,Fintype.card_fin]
  apply le_mul_of_one_le_right (by positivity)
  have h := single_le_sum
    (f := fun σ : Equiv.Perm (Fin n) => if x ∘ σ = x then (1:ℝ) else 0)
    (fun _ _ => by split <;> norm_num) (mem_univ (1 : Equiv.Perm (Fin n)))
  exact le_trans (by simp) h

variable [Fintype W]

lemma homog_small : Small (homog W n) := by
  rw [homog]
  refine (symm_small.comp (push_small pad_injective)).comp ?_
  intro x
  rw [dot_sq,dot_sq]
  refine sum_le_sum fun k _ => ?_
  rw [mulVec_diagonal,mul_pow,inv_pow,sq_sqrt (by positivity)]
  exact mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀
    (by exact_mod_cast Nat.factorial_pos _))

omit [Fintype W] in
lemma tr_push_apply [Fintype J] (f : I → J) (M : Matrix J W ℝ) (i : I) (k : W) :
    ((push f)ᵀ * M) i k = M (f i) k := push_tr_apply f (M.col k) i

lemma homog_gram (x y : Graded W n) :
    ((homog W n)ᵀ * homog W n) x y =
      (√(x.1.val.factorial:ℝ))⁻¹ * symm (Option W) (Fin n) (pad x) (pad y) *
        (√(y.1.val.factorial:ℝ))⁻¹ := by
  rw [homog,transpose_mul,transpose_mul,diagonal_transpose,symm_tr]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (symm _ _) (symm _ _),symm_idem,
    mul_diagonal,Matrix.mul_assoc,Matrix.mul_assoc,diagonal_mul,
    tr_push_apply,mul_push_apply]

lemma homog_diag_lb (x : Graded W n) :
    ((n.factorial:ℝ)⁻¹)^2 ≤ ((homog W n)ᵀ * homog W n) x x := by
  rw [homog_gram,mul_right_comm,← sq,sq ((n.factorial:ℝ)⁻¹),inv_pow,sq_sqrt (by positivity)]
  refine mul_le_mul ?_ (symm_diag_lb _) (by positivity) (by positivity)
  exact inv_anti₀ (by positivity)
    (by exact_mod_cast Nat.factorial_le (show x.1.val ≤ n by omega))

lemma homog_cross {u : Graded W n → ℝ}
    (hu : ∀ d : Fin (n+1), ∀ x (σ : Equiv.Perm (Fin d.val)), u ⟨d,x ∘ σ⟩ = u ⟨d,x⟩)
    (x y : Graded W n) :
    0 ≤ u x * (((homog W n)ᵀ * homog W n) x y * u y) := by
  rw [homog_gram]
  by_cases h : ∃ σ : Equiv.Perm (Fin n), pad x ∘ σ = pad y
  · obtain ⟨σ,hσ⟩ := h
    rw [pad_symm hu x y σ hσ,← mul_assoc,mul_comm (u y),mul_assoc,← sq]
    have := symm_nonneg (pad x) (pad y)
    positivity
  push Not at h
  simp [symm_entry,h]

lemma homog_lb {u : Graded W n → ℝ}
    (hu : ∀ d : Fin (n+1), ∀ x (σ : Equiv.Perm (Fin d.val)), u ⟨d,x ∘ σ⟩ = u ⟨d,x⟩) :
    ((n.factorial:ℝ)⁻¹)^2 * (u ⬝ᵥ u) ≤
      (homog W n *ᵥ u) ⬝ᵥ (homog W n *ᵥ u) := by
  rw [← quad_gram,quad]
  simp only [dotProduct,mulVec_apply,Matrix.row_apply,Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  refine le_trans ?_ (single_le_sum (fun y _ => homog_cross hu x y) (mem_univ x))
  rw [mul_left_comm (u x) (((homog W n)ᵀ * homog W n) x x)]
  exact mul_le_mul_of_nonneg_right (homog_diag_lb x) (mul_self_nonneg _)

variable [Fintype I]

omit [Fintype W] in
lemma symm_mulVec {X : Matrix (Graded W n) I ℝ} (hX : Symmetric X)
    (v : I → ℝ) (d : Fin (n+1)) (x : Fin d.val → W) (σ : Equiv.Perm (Fin d.val)) :
    (X *ᵥ v) ⟨d,x ∘ σ⟩ = (X *ᵥ v) ⟨d,x⟩ := by
  simp only [mulVec_apply,dotProduct,Matrix.row_apply,hX d x σ]

/-- A contraction can recover the input at cost at most `n!` in the symmetric subspace. -/
lemma homog_recover {X : Matrix (Graded W n) I ℝ} (hX : Symmetric X) :
    ∃ C : Matrix (Graded W n) (Fin n → Option W) ℝ, Small C ∧
      C * (homog W n * X) = (n.factorial:ℝ)⁻¹ • X := by
  let A := (n.factorial:ℝ)⁻¹ • X
  let B := homog W n * X
  have hd : Dom (Aᵀ * (Aᵀ)ᵀ) (Bᵀ * (Bᵀ)ᵀ) := by
    intro v
    rw [transpose_transpose,transpose_transpose,quad_gram,quad_gram]
    unfold A B
    rw [smul_mulVec,dot_scale,← mulVec_mulVec]
    exact homog_lb (symm_mulVec hX v)
  obtain ⟨he,hc⟩ := factor hd
  refine ⟨_,hc.transpose,?_⟩
  have ht := congrArg Matrix.transpose he
  rw [transpose_mul,transpose_transpose,transpose_transpose] at ht
  exact ht

variable {V : Type} [Fintype V]

lemma nuclear_scale_lb (M : Matrix W I ℝ) (r : ℝ) :
    r * nuclear M ≤ nuclear (r • M) := by
  obtain ⟨B,hb,he⟩ := ScaleNuclear.polar M
  have h := (le_abs_self _).trans (ScaleNuclear.dual (r • M) hb)
  rw [ip,transpose_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,← ip,he] at h
  exact h

lemma homog_nuclear {X : Matrix (Graded W n) I ℝ} {Y : Matrix (Graded V n) I ℝ}
    (hX : Symmetric X) (hY : Symmetric Y) :
    (n.factorial:ℝ)⁻¹ ^ 2 * nuclear (X * Yᵀ) ≤
      nuclear ((homog W n * X) * (homog V n * Y)ᵀ) := by
  obtain ⟨A,ha,he⟩ := homog_recover hX
  obtain ⟨B,hb,hf⟩ := homog_recover hY
  have h := ScaleNuclear.contract ((homog W n * X) * (homog V n * Y)ᵀ) ha hb.transpose
  rw [← Matrix.mul_assoc,he,Matrix.mul_assoc,← transpose_mul,hf,transpose_smul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq] at h
  exact (nuclear_scale_lb _ _).trans h

#print axioms homog_nuclear

end LogRank.ScaleAlgebra
