module

public import LogRank.ScaleAlgebra.Slots
public import LogRank.ScaleAlgebra.Reduction
public import LogRank.ScaleAlgebra.Action

/-!
# Permutation terms of the two-copy dual test
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A B W V I J K L : Type} {a b : ℕ}

/-- The pairing of two copies, permuting the slots on both sides. -/
def term [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype W] [Fintype V] (F G : Matrix (A → W) (B → V) ℝ)
    (σ : Equiv.Perm (A ⊕ A)) (τ : Equiv.Perm (B ⊕ B)) : ℝ :=
  ∑ x, ∑ y, (F ⊗ₖ F) (shuffle W σ x) (shuffle V τ y) * (G ⊗ₖ G) x y

lemma pair_fixed {F : Matrix (A → W) (B → V) ℝ} (hf : BiSymmetric F)
    (p : Equiv.Perm A × Equiv.Perm A) (q : Equiv.Perm B × Equiv.Perm B)
    (x : (A → W) × (A → W)) (y : (B → V) × (B → V)) :
    (F ⊗ₖ F) (shuffle W (parallel p) x) (shuffle V (parallel q) y) = (F ⊗ₖ F) x y := by
  simp only [shuffle_parallel,kron_entry,hf _ _ _ _]

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype W] [Fintype V]
  {F G : Matrix (A → W) (B → V) ℝ}

lemma term_parallel (hf : BiSymmetric F) (G : Matrix (A → W) (B → V) ℝ)
    (p : Equiv.Perm A × Equiv.Perm A) (q : Equiv.Perm B × Equiv.Perm B) :
    term F G (parallel p) (parallel q) = ip F G ^ 2 := by
  simp only [term,pair_fixed hf,← ip_sum]
  rw [ip,ip,kron_trans,← mul_kronecker_mul,trace_kronecker,sq]

lemma term_post (hf : BiSymmetric F) (G : Matrix (A → W) (B → V) ℝ)
    (σ : Equiv.Perm (A ⊕ A)) (τ : Equiv.Perm (B ⊕ B))
    (p : Equiv.Perm A × Equiv.Perm A) (q : Equiv.Perm B × Equiv.Perm B) :
    term F G (σ * parallel p) (τ * parallel q) = term F G σ τ := by
  simp only [term,shuffle_mul,pair_fixed hf]

lemma term_pre (F : Matrix (A → W) (B → V) ℝ) (hg : BiSymmetric G)
    (σ : Equiv.Perm (A ⊕ A)) (τ : Equiv.Perm (B ⊕ B))
    (p : Equiv.Perm A × Equiv.Perm A) (q : Equiv.Perm B × Equiv.Perm B) :
    term F G (parallel p * σ) (parallel q * τ) = term F G σ τ := by
  rw [term,term]
  refine Fintype.sum_equiv (shuffle W (parallel p)) _ _ fun x => ?_
  refine Fintype.sum_equiv (shuffle V (parallel q)) _ _ fun y => ?_
  rw [shuffle_mul,shuffle_mul,pair_fixed hg]

theorem term_normal (hf : BiSymmetric F) (hg : BiSymmetric G)
    (σ : Equiv.Perm (A ⊕ A)) (τ : Equiv.Perm (B ⊕ B)) :
    ∃ (S : Finset A) (T : Finset B), term F G σ τ = term F G (exchange S) (exchange T) := by
  obtain ⟨S,p,p',hp⟩ := exchange_normal σ
  obtain ⟨T,q,q',hq⟩ := exchange_normal τ
  refine ⟨S,T,?_⟩
  rw [← term_post hf G σ τ p q,hp,hq,term_pre F hg]

omit [Fintype W] in
lemma append_shuffle (σ : Equiv.Perm (Fin a ⊕ Fin a)) (x : (Fin a → W) × (Fin a → W)) :
    appendEquiv W a a (shuffle W σ x) =
      appendEquiv W a a x ∘ (finSumFinEquiv.permCongr σ) := by
  let e : Fin a ⊕ Fin a ≃ Fin (a+a) := finSumFinEquiv
  let y := (Equiv.sumArrowEquivProdArrow (Fin a) (Fin a) W).symm x
  funext i
  change (Sum.elim (fun k => y (σ (.inl k))) (fun k => y (σ (.inr k)))) (e.symm i) =
    y (e.symm ((e.permCongr σ) i))
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
  cases e.symm i <;> rfl

/-- Evaluate the symmetrized square without changing the word indices of
the input pair. -/
lemma merge_apply (v : (Fin a → W) × (Fin a → W) → ℝ)
    (x : (Fin a → W) × (Fin a → W)) :
    (merge W a a *ᵥ v) (appendEquiv W a a x) =
      (Fintype.card (Equiv.Perm (Fin a ⊕ Fin a)):ℝ)⁻¹ *
        ∑ σ, v (shuffle W σ x) := by
  rw [merge,← mulVec_mulVec,symm_apply,Fintype.card_congr finSumFinEquiv.permCongr]
  congr 1
  symm
  refine Fintype.sum_equiv finSumFinEquiv.permCongr _ _ fun σ => ?_
  rw [← append_shuffle,push_apply,Equiv.symm_apply_apply]

lemma act_apply [Fintype I] [Fintype J] (P : Matrix K I ℝ) (Q : Matrix L J ℝ)
    (M : Matrix I J ℝ) (x : K) (y : L) :
    act P Q M x y = (P *ᵥ (fun i => (Q *ᵥ M.row i) y)) x := by
  rw [act,Matrix.mul_assoc]
  simp only [Matrix.mul_apply,mulVec_apply,dotProduct,Matrix.row_apply,transpose_apply]
  exact sum_congr rfl fun _ _ => congrArg (_ * ·)
    (sum_congr rfl fun _ _ => mul_comm _ _)

lemma tensorSquare_apply (F : Matrix (Fin a → W) (Fin b → V) ℝ)
    (x : (Fin a → W) × (Fin a → W)) (y : (Fin b → V) × (Fin b → V)) :
    tensorSquare F (appendEquiv W a a x) (appendEquiv V b b y) =
      (Fintype.card (Equiv.Perm (Fin a ⊕ Fin a)):ℝ)⁻¹ *
      (Fintype.card (Equiv.Perm (Fin b ⊕ Fin b)):ℝ)⁻¹ *
        ∑ σ, ∑ τ, (F ⊗ₖ F) (shuffle W σ x) (shuffle V τ y) := by
  change act (merge W a a) (merge V b b) (F ⊗ₖ F) _ _ = _
  rw [act_apply,merge_apply]
  simp only [merge_apply,Matrix.row_apply,← Finset.mul_sum,mul_assoc]

/-- Product of identical dual tests with its paired slot indices concatenated. -/
def dualSquare (G : Matrix (Fin a → W) (Fin b → V) ℝ) :
    Matrix (Fin (a+a) → W) (Fin (b+b) → V) ℝ :=
  act (push (appendEquiv W a a)) (push (appendEquiv V b b)) (G ⊗ₖ G)

lemma dualSquare_small {G : Matrix (Fin a → W) (Fin b → V) ℝ} {r : ℝ}
    (hg : Small (r • G)) : Small (r^2 • dualSquare G) := by
  have ht := small_kron hg hg
  rw [smul_kronecker,kronecker_smul,smul_smul,← sq] at ht
  have hl := push_small (appendEquiv W a a).injective
  have hr := push_small (appendEquiv V b b).injective
  rw [dualSquare,← act_scale]
  exact (hl.comp ht).comp hr.transpose

lemma ip_dualSquare (M : Matrix (Fin (a+a) → W) (Fin (b+b) → V) ℝ)
    (G : Matrix (Fin a → W) (Fin b → V) ℝ) :
    ip M (dualSquare G) =
      ∑ x, ∑ y, M (appendEquiv W a a x) (appendEquiv V b b y) * (G ⊗ₖ G) x y := by
  rw [dualSquare,ip_comm,act_adjoint,ip_comm,ip_sum,act,transpose_transpose]
  simp only [mul_push_apply,tr_push_apply]

lemma sum_cross [Fintype I] [Fintype J] [Fintype K] [Fintype L] (f : I → J → K → L → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  simpa only [Fintype.sum_prod_type] using sum_comm (s := univ) (t := univ)
    (f := fun p : I × J => fun q : K × L => f p.1 p.2 q.1 q.2)

theorem dualSquare_average (F G : Matrix (Fin a → W) (Fin b → V) ℝ) :
    ip (tensorSquare F) (dualSquare G) =
      (Fintype.card (Equiv.Perm (Fin a ⊕ Fin a)):ℝ)⁻¹ *
      (Fintype.card (Equiv.Perm (Fin b ⊕ Fin b)):ℝ)⁻¹ * ∑ σ, ∑ τ, term F G σ τ := by
  rw [ip_dualSquare]
  simp only [tensorSquare_apply,term,mul_assoc,Finset.sum_mul,← Finset.mul_sum]
  congr 1
  congr 1
  exact sum_cross (fun x y σ τ =>
    (F ⊗ₖ F) (shuffle W σ x) (shuffle V τ y) * (G ⊗ₖ G) x y)

end LogRank.ScaleAlgebra
