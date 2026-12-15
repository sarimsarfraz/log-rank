module
public import LogRank.TangentFront.Metric
public import LogRank.TangentSpan.Width

/-!
# The degree-zero field at the start of the iteration
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentFront
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower ScaleNuclear CubeJets TangentAlgebra
open TangentSeed TangentFock ScaleBalance
open Matrix Finset Real
open scoped Classical Matrix Kronecker ComplexOrder

open TangentSpan
variable {X V : Type} [Fintype X] [Fintype V] {n j : ℕ} {P : Mat (V × V)}

/-- With no variables the constant monomial is the unique row. -/
def start (n : ℕ) (t : X → V → ℝ) (x : X) : Matrix (Mono Empty n) V ℝ :=
  Matrix.of fun _ v => t x v

private lemma sum_empty_mono (f : Mono Empty n → ℝ) :
    ∑ i, f i = f (Mono.unit Empty n) := by
  refine sum_eq_single_of_mem _ (mem_univ _) ?_
  exact fun i _ h => (h (Mono.ext (funext fun w => w.elim))).elim

omit [Fintype X] in
lemma start_norm (n : ℕ) (t : X → V → ℝ) (x : X) :
    fnorm (start n t x) = vnorm (t x) := by
  rw [fnorm,hs2,sum_empty_mono,vnorm,dot_sq]
  rfl

lemma start_nuclear (n : ℕ) (μ : Law X) (t : X → V → ℝ) (A : Mat V) :
    nuclear (weightedStack μ (start n t) * A) = nuclear (sample μ t * A) := by
  have he : (weightedStack μ (start n t))ᵀ * weightedStack μ (start n t) =
      (sample μ t)ᵀ * sample μ t := by
    ext i j
    simp only [Matrix.mul_apply,transpose_apply,Fintype.sum_prod_type,sum_empty_mono]
    rfl
  simpa only [transpose_transpose] using product_eq he Aᵀ

omit [Fintype X] in
lemma start_bad (n : ℕ) (t : X → V → ℝ) (x : X)
    (hp : Pᵀ = P) (hv : P *ᵥ prodVec (t x) (t x) = 0) :
    bad P (start n t x) = 0 := by
  have he : (start n t x ⊗ₖ start n t x) * P = 0 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    change ∑ k, prodVec (t x) (t x) k * P k j = 0
    rw [← hp] at hv
    simp_rw [mul_comm (prodVec (t x) (t x) _)]
    exact congrFun hv j
  rw [bad,sqCoeffs,Matrix.mul_assoc,he,Matrix.mul_zero]

omit [Fintype X] [Fintype V] in
lemma start_grades (n : ℕ) (t : X → V → ℝ) (x : X) (hj : 0 < j) :
    grade j (start n t x) = 0 := by
  ext i v
  simp [grade,slice_entry,Mono.deg,hj.ne]

omit [Fintype X] [Fintype V] in
lemma start_bottom (n : ℕ) (t : X → V → ℝ) (x : X) :
    grade 0 (start n t x) = start n t x := by
  ext i v
  simp [grade,slice_entry,Mono.deg]

lemma start_width (n : ℕ) (μ : Law X) (t : X → V → ℝ) :
    Width μ (fun x => coords (start n t x)) (Fintype.card V:ℝ) := by
  let A : Matrix (Mono Empty n × V) V ℝ := Matrix.of fun i v => if i.2 = v then 1 else 0
  refine ⟨V,inferInstance,A,t,le_rfl,fun x _ => ?_⟩
  funext i
  simp [mulVec_apply,dotProduct,A,coords,start]

lemma start_grade_width (n : ℕ) (μ : Law X) (t : X → V → ℝ) (j : ℕ) :
    Width μ (fun x => coords (grade j (start n t x)))
      (if j = 0 then (Fintype.card V:ℝ) else 0) := by
  cases j with
  | zero => simpa only [start_bottom,ite_true] using start_width n μ t
  | succ j =>
    refine Width.trivial _ (by simp) ?_
    exact fun x _ => by rw [start_grades _ _ _ (by omega)]; rfl

end LogRank.TangentFront

