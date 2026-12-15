module

public import LogRank.ScaleAffine.Interface

/-!
# Cross-covariances and bilinear scalar probes
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAffine
open MvPolynomial Finset Matrix ScaleFock Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel
open scoped Classical Matrix


variable {V U T X : Type} [Fintype U] [Fintype T] [Fintype X]

/-- Sum of outer products, allowing unrelated coefficient families. -/
def cross (a b : U → V → ℝ) : Mat V := ∑ u, vecMulVec (a u) (b u)

lemma cross_transpose (a b : U → V → ℝ) :
    (cross a b)ᵀ = cross b a := by simp [cross,transpose_sum,transpose_vecMulVec]

@[simp] lemma cross_zero_left (a : U → V → ℝ) : cross 0 a = 0 := by
  ext
  simp [cross,Matrix.sum_apply,vecMulVec]

@[simp] lemma cross_zero_right (a : U → V → ℝ) : cross a 0 = 0 := by
  ext
  simp [cross,Matrix.sum_apply,vecMulVec]

lemma cross_sub_left (a c b : U → V → ℝ) :
    cross (a-c) b = cross a b - cross c b := by
  ext
  simp [cross,Matrix.sum_apply,vecMulVec,sub_mul,sum_sub_distrib]

lemma cross_split (a b : U → V → ℝ) (c d : T → V → ℝ) :
    cross (Sum.elim a c) (Sum.elim b d) = cross a b + cross c d := by
  simp [cross,Fintype.sum_sum_type]

lemma cross_matrix (A B : Matrix V U ℝ) : cross A.col B.col = A * Bᵀ := by
  ext i j
  simp only [cross,Matrix.sum_apply,vecMulVec,of_apply,col_apply,Matrix.mul_apply,transpose_apply]

lemma cross_root [Fintype V] {Γ : Mat V} (hΓ : Γ.PosSemidef) :
    cross (root hΓ).col (root hΓ).col = Γ := by
  rw [cross_matrix,root_symm,root_mul]

def weighted (μ : Law X) (r : X → V → ℝ) (x : X) := Real.sqrt (μ x) • r x

lemma cross_weighted (μ : Law X) (r w : X → V → ℝ) :
    cross (weighted μ r) (weighted μ w) = moment μ r w := by
  ext i j
  simp only [cross,weighted,moment,Matrix.sum_apply,Matrix.smul_apply,
    Pi.smul_apply,smul_eq_mul,vecMulVec,of_apply]
  exact sum_congr rfl fun x _ => by rw [mul_mul_mul_comm,Real.mul_self_sqrt (μ.nn x)]

variable [Fintype V]

/-- Evaluate a scalar bilinear kernel on a matrix by contraction in the
standard basis. This is linear even before imposing bilinearity on the kernel. -/
def probe (K : (V → ℝ) → (V → ℝ) → ℝ) (M : Mat V) : ℝ :=
  ∑ i, ∑ j, M i j * K (Pi.single i 1) (Pi.single j 1)

def Resolves (K : (V → ℝ) → (V → ℝ) → ℝ) : Prop :=
  ∀ x y, probe K (vecMulVec x y) = K x y

variable {K : (V → ℝ) → (V → ℝ) → ℝ}

lemma probe_add (K : (V → ℝ) → (V → ℝ) → ℝ) (M N : Mat V) :
    probe K (M+N) = probe K M + probe K N := by
  simp only [probe,Matrix.add_apply,add_mul,sum_add_distrib]

@[simp] lemma probe_zero (K : (V → ℝ) → (V → ℝ) → ℝ) :
    probe K 0 = 0 := by simp [probe]

lemma probe_sum (K : (V → ℝ) → (V → ℝ) → ℝ) (M : U → Mat V) :
    probe K (∑ u, M u) = ∑ u, probe K (M u) := by
  simp only [probe,Matrix.sum_apply,Finset.sum_mul]
  rw [sum_comm (f := fun u i => ∑ j, M u i j * _)]
  exact sum_congr rfl fun _ _ => sum_comm

lemma Resolves.cross (h : Resolves K) (a b : U → V → ℝ) :
    probe K (ScaleAffine.cross a b) = ∑ u, K (a u) (b u) := by
  rw [ScaleAffine.cross,probe_sum]
  exact sum_congr rfl fun _ _ => h _ _

lemma Resolves.moment (h : Resolves K) (μ : Law X) (r w : X → V → ℝ) :
    probe K (ScaleModel.moment μ r w) = μ.E (fun x => K (r x) (w x)) := by
  rw [ScaleModel.moment,probe_sum,Law.E]
  refine sum_congr rfl fun x _ => ?_
  rw [← h]
  simp only [probe,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

lemma Resolves.scale (h : Resolves K) (x y : V → ℝ) (s t : ℝ) :
    K (s • x) (t • y) = (s*t) * K x y := by
  rw [← h,← h x y]
  simp only [probe,vecMulVec,of_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end LogRank.ScaleAffine
