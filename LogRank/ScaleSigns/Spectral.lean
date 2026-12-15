module
public import LogRank.ScaleSigns.Scalar

/-! Spectral comparison in two different real orthogonal bases. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleSigns
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
  {A B H : Mat I} {r c D : ℝ} {n p : ℕ}

variable [DecidableEq I] (e f : Frame I) (x y : I → ℝ)

def rot (A : Mat I) := e.Uᵀ * A * f.U

lemma rot_ip (A B : Mat I) : ip (rot e f A) (rot e f B) = ip A B := by
  rw [rot,rot,ScaleNuclear.right_adjoint,Matrix.mul_assoc _ f.U,f.right,Matrix.mul_one,
    ip_adjoint,transpose_transpose,← Matrix.mul_assoc,e.right,Matrix.one_mul]

lemma op_pow (m : ℕ) : (e.op x)^m = e.op fun i => (x i)^m := by
  induction m with
  | zero => simp only [pow_zero,e.op_one]
  | succ m ih => simp only [pow_succ,ih,e.op_mul]

lemma rot_left (A : Mat I) (i j : I) :
    rot e f (e.op x * A) i j = x i * rot e f A i j := by
  rw [rot,← Matrix.mul_assoc,e.act_op,Matrix.mul_assoc (diagonal x),
    Matrix.mul_assoc (diagonal x),diagonal_mul]
  rfl

lemma rot_right (A : Mat I) (i j : I) :
    rot e f (A * f.op y) i j = rot e f A i j * y j := by
  rw [rot,← Matrix.mul_assoc,Matrix.mul_assoc _ (f.op y),f.op_act,
    ← Matrix.mul_assoc,mul_diagonal]
  rfl

lemma rot_diff (i j : I) :
    rot e f (e.op x - f.op y) i j = (x i - y j) * rot e f 1 i j := by
  have hl := rot_left e f x 1 i j
  have hr := rot_right e f y 1 i j
  rw [Matrix.mul_one] at hl
  rw [Matrix.one_mul] at hr
  have h : rot e f (e.op x - f.op y) = rot e f (e.op x) - rot e f (f.op y) := by
    rw [rot,Matrix.mul_sub,Matrix.sub_mul]
    rfl
  rw [h,Matrix.sub_apply,hl,hr,sub_mul,mul_comm (y j)]

lemma frame_test (hn : Even n) (hr : r^2 = 1)
    (h : e.op x - f.op y = (2*r) • H) :
    r * ip H ((e.op x)^(n+1) - (f.op y)^(n+1)) ≤
      2*(n+1:ℝ) * (ip H ((e.op x)^n * H) + ip H (H * (f.op y)^n)) := by
  simp only [op_pow,← rot_ip e f H,ip_sum,rot_diff,rot_left,rot_right,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => odd_test hn hr ?_
  rw [← rot_diff,h,rot,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]
  rfl

lemma diag (h : Aᵀ = A) : ∃ (g : Frame I) (z : I → ℝ), g.op z = A := by
  have ha : A.IsHermitian := by
    rw [IsHermitian,conjTranspose_eq_transpose_of_trivial,h]
  exact ⟨_,_,spectral ha⟩

theorem exchange (hn : Even n) (hr : r^2 = 1)
    (ha : Aᵀ = A) (hb : Bᵀ = B) (hh : Hᵀ = H) (h : A - B = (2*r) • H) :
    r * ((H * A^(n+1)).trace - (H * B^(n+1)).trace) ≤
      2*(n+1:ℝ) * ((H^2 * A^n).trace + (H^2 * B^n).trace) := by
  obtain ⟨g,z,rfl⟩ := diag ha
  obtain ⟨k,t,rfl⟩ := diag hb
  have hh' := frame_test g k z t hn hr h
  rw [ip,ip,ip,hh,Matrix.mul_sub,trace_sub,← Matrix.mul_assoc,
    trace_mul_cycle,← Matrix.mul_assoc H H] at hh'
  rwa [sq]

end LogRank.ScaleSigns
