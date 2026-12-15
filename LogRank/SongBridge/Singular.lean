module
public import LogRank.SongZhang.Least
public import LogRank.SongZhang.MixedSpec

/-!
# A reduced real singular value decomposition

Diagonalize the column Gram matrix and keep precisely the positive
eigenvalues. All singular vectors in the decomposition have positive
singular value. This handles zero rows and columns of the weighted matrix.
-/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Bridge
open Entropy PowersEntropy Gram Finset Matrix Real
open scoped Classical Matrix ComplexOrder

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq ι]

structure SVD (M : Matrix X Y ℝ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  U : Matrix X ι ℝ
  V : Matrix Y ι ℝ
  σ : ι → ℝ
  pos : ∀ i, 0 < σ i
  left : Uᵀ * U = 1
  right : Vᵀ * V = 1
  split : M = U * diagonal σ * Vᵀ

lemma diag_cancel {σ : ι → ℝ} (h : ∀ i, 0 < σ i) :
    diagonal σ * diagInv σ = 1 := by
  rw [diagInv,diagonal_mul_diagonal,← diagonal_one]
  exact congrArg _ (funext fun i => mul_inv_cancel₀ (h i).ne')

lemma cancel_diag {σ : ι → ℝ} (h : ∀ i, 0 < σ i) :
    diagInv σ * diagonal σ = 1 := by
  rw [diagInv,diagonal_mul_diagonal,← diagonal_one]
  exact congrArg _ (funext fun i => inv_mul_cancel₀ (h i).ne')

namespace SVD
variable {M : Matrix X Y ℝ} (e : SVD M ι)

lemma first : M * e.V * diagInv e.σ = e.U := by
  conv_lhs => lhs; lhs; rw [e.split]
  rw [Matrix.mul_assoc _ e.Vᵀ,e.right,Matrix.mul_one,Matrix.mul_assoc,
    diag_cancel e.pos,Matrix.mul_one]

lemma second : Mᵀ * e.U * diagInv e.σ = e.V := by
  conv_lhs => lhs; lhs; arg 1; rw [e.split]
  rw [transpose_mul,transpose_mul,transpose_transpose,diagonal_transpose,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ e.Uᵀ,e.left,Matrix.mul_one,
    Matrix.mul_assoc,diag_cancel e.pos,Matrix.mul_one]

include e in
lemma size : Fintype.card ι ≤ M.rank := by
  rw [← Matrix.rank_one (R := ℝ)]
  calc
    _ = (e.Uᵀ * e.U).rank := by rw [e.left]
    _ ≤ e.U.rank := rank_mul_le_right _ _
    _ = (M * e.V * diagInv e.σ).rank := by rw [e.first]
    _ ≤ M.rank := (rank_mul_le_left _ _).trans (rank_mul_le_left _ _)

lemma mass : ∑ i, (e.σ i)^2 = hs2 M := by
  conv_rhs => rw [e.split]
  rw [hs2_right (show e.Vᵀ * e.Vᵀᵀ = 1 by rw [transpose_transpose,e.right]),
    hs2_left e.left,hs2_tr,diagonal_transpose,diagonal_mul_diagonal,trace_diagonal]
  simp only [sq]

end SVD

omit [Fintype Y] in
private lemma orth_columns [DecidableEq Y] (A : Matrix X Y ℝ) (f : Y → ℝ)
    (h : Aᵀ * A = diagonal f) (S : Finset Y) :
    let B := Matrix.of fun x (i : S) => A x i.val
    Bᵀ * B = diagonal (fun i : S => f i.val) := by
  intro B
  ext i j
  change (Aᵀ * A) i.val j.val = _
  rw [h]
  simp [diagonal_apply]

private lemma capture [DecidableEq Y] (M : Matrix X Y ℝ) (e : Frame Y)
    (f : Y → ℝ) (hn : ∀ i, 0 ≤ f i)
    (h : (M * e.U)ᵀ * (M * e.U) = diagonal f) :
    let S := univ.filter (fun i => 0 < f i)
    let V := Matrix.of fun y (i : S) => e.U y i.val
    M * V * Vᵀ = M := by
  intro S V
  have hz (i : Y) (hi : i ∉ S) : (M * e.U).col i = 0 := by
    rw [← dot_eq_zero,← gram_dot,h,diagonal_apply_eq]
    exact le_antisymm (le_of_not_gt (fun hp => hi (mem_filter.mpr ⟨mem_univ _,hp⟩))) (hn i)
  have he : M * e.U * e.Uᵀ = M := by rw [Matrix.mul_assoc,e.right,Matrix.mul_one]
  refine Eq.trans ?_ he
  ext x y
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine Eq.trans (sum_coe_sort S (fun i => (M*e.U) x i * e.Uᵀ i y)) ?_
  refine sum_subset (subset_univ _) fun i _ hi => ?_
  have ht : (M*e.U) x i = 0 := congrFun (hz i hi) x
  rw [ht,zero_mul]

theorem svd (M : Matrix X Y ℝ) : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι),
    Nonempty (SVD M ι) := by
  have hg := gram_psd M
  let e := frame hg.isHermitian
  let f := hg.isHermitian.eigenvalues
  have hn (i : Y) : 0 ≤ f i := spectral_nn hg i
  have he : e.op f = Mᵀ * M := spectral _
  have h : (M * e.U)ᵀ * (M * e.U) = diagonal f := by
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Mᵀ,← he,← Matrix.mul_assoc,
      e.act_op,Matrix.mul_assoc,e.left,Matrix.mul_one]
  let S := univ.filter (fun i => 0 < f i)
  let V := Matrix.of fun y (i : S) => e.U y i.val
  let σ (i : S) := √(f i.val)
  let U := M * V * diagInv σ
  have hp (i : S) : 0 < σ i := sqrt_pos.mpr (mem_filter.mp i.property).2
  have hv : Vᵀ * V = 1 := by
    simpa only [diagonal_one] using orth_columns e.U (fun _ => 1) (by rw [diagonal_one,e.left]) S
  have hm : (M*V)ᵀ * (M*V) = diagonal σ * diagonal σ := by
    rw [diagonal_mul_diagonal]
    have hs : (fun i : S => σ i * σ i) = fun i : S => f i.val := by
      ext i
      exact mul_self_sqrt (hn _)
    rw [hs]
    exact orth_columns (M*e.U) f h S
  have hu : Uᵀ * U = 1 := by
    unfold U
    have hs : (diagInv σ)ᵀ = diagInv σ := diagonal_transpose _
    rw [transpose_mul,hs,Matrix.mul_assoc,← Matrix.mul_assoc (M*V)ᵀ,hm,Matrix.mul_assoc _ (diagonal σ),
      diag_cancel hp,Matrix.mul_one,cancel_diag hp]
  refine ⟨S,inferInstance,inferInstance,⟨⟨U,V,σ,hp,hu,hv,?_⟩⟩⟩
  unfold U
  rw [Matrix.mul_assoc (M*V),cancel_diag hp,Matrix.mul_one]
  exact (capture M e f hn h).symm

end LogRank.SongZhang.Bridge
