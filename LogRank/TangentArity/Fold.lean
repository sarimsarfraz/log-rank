module
public import LogRank.TangentArity.Adjoint

/-!
# Moving the mark to the output of a cut

The distinguished input is moved next to the selected output slots.
This operation preserves the Hilbert--Schmidt norm. The normalization
by the square root of the mark dimension preserves operator bounds.
-/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


variable {I W Y V : Type} [Fintype I] [Fintype W] [Fintype Y] [Fintype V]
  {d P : ℝ} {A : Matrix (W × Y) (I × V) ℝ}

def fold (A : Matrix (W × Y) (I × V) ℝ) : Matrix ((I × W) × Y) V ℝ :=
  Matrix.of fun iwy v => A (iwy.1.2,iwy.2) (iwy.1.1,v)

def unfoldMark (T : Matrix ((I × W) × Y) V ℝ) : Matrix (W × Y) (I × V) ℝ :=
  Matrix.of fun wy iv => T ((iv.1,wy.1),wy.2) iv.2

def view (d : ℝ) (A : Matrix (W × Y) (I × V) ℝ) := (√d)⁻¹ • fold A

def restore (d : ℝ) (T : Matrix ((I × W) × Y) V ℝ) := √d • unfoldMark T

variable (A) (T : Matrix ((I × W) × Y) V ℝ)

lemma fold_hs : hs2 (fold A) = hs2 A := by
  simp only [hs2,fold,of_apply,Fintype.sum_prod_type]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

lemma unfold_hs : hs2 (unfoldMark T) = hs2 T := (fold_hs (unfoldMark T)).symm

lemma view_hs (hd : 0 ≤ d) : hs2 (view d A) = hs2 A/d := by
  rw [view,hs2_scale,fold_hs,inv_pow,sq_sqrt hd,inv_mul_eq_div]

lemma restore_hs (hd : 0 ≤ d) : hs2 (restore d T) = d*hs2 T := by
  rw [restore,hs2_scale,unfold_hs,sq_sqrt hd]

omit [Fintype I] [Fintype W] [Fintype Y] [Fintype V] in
lemma restore_view (hd : 0 < d) : restore d (view d A) = A := by
  ext i j
  simp [restore,unfoldMark,view,fold,(sqrt_pos.mpr hd).ne']

omit [Fintype W] [Fintype Y] in
lemma view_right [DecidableEq I] (C : Mat V) :
    view d A * C = view d (A * ((1:Mat I) ⊗ₖ C)) := by
  rw [view,view,Matrix.smul_mul]
  congr 1
  ext i j
  simp [fold,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite]

omit [Fintype V] in
lemma view_left [DecidableEq I] (H : Mat W) :
    project ((1:Mat I) ⊗ₖ H) (view d A) = view d ((H ⊗ₖ (1:Mat Y))*A) := by
  rw [project,view,view,Matrix.mul_smul]
  congr 1
  ext i j
  simp [fold,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite]

omit [Fintype W] [Fintype Y] in
lemma fold_act [DecidableEq I] (v : V → ℝ) (i : I) (w : W) (y : Y) :
    (fold A *ᵥ v) ((i,w),y) = (A *ᵥ embedVec i v) (w,y) := by
  simp [fold,mulVec_apply,dotProduct,embedVec,Fintype.sum_prod_type,mul_ite]

lemma embed_sq [DecidableEq I] (v : V → ℝ) (i : I) :
    embedVec i v ⬝ᵥ embedVec i v = v ⬝ᵥ v := by
  simp [dot_sq,embedVec,Fintype.sum_prod_type,ite_pow]

variable {A}

lemma view_op (h : Op A P) (hd : 0 < d) (hi : (Fintype.card I:ℝ) ≤ d) :
    Op (view d A) P := by
  refine ⟨h.nn,fun v => ?_⟩
  rw [vnorm_iff (mul_nonneg h.nn (vnorm_nn _)),mul_pow,vnorm_sq,view,
    smul_mulVec,dot_scale,inv_pow,sq_sqrt hd.le,inv_mul_eq_div,div_le_iff₀ hd]
  simp only [dot_sq (fold A *ᵥ v),Fintype.sum_prod_type,fold_act]
  calc
    _ ≤ ∑ _i : I, P^2*(v ⬝ᵥ v) := by
      refine sum_le_sum fun i _ => ?_
      simpa only [embed_sq,dot_sq (A *ᵥ embedVec i v),Fintype.sum_prod_type]
        using h.quad (embedVec i v)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,mul_comm]
      exact mul_le_mul_of_nonneg_left hi (mul_nonneg (sq_nonneg _) (dot_nn _))


omit [Fintype I] [Fintype V] in
lemma row_entry [DecidableEq W] (y : Y → ℝ) (i : I) (w : W) (v : V) :
    rowMap (view d A) y (i,w) v = (√d)⁻¹ * (Aᵀ *ᵥ embedVec w y) (i,v) := by
  simp [rowMap,view,fold,mulVec_apply,dotProduct,Fintype.sum_prod_type,
    embedVec,Finset.mul_sum,mul_assoc,mul_comm]

lemma view_cap (h : Op A P) (hd : 0 < d) {r : ℝ} (hr : Fintype.card W * P^2 ≤ r*d) :
    RowCap (view d A) r := by
  intro y
  simp only [hs2,Fintype.sum_prod_type,row_entry,mul_pow,← Finset.mul_sum,inv_pow,
    sq_sqrt hd.le]
  rw [inv_mul_eq_div,div_le_iff₀ hd,sum_comm]
  calc
    _ ≤ ∑ _w : W, P^2*(y ⬝ᵥ y) := by
      refine sum_le_sum fun w _ => ?_
      simpa only [embed_sq,dot_sq (Aᵀ *ᵥ embedVec w y),Fintype.sum_prod_type]
        using h.transpose.quad (embedVec w y)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,← mul_assoc,mul_right_comm r]
      exact mul_le_mul_of_nonneg_right hr (dot_nn _)

end LogRank.TangentArity.Cut
