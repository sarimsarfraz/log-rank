module
public import LogRank.TangentArity.Upper
public import LogRank.TangentArity.Pencil

/-! Factoring through a marked family of columns. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


variable {X I H W Y V : Type} [Fintype X] [Fintype I] [Fintype H] [Fintype W] [Fintype Y]
  [Fintype V] {μ : Law X} {a : Signal μ V} {C : Mat V} {d b : ℝ}
  {A : Matrix (W × Y) (I × V) ℝ} {F : Matrix (W × Y) (H × X) ℝ}
  {B : Matrix (H × X) V ℝ}

def marked (u : X → I → ℝ) (B : Matrix (H × X) V ℝ) : Matrix (I × V) (H × X) ℝ :=
  Matrix.of fun iv hx => u hx.2 iv.1 * B hx iv.2

def place (u : X → I → ℝ) (F : Matrix (W × Y) (H × X) ℝ) :
    Matrix ((I × W) × Y) (H × X) ℝ :=
  Matrix.of fun iwy hx => u hx.2 iwy.1.1 * F (iwy.1.2,iwy.2) hx

omit [Fintype I] [Fintype W] [Fintype Y] [Fintype V] in
lemma view_marked (F : Matrix (W × Y) (H × X) ℝ) (u : X → I → ℝ)
    (B : Matrix (H × X) V ℝ) (hd : 0 < d) :
    view d (d • (F*(marked u B)ᵀ)) = √d • place u F * B := by
  have he : (√d)⁻¹ * d = √d :=
    by rw [inv_mul_eq_div,div_eq_iff (sqrt_pos.mpr hd).ne',mul_self_sqrt hd.le]
  ext i j
  simp only [view,fold,marked,place,of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    transpose_apply,← mul_assoc (√d)⁻¹ d,he,Finset.mul_sum]
  exact sum_congr rfl fun k _ => by ring

omit [Fintype X] [Fintype H] in
lemma place_column (J : Mat (I × W)) (u : X → I → ℝ) (F : Matrix (W × Y) (H × X) ℝ)
    (d : ℝ) (h : H) (x : X) :
    (project J (√d • place u F)).col (h,x) =
      ((√d • ScaleModel.slice J (u x)) ⊗ₖ (1:Mat Y)) *ᵥ F.col (h,x) := by
  ext i
  simp only [Matrix.col_apply,project,Matrix.mul_apply,mulVec_apply,dotProduct,Matrix.row_apply,
    place,of_apply,Matrix.smul_apply,smul_eq_mul,kron_entry,Fintype.sum_prod_type,
    slice_entry,Finset.sum_mul,Finset.mul_sum]
  simp only [Matrix.one_apply,ite_mul,mul_ite,mul_one,mul_zero,zero_mul,sum_ite_eq,mem_univ,ite_true]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true]
  exact sum_congr rfl fun w _ => by ring

lemma marked_image [DecidableEq I] (J : Mat (I × W)) (u : X → I → ℝ)
    (h : Upper a C) (hd : 0 < d) (hb : Op B 1)
    (he : A * ((1:Mat I) ⊗ₖ C) = d • (F*(marked u B)ᵀ)) :
    μ.E (fun x => vnorm (project J (view d A) *ᵥ a.v x)^2) ≤
      ∑ x, ∑ j, vnorm (((√d • ScaleModel.slice J (u x)) ⊗ₖ (1:Mat Y)) *ᵥ F.col (j,x))^2 := by
  refine (h.energy A J).trans ?_
  rw [he,view_marked F u B hd,project,← Matrix.mul_assoc]
  refine (hb.hs_right _).trans ?_
  rw [one_pow,one_mul,← project,hs2_cols,Fintype.sum_prod_type,sum_comm]
  simp only [place_column,vnorm_sq,le_refl]

end LogRank.TangentArity.Cut
