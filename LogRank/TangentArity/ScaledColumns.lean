module
public import LogRank.TangentArity.Columns

/-! Compression bounds on the anchor and on the marked, attenuated columns. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

variable {X I V : Type} [Fintype X] [Fintype I] [Fintype V]
  [DecidableEq I] [DecidableEq V] {μ : Law X} (u : Signal μ I) (a : Signal μ V)

def rescale {Z : Type} (F : Bin V → Matrix Z X ℝ) :=
  joinCols (fun j => (√(height j))⁻¹ • F j)

omit [DecidableEq V] in
lemma rescale_gram {Z : Type} (F : Bin V → Matrix Z X ℝ)
    (h : 0 < Fintype.card V) :
    rescale (V:=V) F * (rescale (V:=V) F)ᵀ =
      ∑ j, (height j)⁻¹ • (F j * (F j)ᵀ) := by
  rw [rescale,join_product]
  refine sum_congr rfl fun j _ => ?_
  rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← mul_inv,
    mul_self_sqrt (height_pos h j).le]

def normalizeAnchor := (rescale (V:=V) (anchor a))ᵀ

lemma anchor_op : Op (normalizeAnchor a) 1 := by
  apply op_of_gram (t:=1) _ zero_le_one (by norm_num)
  rw [one_smul,normalizeAnchor,transpose_transpose,rescale_gram _ (dimension a.ensemble.state)]
  conv_rhs => rw [← (slices a.ensemble.state).total]
  refine Dom.sum _ fun j _ v => ?_
  rw [anchor,transpose_mul,Measurement.symm,← Matrix.mul_assoc,Matrix.mul_assoc _ (points _),
    point_cov,quad_smul,inv_mul_eq_div]
  rw [div_le_iff₀' (height_pos (dimension a.ensemble.state) _)]
  simpa only [← quad_compress,Measurement.symm] using slices_bound a.ensemble.state j v

def filteredImage (L : Bin V → Mat (I × V)) := fun j => L j * filtered u a j

lemma image_weight (L : Bin V → Mat (I × V)) (h : ∀ j, Op (L j) 1) :
    Weighted μ (joinCols (filteredImage u a L)) := by
  intro x
  refine (sum_le_sum fun j _ => ?_).trans (weighted u a x)
  change vnorm ((L j * filtered u a j).col x)^2 ≤ vnorm ((filtered u a j).col x)^2
  rw [col_mul,vnorm_sq,vnorm_sq]
  exact (h j).small _

lemma image_bound (L : Bin V → Mat (I × V))
    (h : ∀ j,
      let R := Compression.block (u.prod a).ensemble.state (Second.test (u.prod a).ensemble.state) j
      Dom (L j*R*(L j)ᵀ) R) :
    let G := rescale (V:=V) (filteredImage u a L)
    Dom (ptr (G*Gᵀ)) (1:Mat V) := by
  let ρ := (u.prod a).ensemble.state
  have hd := dimension ρ.marginal
  dsimp only
  rw [rescale_gram _ hd]
  have he (f : Bin V → Mat (I × V)) : ptr (∑ j, f j) = ∑ j, ptr (f j) := by
    ext i k
    simp only [ptr,Matrix.sum_apply,of_apply]
    exact sum_comm
  rw [he]
  conv_rhs => rw [← (slices ρ.marginal).total]
  refine Dom.sum _ fun j _ => ?_
  rw [ptr_scale,filteredImage,transpose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (filtered u a j),filtered_cov]
  intro v
  rw [quad_smul,inv_mul_eq_div,div_le_iff₀' (height_pos hd _)]
  exact (ptr_dom (h j) v).trans (trace_le ρ j v)

end LogRank.TangentArity.Cut
