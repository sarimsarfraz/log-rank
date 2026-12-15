module
public import LogRank.TangentArity.Upper

/-! A first-output bound with no cost from spectral truncation. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


variable {X I H W Y V : Type} [Fintype X] [Fintype I] [Fintype H] [Fintype W] [Fintype Y]
  [Fintype V] {μ : Law X} {a : Signal μ V} {C : Mat V} {d b : ℝ}
  {A : Matrix (W × Y) (I × V) ℝ} {F : Matrix (W × Y) H ℝ} {G : Matrix (I × V) H ℝ}

def Single (F : Matrix (W × Y) H ℝ) (b : ℝ) : Prop :=
  ∀ w, hs2 (inspectFront F w) ≤ b * (w ⬝ᵥ w)

def assembly (F : Matrix (W × Y) H ℝ) (z : I × W → ℝ) : Matrix Y (I × H) ℝ :=
  Matrix.of fun y ih => inspectFront F (fun w => z (ih.1,w)) y ih.2

omit [Fintype Y] [Fintype V] in
lemma assembly_eq (F : Matrix (W × Y) H ℝ) (G : Matrix (I × V) H ℝ)
    (z : I × W → ℝ) (hd : 0 < d) :
    inspectFront (view d (d • (F*Gᵀ))) z = √d • assembly F z * (reflect Gᵀ)ᵀ := by
  have he : (√d)⁻¹ * d = √d :=
    by rw [inv_mul_eq_div,div_eq_iff (sqrt_pos.mpr hd).ne',mul_self_sqrt hd.le]
  ext i j
  simp only [inspectFront,view,fold,of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Fintype.sum_prod_type,transpose_apply,reflect,assembly,← mul_assoc (√d)⁻¹ d,he,
    Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun w _ => by ring

lemma Single.assembly_bound (h : Single F b) (z : I × W → ℝ) :
    hs2 (assembly F z) ≤ b * (z ⬝ᵥ z) := by
  simp only [hs2,assembly,of_apply,Fintype.sum_prod_type]
  rw [sum_comm,dotProduct,Fintype.sum_prod_type,Finset.mul_sum]
  exact sum_le_sum fun i _ => h (fun w => z (i,w))

lemma single [DecidableEq I] (h : Upper a C) (hd : 0 < d) (hf : Single F b)
    (hg : Dom (ptr (G*Gᵀ)) (1:Mat V))
    (he : A * ((1:Mat I) ⊗ₖ C) = d • (F*Gᵀ)) :
    Flat a (view d A) (d*b) := by
  intro z
  refine (h.front z).trans ?_
  rw [view_right,he,assembly_eq _ _ _ hd]
  have hh : Op (reflect Gᵀ) 1 := by
    apply reflect_op (t:=1) _ zero_le_one (by norm_num)
    rwa [one_smul,transpose_transpose]
  refine (hh.transpose.hs_right _).trans ?_
  rw [one_pow,one_mul,hs2_scale,sq_sqrt hd.le,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.assembly_bound _) hd.le

end LogRank.TangentArity.Cut
