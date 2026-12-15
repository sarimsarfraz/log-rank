module
public import LogRank.TangentOptimize.Certificate
public import LogRank.TangentQuantum.Rotations

/-! The identity starting test as an admissible column on the mark space. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


def column (U : Type) [Fintype U] : Matrix (U × U) Unit ℝ :=
  Matrix.of fun i _ => seed Unit U () i

omit [Fintype X] in
lemma column_apply (X U : Type) [Fintype U] :
    (fun _ : X => column U *ᵥ (fun _ => 1)) = seed X U := by
  ext x i
  simp [column,mulVec_apply,dotProduct,seed]

lemma column_op (hu : 0 < Fintype.card U) : Op (column U) 1 := by
  refine ⟨zero_le_one,fun v => ?_⟩
  have h : column U *ᵥ v = v () • seed Unit U () := by
    ext i
    simp [column,mulVec_apply,dotProduct,mul_comm]
  rw [h,vnorm_scale,seed_norm _ _ hu,mul_one,one_mul]
  simp [vnorm,dotProduct,← sq,Real.sqrt_sq_eq_abs]

lemma column_adm (hu : 0 < Fintype.card U) : Admissible (column U) 1 := by
  have hp : 0 < (Fintype.card U : ℝ) := Nat.cast_pos.mpr hu
  have he : √(Fintype.card U : ℝ) • tilt (column U) =
      (push fun i : U => (i,()))ᵀ := by
    ext i ⟨j,u⟩
    simp [column,seed,tilt,push,eq_comm,mul_ite,mul_inv_cancel₀ (sqrt_pos.mpr hp).ne']
  refine ⟨column_op hu,?_⟩
  rw [he]
  exact (Op.push (fun _ _ h => congrArg Prod.fst h)).transpose

lemma unit_bdd (μ : Law X) : Bdd μ (fun _ (_ : Unit) => 1) 1 :=
  signal_bdd (unitSignal μ)

end LogRank.TangentOptimize
