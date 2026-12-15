module
public import LogRank.TangentOptimize.Pair

/-! Action through fixed maps and annihilation of constants up to the prescribed tolerance. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable (W : Matrix (X × U) X ℝ)

omit [Fintype U] [Fintype V] in
lemma action_congr (hw : ∀ x i y, μ y = 0 → W (x,i) y = 0)
    {f g : X → V → ℝ} (h : ∀ x, 0 < μ x → f x = g x) : action W f = action W g := by
  ext x i
  apply sum_congr rfl
  intro y _
  rcases (μ.nn y).eq_or_lt with hy|hy
  · rw [hw x i.1 y hy.symm,zero_mul,zero_mul]
  rw [h y hy]

omit [Fintype U] [Fintype V] in
lemma action_sub (f g : X → V → ℝ) :
    action W (f-g) = action W f - action W g := by
  ext x i
  simp [action,mul_sub,Finset.sum_sub_distrib]

omit [Fintype U] [Fintype V] in
lemma action_add (f g : X → V → ℝ) :
    action W (f+g) = action W f + action W g := by
  ext x i
  simp [action,mul_add,Finset.sum_add_distrib]

omit [Fintype U] [Fintype V] in
lemma action_smul (f : X → V → ℝ) (c : ℝ) :
    action W (c • f) = c • action W f := by
  ext x i
  simp only [action,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Fintype U] [Fintype Y] in
lemma action_linear (F : Matrix Y V ℝ) (f : X → V → ℝ) :
    action W (fun x => F *ᵥ f x) = move (fun _ => F) (action W f) := by
  ext x i
  simp only [action,move,liftField,mulVec,dotProduct,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma action_constant {a ε : ℝ} (h : rms μ (action W (fun _ (_ : Unit) => 1)) ≤ ε)
    {c : V → ℝ} (hc : vnorm c ≤ a) :
    rms μ (action W fun _ => c) ≤ a * ε := by
  have he : action W (fun _ => c) =
      fun x => prodVec (fun u => action W (fun _ (_ : Unit) => 1) x (u,())) c := by
    ext x i
    simp [action,prodVec,Finset.sum_mul]
  have ha := (vnorm_nn _).trans hc
  rw [he]
  refine (rms_comp ha (g := action W (fun _ (_ : Unit) => 1)) ?_).trans
    (mul_le_mul_of_nonneg_left h ha)
  intro x _
  rw [vnorm_prod,mul_comm]
  have hh (v : U × Unit → ℝ) : vnorm (fun u => v (u,())) = vnorm v := by
    simp [vnorm,dotProduct,Fintype.sum_prod_type]
  rw [hh]
  exact mul_le_mul_of_nonneg_right hc (vnorm_nn _)

omit [Fintype X] in
lemma adjoint_formula (D : Matrix Y (Z × V) ℝ) (a : X → Z → ℝ) (h : X → Y → ℝ) (x : X) :
    adjointField D a h x = (ScaleModel.slice D (a x))ᵀ *ᵥ h x := by
  ext i
  simp only [adjointField,ScaleModel.slice,mulVec,dotProduct,transpose_apply,
    Matrix.mul_apply,inject,Matrix.of_apply,Fintype.sum_prod_type,Matrix.one_apply]
  rw [sum_comm]
  simp [Finset.sum_mul,mul_assoc]

end LogRank.TangentOptimize
