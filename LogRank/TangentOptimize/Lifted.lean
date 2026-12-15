module
public import LogRank.TangentOptimize.Jacobian

/-! Lifting the normal equation to the full program register. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {T : Matrix Z V ℝ} {B : Matrix Y (V × S) ℝ} {J : Matrix Y V ℝ}
    {s : S → ℝ}

lemma evaluate_one (V : Type) [Fintype V] [DecidableEq (V × S)] (hs : s ⬝ᵥ s = 1) :
    evaluate (1 : Mat (V × S)) s = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [evaluate_apply,one_mulVec,one_mulVec,contract_prod hs]

lemma evaluate_gram (B : Matrix Y (V × S) ℝ) (s : S → ℝ) :
    evaluate (Bᵀ * B) s = (B * appendVec (ι := V) s)ᵀ * (B * appendVec (ι := V) s) := by
  rw [evaluate,transpose_mul]
  simp only [Matrix.mul_assoc]

lemma gram_append (T : Matrix Z V ℝ) (hs : s ⬝ᵥ s = 1) :
    evaluate ((T ⊗ₖ (1 : Mat S))ᵀ * (T ⊗ₖ (1 : Mat S))) s = Tᵀ * T := by
  have he : (T ⊗ₖ (1 : Mat S)) * appendVec s = appendVec s * T := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec,← mulVec_mulVec,appendVec_mul,appendVec_mul]
    exact (kron_prodVec T (1 : Mat S) _ s).trans (by rw [one_mulVec]; rfl)
  have hid : (appendVec (ι := Z) s)ᵀ * appendVec (ι := Z) s = 1 := by
    simpa only [evaluate,Matrix.mul_one] using evaluate_one Z hs
  rw [evaluate_gram, he,transpose_mul, Matrix.mul_assoc,← Matrix.mul_assoc (appendVec s)ᵀ,
    hid, Matrix.one_mul]

lemma evaluate_add (A B : Matrix (Y × S) (Z × S) ℝ) (s : S → ℝ) :
    evaluate (A+B) s = evaluate A s + evaluate B s := by
  simp only [evaluate,Matrix.mul_add,Matrix.add_mul]

lemma evaluate_sub (A B : Matrix (Y × S) (Z × S) ℝ) (s : S → ℝ) :
    evaluate (A-B) s = evaluate A s - evaluate B s := by
  simp only [evaluate,Matrix.mul_sub,Matrix.sub_mul]

lemma evaluate_scale (A : Matrix (Y × S) (Z × S) ℝ) (s : S → ℝ) (r : ℝ) :
    evaluate (r • A) s = r • evaluate A s := by
  simp only [evaluate,Matrix.mul_smul,Matrix.smul_mul]

lemma evaluate_normal (hs : s ⬝ᵥ s = 1)
    (he : ∀ v, B *ᵥ prodVec v s = J *ᵥ v) (H : ℝ) (T : Matrix Z V ℝ) :
    evaluate (normal H (T ⊗ₖ (1 : Mat S)) B) s = normal H T J := by
  have h : B * appendVec s = J := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec,appendVec_mul]
    exact he _
  rw [normal,penaltyMap,evaluate_add,evaluate_add]
  rw [@evaluate_one _ _ _ V _ (fun _ _ => Classical.propDecidable _) hs,
    evaluate_scale,gram_append T hs,evaluate_scale,evaluate_gram,h]
  rfl

end LogRank.TangentOptimize
