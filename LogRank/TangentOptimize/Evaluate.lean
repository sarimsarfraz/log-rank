module
public import LogRank.TangentOptimize.Move

/-! Evaluation on a unit program and its action on transported fields. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


def evaluate (A : Matrix (Y × S) (Z × S) ℝ) (s : S → ℝ) : Matrix Y Z ℝ :=
  (appendVec s)ᵀ * A * appendVec s

lemma evaluate_apply (A : Matrix (Y × S) (Z × S) ℝ) (s : S → ℝ) (v : Z → ℝ) :
    evaluate A s *ᵥ v = contract s (A *ᵥ prodVec v s) := by
  rw [evaluate,← mulVec_mulVec, ← mulVec_mulVec,appendVec_mul,contract_append]
  rfl

lemma evaluate_op {A : Matrix (Y × S) (Z × S) ℝ} {s : S → ℝ} {L : ℝ}
    (hA : Op A L) (hs : vnorm s = 1) : Op (evaluate A s) L := by
  refine ⟨hA.nn,fun v => ?_⟩
  rw [evaluate_apply]
  refine (contract_norm _ _).trans ?_
  rw [hs,one_mul]
  exact (hA.apply _).trans_eq (by rw [vnorm_prod,hs,mul_one])

omit [Fintype X] [Fintype U] in
lemma rotation_eval (A : Matrix (Y × S) (Z × S) ℝ) (s : X → S → ℝ) (z : X → U × Z → ℝ) :
    rotation A s z = move (fun x => evaluate A (s x)) z := by
  ext x i
  have hh := evaluate_apply A (s x) (fun v => z x (i.1,v))
  change _ = (evaluate A (s x) *ᵥ (fun v => z x (i.1,v))) i.2
  rw [hh]
  simp only [rotation,contract,mulVec,dotProduct,Fintype.sum_prod_type,prodVec,mul_assoc]

omit [Fintype Y] in
lemma contract_prod {s : S → ℝ} (hs : s ⬝ᵥ s = 1) (v : Y → ℝ) :
    contract s (prodVec v s) = v := by
  ext i
  unfold dotProduct at hs
  simp only [contract,prodVec,mul_left_comm (s _) (v i),← Finset.mul_sum,hs,mul_one]

lemma evaluate_const [DecidableEq S] (A : Matrix Y Z ℝ) {s : S → ℝ} (hs : s ⬝ᵥ s = 1) :
    evaluate (A ⊗ₖ (1 : Mat S)) s = A := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [evaluate_apply,kron_prodVec,one_mulVec,contract_prod hs]

lemma evaluate_left [DecidableEq S] (A : Matrix V Y ℝ) (B : Matrix (Y × S) (Z × S) ℝ) (s : S → ℝ) :
    evaluate ((A ⊗ₖ (1 : Mat S)) * B) s = A * evaluate B s := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [evaluate_apply,← mulVec_mulVec, contract_map, ← mulVec_mulVec,evaluate_apply]

omit [Fintype X] [Fintype V] [Fintype U] in
lemma lift_move (A : Matrix V Y ℝ) (B : X → Matrix Y Z ℝ) (z : X → U × Z → ℝ) :
    liftField A (move B z) = move (fun x => A * B x) z := by
  ext x i
  change (A *ᵥ (B x *ᵥ fun v => z x (i.1,v))) i.2 = ((A * B x) *ᵥ fun v => z x (i.1,v)) i.2
  rw [mulVec_mulVec]

end LogRank.TangentOptimize
