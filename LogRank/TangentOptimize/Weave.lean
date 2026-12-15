module
public import LogRank.TangentOptimize.Certificate

/-! Composing programmed operators on independent tensor registers. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


def weave (V P S : Type) : (V × P) × S ≃ (V × S) × P where
  toFun i := ((i.1.1,i.2),i.1.2)
  invFun i := ((i.1.1,i.2),i.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def split (Z S P : Type) : Z × S × P ≃ (Z × P) × S :=
  ((Equiv.prodAssoc Z S P).symm).trans (weave Z S P)

lemma split_prod (v : Z → ℝ) (s : S → ℝ) (t : P → ℝ) :
    push (split Z S P) *ᵥ prodVec v (prodVec s t) = prodVec (prodVec v t) s := by
  ext i
  rw [push_apply]
  change v i.1.1 * (s i.2 * t i.1.2) = v i.1.1 * t i.1.2 * s i.2
  ring

lemma contract_weave (v : V × P → ℝ) (s : S → ℝ) (t : P → ℝ) :
    contract t (push (weave V P S) *ᵥ prodVec v s) = prodVec (contract t v) s := by
  ext i
  simp only [contract,push_apply,prodVec,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

lemma contract_pair (v : (Y × S) × P → ℝ) (s : S → ℝ) (t : P → ℝ) :
    contract (prodVec s t) (push (Equiv.prodAssoc Y S P) *ᵥ v) =
      contract s (contract t v) := by
  ext i
  simp only [contract,push_apply,prodVec,Fintype.sum_prod_type,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_assoc _ _ _

def joined (A : Matrix (Y × S) (V × S) ℝ) (B : Matrix (V × P) (Z × P) ℝ) :
    Matrix (Y × S × P) (Z × S × P) ℝ :=
  push (Equiv.prodAssoc Y S P) * (A ⊗ₖ (1 : Mat P)) * push (weave V P S) *
    (B ⊗ₖ (1 : Mat S)) * push (split Z S P)

lemma joined_eval (A : Matrix (Y × S) (V × S) ℝ) (B : Matrix (V × P) (Z × P) ℝ)
    (s : S → ℝ) (t : P → ℝ) :
    evaluate (joined A B) (prodVec s t) = evaluate A s * evaluate B t := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [evaluate_apply,joined,← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec,
    ← mulVec_mulVec,contract_pair,contract_map,split_prod,kron_prodVec,one_mulVec,
    contract_weave,← mulVec_mulVec,evaluate_apply,evaluate_apply]

lemma joined_op {A : Matrix (Y × S) (V × S) ℝ} {B : Matrix (V × P) (Z × P) ℝ}
    {L R : ℝ} (ha : Op A L) (hb : Op B R) :
    Op (joined A B) (L*R) := by
  have h₁ := ha.kron (Op.one P)
  have h₂ := hb.kron (Op.one S)
  rw [mul_one] at h₁ h₂
  exact ((((Op.push (Equiv.prodAssoc Y S P).injective).on_left h₁).on_right
    (Op.push (weave V P S).injective)).comp h₂).on_right (Op.push (split Z S P).injective)

end LogRank.TangentOptimize
