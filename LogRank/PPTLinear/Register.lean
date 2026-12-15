module
public import LogRank.PPTLinear.Spec

/-!
# The right Gram matrix of the appended second message
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Linear
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Block Weighted
variable {I J K X : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype X]

def column (F : Matrix I (J × K) ℂ) (j : J) := of fun i k => F i (j,k)
def blockTrace (M : Mat (J × K)) (a b : J) := ∑ k, M (a,k) (b,k)

omit [Fintype I] [Fintype J] in
lemma blockTrace_tensor (P : Mat J) (Q : Mat K) (a b : J) :
    blockTrace (P ⊗ₖ Q) a b = P a b * Q.trace := by
  simp only [blockTrace,kroneckerMap_apply,trace,diag_apply,Finset.mul_sum]

omit [Fintype J] in
lemma blockTrace_mul (F : Matrix I (J × K) ℂ) (Q : Mat I) (a b : J) :
    blockTrace (Fᴴ * Q * F) a b = ((column F a)ᴴ * Q * column F b).trace := rfl

omit [Fintype J] [Fintype K] in
lemma column_mul (M : Mat I) (F : Matrix I (J × K) ℂ) (a : J) :
    column (M * F) a = M * column F a := rfl

omit [Fintype I] in
lemma sum_columns (F : Matrix I (J × K) ℂ) :
    F * Fᴴ = ∑ j, column F j * (column F j)ᴴ := by
  ext i k : 1
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply]
  rfl

variable [DecidableEq X] [DecidableEq K] [DecidableEq J]

def pack (G : State (X × K)) (σ : X → State J) :
    Matrix (X × J × K) (J × X × K) ℂ :=
  of fun u v => (slot σ K v.1 * G.cp (1/2)) u v.2

def selected (G : State (X × K)) (σ : X → State J) (q : X → ℂ) :=
  (pack G σ)ᴴ * label (J × K) q * pack G σ

lemma pack_col (G : State (X × K)) (σ : X → State J) (j : J) :
    column (pack G σ) j = slot σ K j * G.cp (1/2) := rfl

lemma pack_left (G : State (X × K)) (hG : G.A.PosDef) (σ : X → State J) :
    pack G σ * (pack G σ)ᴴ = (extend G σ).A := by
  rw [sum_columns]
  change _ = ∑ j, slot σ K j * G.A * (slot σ K j)ᴴ
  refine sum_congr rfl fun j _ => ?_
  rw [pack_col,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (G.cp _),
    G.cp_adj,G.cp_full hG _ _ (Square.halves (by norm_num)),Matrix.mul_assoc]

def gram (G : State (X × K)) (hG : G.A.PosDef) (σ : X → State J) : State (J × X × K) where
  A := (pack G σ)ᴴ * pack G σ
  psd := posSemidef_conjTranspose_mul_self _
  tr := by rw [trace_mul_comm,pack_left G hG,(extend G σ).tr]

lemma pack_power (G : State (X × K)) (hG : G.A.PosDef) (σ : X → State J) (z : ℂ) :
    (extend G σ).cp z * pack G σ = pack G σ * (gram G hG σ).cp z := by
  apply (extend G σ).intertwine (gram G hG σ)
  rw [← pack_left G hG,Matrix.mul_assoc]
  rfl

lemma selected_entry (G : State (X × K)) (σ : X → State J) (q : X → ℂ)
    (a b : J) (u v : X × K) :
    selected G σ q (a,u) (b,v) = ((G.cp (1/2))ᴴ *
      label K (fun x => (σ x).A b a * q x) * G.cp (1/2)) u v := by
  change ((column (pack G σ) a)ᴴ * label (J × K) q * column (pack G σ) b) u v = _
  rw [pack_col,pack_col,conjTranspose_mul,Matrix.mul_assoc _ _ (slot _ _ _ * _),
    ← Matrix.mul_assoc (label _ _) (slot _ _ _),label_slot]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (slot _ _ _)ᴴ,slot_gram,Matrix.mul_assoc (G.cp _)ᴴ]
  simp only [label,diagonal_mul_diagonal]

lemma gram_eq (G : State (X × K)) (hG : G.A.PosDef) (σ : X → State J) :
    (gram G hG σ).A = selected G σ (fun _ => 1) := by
  simp only [gram,selected,label,diagonal_one,Matrix.mul_one]

end LogRank.PPT.Linear
