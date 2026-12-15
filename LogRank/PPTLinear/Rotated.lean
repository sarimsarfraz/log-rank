module
public import LogRank.PPTLinear.Register

/-!
# Computing first-edge overlaps with the right Gram matrix
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Linear
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Block Weighted

variable {I J K X : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype X]
  [DecidableEq X] [DecidableEq K] [DecidableEq I] [DecidableEq J]
  {μ : Law X} {p : X → Law K} {G : State (X × K)} {z : ℂ}

def transported (G : State (X × K)) (hG : G.A.PosDef) (σ : X → State J)
    (q : X → ℂ) (z : ℂ) :=
  ((gram G hG σ).cp (-z))ᴴ * selected G σ q * (gram G hG σ).cp (-z)

lemma transported_eq (G : State (X × K)) (hG : G.A.PosDef) (σ : X → State J)
    (q : X → ℂ) (z : ℂ) :
    transported G hG σ q z =
      ((extend G σ).cp (-z) * pack G σ)ᴴ * label (J × K) q *
        ((extend G σ).cp (-z) * pack G σ) := by
  simp only [transported,selected,pack_power G hG,conjTranspose_mul,Matrix.mul_assoc]

lemma transported_trace (G : State (X × K)) (hG : G.A.PosDef) (σ : X → State J)
    (q : X → ℂ) (z : ℂ) (a b : J) :
    blockTrace (transported G hG σ q z) a b =
      (label (J × K) q * (moved G σ z b * G.A * (moved G σ z a)ᴴ)).trace := by
  rw [transported_eq,blockTrace_mul,column_mul,column_mul,pack_col,pack_col,
    ← Matrix.mul_assoc ((extend G σ).cp (-z)) (slot σ K a),
    ← Matrix.mul_assoc ((extend G σ).cp (-z)) (slot σ K b)]
  change (((moved G σ z a * G.cp (1/2))ᴴ * label (J × K) q) *
    (moved G σ z b * G.cp (1/2))).trace = _
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [G.cp_adj,G.cp_full hG _ _ (Square.halves (by norm_num)),trace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma front_trace (hG : G.A.PosDef) (ρ : X → State I) (σ : X → State J)
    (hz : z.re = 0) (a b : I × J) :
    hs (front G ρ σ z a) (front G ρ σ z b) =
      blockTrace (transported G hG σ (fun x => (ρ x).A b.1 a.1) z) a.2 b.2 := by
  rw [front_eq,front_eq,Weighted.overlap _ _ _ _ _ _ hG hz,past_gram,transported_trace]

def centered (G : State (X × K)) (q : X → ℂ) :=
  (G.cp (1/2))ᴴ * label K q * G.cp (1/2)

lemma centered_one (hG : G.A.PosDef) : centered G (fun _ => 1) = G.A := by
  rw [centered,label,diagonal_one,Matrix.mul_one,G.cp_adj,
    G.cp_full hG _ _ ((add_comm _ _).trans (Square.halves (by norm_num)))]

lemma centered_trace (h : Good μ p G) (q : X → ℂ) :
    (centered G q).trace = ∑ x, (μ x:ℂ) * q x := by
  rw [centered,trace_mul_cycle,G.cp_adj,
    G.cp_full h.pd _ _ (Square.halves (by norm_num)),h.trace_label]

end LogRank.PPT.Linear
