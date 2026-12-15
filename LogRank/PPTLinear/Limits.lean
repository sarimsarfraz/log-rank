module
public import LogRank.PPTLinear.Rotated
public import LogRank.PPTLinear.Powers

/-!
# Limits of the rotated channel when the second encoder becomes constant
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Linear
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Block Filter Topology Weighted

variable {I J K X : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype X]
  [DecidableEq X] [DecidableEq K] [DecidableEq I] [DecidableEq J]
  {μ : Law X} {p : X → Law K} {G : State (X × K)}
  {σ : ℕ → X → State J} {τ : State J} {z : ℕ → ℂ} {w : ℂ}

lemma selected_limit (G : State (X × K)) (q : X → ℂ)
    (h : ∀ x, Converges (fun n => (σ n x).A) τ.A) :
    Converges (fun n => selected G (σ n) q) (τ.Aᵀ ⊗ₖ centered G q) := by
  rintro ⟨a,u⟩ ⟨b,v⟩
  have ht : Converges (fun n => label K (fun x => (σ n x).A b a * q x))
      (τ.A b a • label K q) := by
    intro i j
    simp only [label,diagonal_apply,Matrix.smul_apply,smul_eq_mul]
    by_cases he : i = j
    · simp only [he,↓reduceIte]
      exact (h _ b a).mul_const _
    simp only [he,↓reduceIte,mul_zero]
    exact tendsto_const_nhds
  have hs := ((Converges.const (G.cp (1/2))ᴴ).mul ht).mul (Converges.const (G.cp (1/2)))
  simp only [selected_entry,kroneckerMap_apply,transpose_apply]
  simpa only [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,centered] using hs u v

lemma gram_limit (hG : G.A.PosDef) (h : ∀ x, Converges (fun n => (σ n x).A) τ.A) :
    Converges (fun n => (gram G hG (σ n)).A) (τ.Aᵀ ⊗ₖ G.A) := by
  simp only [gram_eq]
  simpa only [centered_one hG] using selected_limit G (fun _ => 1) h

lemma unitary_conj (S : State J) (hw : w.re = 0) :
    (S.cp (-w))ᴴ * S.A * S.cp (-w) = S.A := by
  rw [S.cp_adj,map_neg,Square.reverse hw,neg_neg,S.cp_comm,Matrix.mul_assoc,S.cp_neg',Matrix.mul_one]

lemma unitary_trace (S : State J) (M : Mat J) (hw : w.re = 0) :
    ((S.cp (-w))ᴴ * M * S.cp (-w)).trace = M.trace := by
  rw [trace_mul_cycle,S.cp_adj,map_neg,Square.reverse hw,neg_neg,S.cp_neg,Matrix.one_mul]

omit [Fintype J] [DecidableEq J] [DecidableEq K] in
lemma blockTrace_limit {A : ℕ → Mat (J × K)} {B : Mat (J × K)}
    (h : Converges A B) (a b : J) :
    Tendsto (fun n => blockTrace (A n) a b) atTop (𝓝 (blockTrace B a b)) :=
  tendsto_finsetSum univ fun i _ => h (a,i) (b,i)

lemma rotated_limit (hG : G.A.PosDef) (h : ∀ x, Converges (fun n => (σ n x).A) τ.A)
    (hp : Converges (fun n => (gram G hG (σ n)).cp (-z n))
      ((trState τ).cp (-w) ⊗ₖ G.cp (-w))) (hw : w.re = 0) (q : X → ℂ) (a b : J) :
    Tendsto (fun n => blockTrace (transported G hG (σ n) q (z n)) a b)
      atTop (𝓝 (τ.A b a * (centered G q).trace)) := by
  have hs := selected_limit G q h
  change Converges _ ((trState τ).A ⊗ₖ centered G q) at hs
  have ht := blockTrace_limit ((hp.adj.mul hs).mul hp) a b
  rw [conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,
    unitary_conj _ hw,blockTrace_tensor,unitary_trace _ _ hw] at ht
  exact ht

end LogRank.PPT.Linear
