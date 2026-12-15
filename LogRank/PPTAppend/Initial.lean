module
public import LogRank.PPTAppend.Square

/-!
# The unreflected score on a common label
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Block
open Entropy Matrix Finset Real
open Reflection
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Square (step_zero)
variable {X I J K S : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype S]
    [DecidableEq X] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    {μ : Law X} {p : X → Law K} {G : State (X × K)}

omit [DecidableEq I] [DecidableEq J] in
lemma reduce_scores (ρ : S → State I) (σ : S → State J) (w : S → ℝ) (T : Mat (I × J)) :
    (∑ a, ∑ b, T a b * ∑ x, (w x:ℂ) * ((ρ x).A b.1 a.1 * (σ x).A b.2 a.2)).re =
      ∑ x, w x * score T (ρ x) (σ x) := by
  let f (a b : I × J) (x : S) := T a b * ((w x:ℂ) * ((ρ x).A b.1 a.1 * (σ x).A b.2 a.2))
  simp only [Finset.mul_sum]
  change (∑ a, ∑ b, ∑ x, f a b x).re = _
  have h (a : I × J) : ∑ b, ∑ x, f a b x = ∑ x, ∑ b, f a b x := sum_comm
  simp_rw [h]
  rw [sum_comm,Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [score,← Complex.re_ofReal_mul,trace]
  simp only [diag_apply,Matrix.mul_apply,kroneckerMap_apply,Finset.mul_sum]
  exact congrArg Complex.re (sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
    unfold f
    ring)

namespace Good
variable (h : Good μ p G) {ρ : X → State I} {σ : X → State J}
    (hρ : ∀ x, (ρ x).A.PosDef) (hσ : ∀ x, (σ x).A.PosDef)
include h hρ hσ

lemma entry_initial (a b : I × J) :
    entry G (Block.extend G ρ) (Block.extend G σ) (Block.extend (Block.extend G ρ) σ)
      (slot ρ K) (past ρ J K) (slot σ K) (slot σ (I × K)) a b 0 =
      ∑ x, (μ x:ℂ) * ((ρ x).A b.1 a.1 * (σ x).A b.2 a.2) := by
  have q := message_square h.pd hρ hσ
  simp only [entry,step_zero]
  rw [Matrix.mul_assoc G.A _ (past ρ J K a.1)ᴴ,q.adjoint,
    ← Matrix.mul_assoc G.A,Matrix.mul_assoc _ (slot σ (I × K) a.2)ᴴ,
    slot_gram,Matrix.mul_assoc _ (label _ _),label_slot,
    ← Matrix.mul_assoc,Matrix.mul_assoc G.A,slot_gram,Matrix.mul_assoc G.A]
  simp only [label,diagonal_mul_diagonal]
  exact h.trace_label (fun x => (ρ x).A b.1 a.1 * (σ x).A b.2 a.2)

lemma eval_initial (T : Mat (I × J)) :
    (Reflection.eval G (Block.extend G ρ) (Block.extend G σ) (Block.extend (Block.extend G ρ) σ)
      (slot ρ K) (past ρ J K) (slot σ K) (slot σ (I × K)) T 0).re =
      μ.E (fun x => score T (ρ x) (σ x)) := by
  simp only [Reflection.eval,h.entry_initial hρ hσ]
  exact reduce_scores ρ σ μ T

end Good

end LogRank.PPT.Block

