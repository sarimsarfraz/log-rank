module
public import LogRank.PPTAppend.Initial
public import LogRank.PPTSeek.Spec

/-!
# The cross score as a weighted pair of classical labels
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Block
open Entropy Matrix Finset Real
open Reflection
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X I J K : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq X] [DecidableEq I] [DecidableEq J] [DecidableEq K]

lemma trace_cross (G : State (X × K)) (f g : X → ℂ) (z : ℂ) :
    (label K f * (G.cp z)ᴴ * label K g * G.cp z).trace =
      ∑ u, (array G z u:ℂ)*(f u.1*g u.2) := by
  rw [trace,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp only [diag_apply,label]
  have he (k : K) :
      (diagonal (fun a : X × K => f a.1) * (G.cp z)ᴴ *
        diagonal (fun a : X × K => g a.1) * G.cp z) (x,k) (x,k) =
        ∑ y, ∑ l, f x * conj (G.cp z (y,l) (x,k)) * g y * G.cp z (y,l) (x,k) := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [mul_diagonal,diagonal_mul,conjTranspose_apply,Complex.star_def]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [array,weight,Complex.ofReal_sum,Finset.sum_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [Complex.sq_norm,← Complex.mul_conj]
  ring

lemma overlap_cross (G : State (X × K)) (ρ : X → State I) (σ : X → State J)
    (z : ℂ) (a b : I × J) :
    hs (rightA G (slot ρ K) (slot σ K) z a) (rightA G (slot ρ K) (slot σ K) z b) =
      ∑ u, (array G z u:ℂ)*((ρ u.1).A a.1 b.1 * (σ u.2).A b.2 a.2) := by
  rw [← trace_cross G (fun x => (ρ x).A a.1 b.1) (fun x => (σ x).A b.2 a.2)]
  simp only [hs,rightA,conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc]
  rw [trace_mul_cycle]
  simp only [← Matrix.mul_assoc]
  rw [slot_gram,Matrix.mul_assoc _ (slot σ K a.2)ᴴ,slot_gram]

def turn (I J : Type) : Equiv.Perm ((I × J) × (I × J)) :=
  ⟨fun u => ((u.2.1,u.1.2),(u.1.1,u.2.2)),fun u => ((u.2.1,u.1.2),(u.1.1,u.2.2)),
   fun _ => rfl,fun _ => rfl⟩

lemma reference_score (G : State (X × K)) (ρ : X → State I) (σ : X → State J)
    (T : Mat (I × J)) (z : ℂ) :
    Reflection.reference G (slot ρ K) (slot σ K) T z =
      ∑ u, array G z u * score T (ρ u.1) (σ u.2) := by
  rw [← reduce_scores (fun u : X × X => ρ u.1) (fun u : X × X => σ u.2) (array G z) T]
  unfold Reflection.reference pairing
  simp only [overlap_cross]
  congr 1
  let f (a b : I × J) := T a b * ∑ u, (array G z u:ℂ)*((ρ u.1).A b.1 a.1 * (σ u.2).A b.2 a.2)
  have h := Equiv.sum_comp (turn I J) (fun u => f u.1 u.2)
  simp only [f,Fintype.sum_prod_type] at h ⊢
  exact h

end LogRank.PPT.Block

