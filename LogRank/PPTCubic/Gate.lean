module
public import LogRank.PPTCubic.Norm

/-!
# Hermitian lift of a symmetric cubic tensor
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Cubic
open Packing Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {I : Type} [Fintype I] {D : Matrix (I × I) I ℂ} {B : ℝ}

/-- The two nonzero blocks are rectangular adjoints. -/
def gate (D : Matrix (I × I) I ℂ) : Mat (Option I × Option I) :=
  Matrix.of fun p q => match p,q with
    | (some i,some j),(none,some k) => D (i,j) k
    | (none,some k),(some i,some j) => conj (D (i,j) k)
    | _,_ => 0

omit [Fintype I] in
lemma gate_herm (D : Matrix (I × I) I ℂ) : (gate D).IsHermitian := by
  ext ⟨_|i,_|j⟩ ⟨_|k,_|l⟩ <;> simp [gate]

omit [Fintype I] in
lemma gate_pt (hd : ∀ i j k, D (i,j) k = D (i,k) j) : pt (gate D) = gate D := by
  ext ⟨_|i,_|j⟩ ⟨_|k,_|l⟩ <;> simp [pt,gate]
  · rw [hd]
  rw [hd]

lemma action_zero (D : Matrix (I × I) I ℂ) (v : Option I × Option I → ℂ)
    (i : Option I) : (gate D *ᵥ v) (i,none) = 0 := by
  cases i <;> simp [gate,Matrix.mulVec,dotProduct]

lemma action_one (D : Matrix (I × I) I ℂ) (v : Option I × Option I → ℂ)
    (i : I) : (gate D *ᵥ v) (none,some i) =
      (Dᴴ *ᵥ (fun p => v (some p.1,some p.2))) i := by
  simp [gate,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_option]

lemma action_two (D : Matrix (I × I) I ℂ) (v : Option I × Option I → ℂ)
    (i j : I) : (gate D *ᵥ v) (some i,some j) =
      (D *ᵥ (fun k => v (none,some k))) (i,j) := by
  simp [gate,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_option]

lemma both (v : Option I × Option I → ℂ) :
    ∑ p, ‖v p‖^2 =
      ‖v (none,none)‖^2 + (∑ i, ‖v (none,some i)‖^2) + (∑ i, ‖v (some i,none)‖^2) +
      ∑ p : I × I, ‖v (some p.1,some p.2)‖^2 := by
  simp only [Fintype.sum_prod_type,Fintype.sum_option,sum_add_distrib]
  abel

lemma gate_bound (hd : Bounded D B) : Bounded (gate D) B := by
  intro v
  rw [both,both]
  simp only [action_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_add,sum_const_zero,add_zero,action_one,action_two]
  have h₁ := hd (fun i => v (none,some i))
  have h₂ := hd.adjoint (fun p => v (some p.1,some p.2))
  have h₃ := mul_nonneg (sq_nonneg B) (show 0 ≤ ‖v (none,none)‖^2 +
    ∑ i, ‖v (some i,none)‖^2 by positivity)
  linarith only [h₁,h₂,h₃]

end LogRank.PPT.Cubic
