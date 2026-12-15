module
public import LogRank.PPTSpec

/-! Frobenius products and elementary complex Cauchy–Schwarz. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [Fintype K] [Fintype L]

def hs (A B : Matrix I J ℂ) := (Aᴴ * B).trace
def mass (A : Matrix I J ℂ) := (hs A A).re

lemma hs_adj (A B : Matrix I J ℂ) : conj (hs A B) = hs B A := by
  rw [hs,← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,
    conjTranspose_conjTranspose,hs]

lemma hs_eq (A B : Matrix I J ℂ) :
    hs A B = ∑ j, ∑ i, conj (A i j) * B i j := by
  simp only [hs,trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def]

lemma hs_self (A : Matrix I J ℂ) : hs A A = (mass A : ℂ) :=
  (Complex.conj_eq_iff_re.mp (hs_adj A A)).symm

lemma mass_eq (A : Matrix I J ℂ) :
    mass A = ∑ j, ∑ i, ‖A i j‖^2 := by
  apply Complex.ofReal_injective
  rw [← hs_self,hs_eq]
  simp only [Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj,mul_comm]

lemma mass_nonneg (A : Matrix I J ℂ) : 0 ≤ mass A := by
  rw [mass_eq]
  positivity

lemma mass_sub (A B : Matrix I J ℂ) :
    mass (B-A) = mass B + mass A - 2*(hs A B).re := by
  have h : hs (B-A) (B-A) = hs B B - hs B A - (hs A B - hs A A) := by
    simp only [hs,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,trace_sub]
    ring
  rw [mass,h,← hs_adj A B,Complex.sub_re,Complex.sub_re,Complex.sub_re,Complex.conj_re,
    mass,mass]
  ring

lemma scalar_cs (a b : I → ℂ) :
    ‖∑ i, conj (a i) * b i‖^2 ≤ (∑ i, ‖a i‖^2) * ∑ i, ‖b i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul,Complex.norm_conj]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

lemma hs_cs (A B : Matrix I J ℂ) : ‖hs A B‖^2 ≤ mass A * mass B := by
  simpa only [Fintype.sum_prod_type,hs_eq,mass_eq] using
    scalar_cs (fun p : J × I => A p.2 p.1) (fun p => B p.2 p.1)

lemma family_cs (A B : X → Matrix I J ℂ) :
    ‖∑ x, hs (A x) (B x)‖^2 ≤ (∑ x, mass (A x)) * ∑ x, mass (B x) := by
  simpa only [Fintype.sum_prod_type,hs_eq,mass_eq] using
    scalar_cs (fun p : X × J × I => A p.1 p.2.2 p.2.1) (fun p => B p.1 p.2.2 p.2.1)

end LogRank.PPT
