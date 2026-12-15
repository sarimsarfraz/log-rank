module
public import LogRank.PPTEntropy.Channel

/-! Absolute and one-sided bounds for the score of product messages. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I J K L : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L]


lemma Contraction.mass_left {A : Mat I} (h : Contraction A) (B : Matrix I J ℂ) :
    mass (A*B) ≤ mass B := by
  rw [mass_eq,mass_eq]
  exact sum_le_sum fun j _ => h (B.col j)

lemma Contraction.trace_bound {A : Mat I} (h : Contraction A)
    (B : Matrix I J ℂ) (hb : mass B = 1) : ‖(A*(B*Bᴴ)).trace‖ ≤ 1 := by
  rw [← Matrix.mul_assoc,trace_mul_comm,← hs]
  apply le_of_sq_le_sq _ zero_le_one
  refine (hs_cs _ _).trans ?_
  rw [hb,one_mul,one_pow]
  exact (h.mass_left B).trans_eq hb

def productFactor [DecidableEq I] [DecidableEq J] (ρ : State I) (σ : State J) :=
  ρ.factor ⊗ₖ σ.factor

lemma product_trace (ρ : State I) (σ : State J) : (ρ.A ⊗ₖ σ.A).trace = 1 := by
  rw [trace_kronecker,ρ.tr,σ.tr,one_mul]

lemma product_factor [DecidableEq I] [DecidableEq J] (ρ : State I) (σ : State J) :
    productFactor ρ σ * (productFactor ρ σ)ᴴ = ρ.A ⊗ₖ σ.A := by
  rw [productFactor,conjTranspose_kronecker,← mul_kronecker_mul,ρ.factor_right,σ.factor_right]

lemma factor_mass [DecidableEq I] [DecidableEq J] (ρ : State I) (σ : State J) :
    mass (productFactor ρ σ) = 1 := by
  rw [mass,hs,trace_mul_comm,product_factor,product_trace,Complex.one_re]

lemma Test.score_le {T : Mat (I × J)} (h : Test T) (ρ : State I) (σ : State J) :
    |score T ρ σ| ≤ 1 := by
  classical
  rw [score,← product_factor]
  exact (Complex.abs_re_le_norm _).trans (h.2.1.trace_bound _ (factor_mass ρ σ))

lemma score_nonneg {T : Mat (I × J)} (h : T.PosSemidef) (ρ : State I) (σ : State J) :
    0 ≤ score T ρ σ := by
  classical
  rw [score,← product_factor,← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (h.conjTranspose_mul_mul_same _).trace_nonneg).1

lemma score_real {T : Mat (I × J)} (h : T.PosSemidef) (ρ : State I) (σ : State J) :
    (score T ρ σ : ℂ) = (T * (ρ.A ⊗ₖ σ.A)).trace := by
  classical
  rw [score,← product_factor,← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc]
  exact Complex.ext rfl (Complex.nonneg_iff.mp (h.conjTranspose_mul_mul_same _).trace_nonneg).2

lemma score_complement [DecidableEq I] [DecidableEq J] (T : Mat (I × J))
    (ρ : State I) (σ : State J) : score (1-T) ρ σ = 1 - score T ρ σ := by
  rw [score,Matrix.sub_mul,Matrix.one_mul,trace_sub,product_trace,Complex.sub_re,Complex.one_re]
  rfl

end LogRank.PPT
