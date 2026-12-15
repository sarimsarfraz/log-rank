module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import LogRank.Heat.Posterior

/-!
# Real density matrices and tensor powers of finite pure-state ensembles

The logarithm of a singular matrix is set to zero on its nullspace.
The relative entropy formula is used only under support inclusion.
-/
@[expose] public section
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

abbrev Mat (ι : Type) := Matrix ι ι ℝ

variable {ι κ X J I : Type} [Fintype ι] [Fintype κ] [Fintype X] [Fintype J] [Fintype I]

structure State (ι : Type) [Fintype ι] where
  A : Mat ι
  psd : A.PosSemidef
  tr : A.trace = 1

def quad (F : Mat ι) (v : ι → ℝ) : ℝ := v ⬝ᵥ (F *ᵥ v)

def projector (v : ι → ℝ) : Mat ι := vecMulVec v v

def Contractive [DecidableEq ι] (F : Mat ι) : Prop :=
  F.PosSemidef ∧ (1 - F).PosSemidef

/-- Trace out the first factor. -/
def ptr (T : Mat (ι × κ)) : Mat κ :=
  Matrix.of fun j k => ∑ i : ι, T (i,j) (i,k)

namespace State
variable (ρ σ : State ι)

def AC : Prop := ∀ v, quad σ.A v = 0 → quad ρ.A v = 0

variable [DecidableEq ι]

def eigen : ι → ℝ := ρ.psd.isHermitian.eigenvalues

def U : Mat ι := ρ.psd.isHermitian.eigenvectorUnitary

def logM : Mat ι := ρ.U * diagonal (fun i => log (ρ.eigen i)) * ρ.Uᵀ

def H : ℝ := -∑ i, ρ.eigen i * log (ρ.eigen i)

/-- The finite relative entropy formula. As with classical finite KL,
statements using it require AC, i.e. support inclusion. -/
def rel : ℝ := (ρ.A * (ρ.logM - σ.logM)).trace

end State

structure Measurement (J ι : Type) [Fintype J] [Fintype ι] [DecidableEq ι] where
  F : J → Mat ι
  symm : ∀ j, (F j)ᵀ = F j
  idem : ∀ j, F j * F j = F j
  orth : ∀ j k, j ≠ k → F j * F k = 0
  total : ∑ j, F j = 1

def Measurement.mass [DecidableEq ι] (M : Measurement J ι) (ρ : State ι) (j : J) : ℝ :=
  (M.F j * ρ.A).trace

/-- A random unit vector, with arbitrary values permitted on null events. -/
structure Ensemble (X ι : Type) [Fintype X] [Fintype ι] where
  μ : Law X
  s : X → ι → ℝ
  unit : ∀ x, 0 < μ x → s x ⬝ᵥ s x = 1

def tensorVec (v : I → ι → ℝ) : (I → ι) → ℝ := fun a => ∏ i, v i (a i)

def tensorMat (M : I → Mat ι) : Mat (I → ι) :=
  Matrix.of fun a b => ∏ i, M i (a i) (b i)

lemma tensorVec_dot [DecidableEq I] (v w : I → ι → ℝ) :
    tensorVec v ⬝ᵥ tensorVec w = ∏ i, v i ⬝ᵥ w i := by
  simp only [tensorVec,dotProduct,← Finset.prod_mul_distrib,Fintype.prod_sum]

namespace Ensemble
variable (e : Ensemble X ι)

def state : State ι where
  A := ∑ x, e.μ x • projector (e.s x)
  psd := by
    refine posSemidef_sum _ fun x _ => PosSemidef.smul ?_ (e.μ.nn x)
    simpa only [projector,star_trivial] using posSemidef_vecMulVec_self_star (e.s x)
  tr := by
    rw [trace_sum,← e.μ.total]
    refine sum_congr rfl fun x _ => ?_
    rw [trace_smul,projector,trace_vecMulVec,smul_eq_mul]
    rcases (e.μ.nn x).eq_or_lt with h|h
    · rw [← h,zero_mul]
    rw [e.unit x h,mul_one]

def test (F : Mat ι) (x : X) : ℝ := quad F (e.s x)

/-- Upper bound on the mean projector, stated by testing all PSD matrices. -/
def Isotropic (C : ℝ) : Prop := ∀ F : Mat ι, F.PosSemidef →
  e.μ.E (e.test F) ≤ C * F.trace / Fintype.card ι

def Cap [DecidableEq ι] (C c K : ℝ) : Prop :=
  ∀ F : Mat ι, Contractive F → ∀ h : ℝ, 0 < h →
    e.μ.prob (fun x => e.μ.E (e.test F) + h < e.test F x) ≤ C * exp (-c * K * h^2)

def copies (I : Type) [Fintype I] [DecidableEq I] : Ensemble X (I → ι) where
  μ := e.μ
  s := fun x => tensorVec fun _ => e.s x
  unit := by
    intro x hx
    rw [tensorVec_dot]
    simp only [e.unit x hx,prod_const_one]

def ρ (n : ℕ) := (e.copies (Fin n)).state

def H [DecidableEq ι] (n : ℕ) := (e.ρ n).H

end Ensemble
end LogRank.PowersEntropy
