module
public import LogRank.PPTMeasure.Columns
public import LogRank.PPTMeasure.Density

/-! Diagonal multipliers for the boundary comparison and their derivatives. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Measure
open Entropy Matrix Finset Block
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X I J K L : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq X] [DecidableEq K] [DecidableEq L]
    {μ : Law X} {p : X → Law K} {G : State (X × K)}


def reference (p : Law K) (a : ℂ) : Mat K :=
  diagonal fun k => inverse (p k) a

def cost (p : Law K) : Mat K :=
  diagonal fun k => ((-Real.log (p k) : ℝ) : ℂ)

def observed (μ : Law X) (G : State (X × K)) (z : ℂ) (x : X) (a : ℂ) : Mat (X × K) :=
  diagonal fun i => density (weight G z x i.1) (μ x * μ i.1) a

def logObserved (μ : Law X) (G : State (X × K)) (z : ℂ) (x : X) : Mat (X × K) :=
  diagonal fun i => (slope (weight G z x i.1) (μ x * μ i.1) : ℂ)

lemma reference_zero (p : Law K) : reference p 0 = 1 := by
  simp only [reference,inverse,zero_mul,Complex.exp_zero,diagonal_one]

lemma reference_flow (p : Law K) : Flow (reference p) (cost p) :=
  Flow.diagonal fun i => inverse_jet (p i)

lemma observed_flow (μ : Law X) (G : State (X × K)) (z : ℂ) (x : X) :
    Flow (observed μ G z x) (logObserved μ G z x) :=
  Flow.diagonal fun _ => density_jet _ _

lemma support (μ : Law X) (G : State (X × K)) (z : ℂ) (x : X) :
    (col G z x)ᴴ * observed μ G z x 0 = (col G z x)ᴴ := by
  ext k ⟨y,l⟩
  rw [observed,mul_diagonal,conjTranspose_apply]
  by_cases h : 0 < weight G z x y
  · simp [density,h]
  · rw [entry_zero h,star_zero,zero_mul]

lemma observed_left (μ : Law X) (G : State (X × K)) (z : ℂ) (x : X)
    {a : ℂ} (ha : a.re = 0) (A : Matrix (X × K) I ℂ) :
    mass (observed μ G z x a * A) ≤ mass A := by
  rw [mass_eq,mass_eq]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  rw [observed,diagonal_mul,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (density_left _ _ ha)

lemma reference_left (p : Law K) {a : ℂ} (ha : a.re = 0) (A : Matrix I K ℂ) :
    mass (A * (reference p a)ᴴ) = mass A := by
  simp only [mass_eq,reference,diagonal_conjTranspose,mul_diagonal,
    norm_mul,Pi.star_apply,norm_star,inverse_left _ ha,mul_one]

end LogRank.PPT.Measure
