module
public import LogRank.Entropy.Law
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# A common label, two complex message states and a referee

The referee cannot access the label. Its acceptance probability is
the Born rule on the product of the two independently prepared states.
Entropy and mutual information are in nats. Message lengths count qubits.
-/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

abbrev Mat (I : Type) := Matrix I I ℂ

structure State (I : Type) [Fintype I] where
  A : Mat I
  psd : A.PosSemidef
  tr : A.trace = 1

variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

def State.H [DecidableEq I] (ρ : State I) : ℝ :=
  let vals := ρ.psd.isHermitian.eigenvalues;
  -(∑ i, vals i * log (vals i))

def mean (μ : Law X) (ρ : X → State I) : State I where
  A := ∑ x, μ x • (ρ x).A
  psd := posSemidef_sum _ fun x _ => (ρ x).psd.smul (μ.nn x)
  tr := by
    rw [trace_sum]
    simp only [trace_smul,State.tr,Complex.real_smul,mul_one,← Complex.ofReal_sum,
      μ.total,Complex.ofReal_one]

def holevo [DecidableEq I] (μ : Law X) (ρ : X → State I) : ℝ :=
  (mean μ ρ).H - μ.E fun x => (ρ x).H

def pt (T : Mat (I × J)) : Mat (I × J) :=
  Matrix.of fun p q => T (p.1,q.2) (q.1,p.2)

def Contraction (A : Matrix I J ℂ) : Prop :=
  ∀ v, (∑ i, ‖(A *ᵥ v) i‖^2) ≤ ∑ j, ‖v j‖^2

def Test (T : Mat (I × J)) : Prop :=
  T.IsHermitian ∧ Contraction T ∧ Contraction (pt T)

def score (T : Mat (I × J)) (ρ : State I) (σ : State J) : ℝ :=
  (T * (ρ.A ⊗ₖ σ.A)).trace.re

def Coupling (μ : Law X) (p : Law (X × X)) : Prop :=
  (∀ x, ∑ y, p (x,y) = μ x) ∧ (∀ y, ∑ x, p (x,y) = μ y) ∧
  ∀ x y, p (x,y) = p (y,x)

/-- On the support of a coupling the two marginal probabilities are positive. -/
def info (μ : Law X) (p : Law (X × X)) : ℝ :=
  p.E fun z => log (p z) - log (μ z.1 * μ z.2)

def CouplingTheorem : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    [DecidableEq I] (μ : Law X) (ρ : X → State I) (σ : X → State J)
    (ε : ℝ), 0 < ε → ε ≤ 1 → ∃ p : Law (X × X), Coupling μ p ∧
      info μ p ≤ C / ε^2 * (1 + holevo μ ρ) * log ((2:ℝ) * Fintype.card J) ∧
      ∀ T : Mat (I × J), Test T →
        |μ.E (fun x => score T (ρ x) (σ x)) -
          p.E (fun z => score T (ρ z.1) (σ z.2))| ≤ ε

def Measurement [DecidableEq I] [DecidableEq J] (T : Mat (I × J)) : Prop :=
  T.PosSemidef ∧ (1-T).PosSemidef ∧ (pt T).PosSemidef ∧ (pt (1-T)).PosSemidef

def Decides [DecidableEq I] [DecidableEq J] (f : X → Y → Bool)
    (ρ : X → State I) (σ : Y → State J) (T : Mat (I × J)) (γ : ℝ) : Prop :=
  Measurement T ∧ ∀ x y, if f x y then 1/2 + γ ≤ score T (ρ x) (σ y)
    else score T (ρ x) (σ y) ≤ 1/2 - γ

def Equality : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ {n a b : ℕ} {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J], 1 ≤ n →
    Fintype.card I = 2^a → Fintype.card J = 2^b →
    ∀ (ρ : (Fin n → Bool) → State I) (σ : (Fin n → Bool) → State J)
      (T : Mat (I × J)) (γ : ℝ), 0 < γ → γ ≤ 1/2 →
      Decides (fun x y => decide (x = y)) ρ σ T γ →
      c * γ^2 * (γ*n - 1) ≤ ((a:ℝ)+1) * ((b:ℝ)+1) ∧ 1 ≤ a ∧ 1 ≤ b

def Simulation : Prop :=
  ∀ γ : ℝ, 0 < γ → γ ≤ 1/2 → ∃ C : ℝ, 0 < C ∧
  ∀ {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (f : X → Y → Bool)
    (ρ : X → State I) (σ : Y → State J) (T : Mat (I × J)), Decides f ρ σ T γ →
    let B := C * log ((2:ℝ) * Fintype.card I) * log ((2:ℝ) * Fintype.card J)
    log ((univ.image f).card : ℝ) ≤ B ∧
    log ((univ.image (fun y x => f x y)).card : ℝ) ≤ B

end LogRank.PPT
