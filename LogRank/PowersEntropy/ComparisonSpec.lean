module
public import LogRank.PowersEntropy.Spec

/-!
# Repeated tests, with real constants and explicit error conditions

The two comparisons apply to any finite projective measurement.
The chosen reference masses q need not sum to one.
-/
@[expose] public section
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {ι X J : Type} [Fintype ι] [Fintype X] [Fintype J] [DecidableEq ι]

def testKL (p q : J → ℝ) (ε : ℝ) : ℝ :=
  ∑ j, p j * log (p j / (q j + ε))

/-- Independent input for each of m factors. -/
def ProductComparison : Prop :=
  ∀ {X ι J : Type} [Fintype X] [Fintype ι] [Fintype J] [DecidableEq ι]
    (e : Ensemble X ι) {m N : ℕ} {C c K ε : ℝ}
    (M : Measurement J (Fin m → ι)),
    0 < m → 0 < N → 0 < ε → 0 ≤ C → e.Isotropic 4 → e.Cap C c K →
    Fintype.card J * (m:ℝ) * C * exp (-c * K * (ε/m)^2) ≤ ε^N →
    (N:ℝ) * testKL (M.mass (e.ρ m))
      (fun j => 4^m * (M.F j).trace / (Fintype.card ι:ℝ)^m) ε ≤
      m * e.H N - e.H (m*N) + log 2

/-- One independent input on the first slot, and one shared input
on the remaining m slots. -/
def firstVec (m : ℕ) (v w : ι → ℝ) : (Fin (m+1) → ι) → ℝ :=
  tensorVec (Fin.cons v (fun _ : Fin m => w))

def SplitComparison : Prop :=
  ∀ {X ι J : Type} [Fintype X] [Fintype ι] [Fintype J] [DecidableEq ι]
    (e : Ensemble X ι) {m N : ℕ} {C c K ε : ℝ}
    (M : Measurement J (Fin (m+1) → ι)) (q : J → ℝ),
    0 < N → 0 < ε → 0 ≤ C → e.Cap C c K →
    (∀ j z, 0 < e.μ z →
      e.μ.E (fun x => quad (M.F j) (firstVec m (e.s x) (e.s z))) ≤ q j) →
    Fintype.card J * C * exp (-c * K * ε^2) ≤ ε^N →
    (N:ℝ) * testKL (M.mass (e.ρ (m+1))) q ε ≤
      e.H N + e.H (m*N) - e.H ((m+1)*N) + log 2

/-- Strong subadditivity for the sequence of identical pure-state copies. -/
def Diminishing : Prop :=
  ∀ {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι] (e : Ensemble X ι) (n : ℕ),
    e.H (n+2) - e.H (n+1) ≤ e.H (n+1) - e.H n

end LogRank.PowersEntropy
