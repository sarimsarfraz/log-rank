module

public import LogRank.TangentBudget.Growth

/-!
# An explicit order of choices for the block schedule
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open TangentCoarse (rate levels ratio)
open TangentQuantum (growth)

namespace Regime

def grade (q : Regime) := 2000*(q.D+1)
def width (q : Regime) := 20*((q.D:ℝ)+1)
def label (q : Regime) := (q.grade:ℝ)+1

end Regime

/-- Constants from the two input comparison theorems. The other exponents
affect the threshold on K, without changing the schedule. -/
structure Rates where
  C₀ : ℝ
  C : ℝ
  B : ℕ
  U : ℕ
  hc₀ : 1 ≤ C₀
  hc : 1 ≤ C

namespace Rates

variable (c : Rates) (q : Regime)

def coefficient := exp (c.C₀*((q.D:ℝ)+1))
def loss := (residualGain q.grade (c.coefficient q))⁻¹
def delta := (8*c.loss q)⁻¹
def size := TangentCoarse.size q.K q.width (c.delta q)

def W := 8*exp (c.size q ^ c.B)
def G₀ := growth c.C (5*q.width) rate
def G := (10^6*q.label*(2+q.width)^c.B*c.G₀ q*c.W q)^8
def R := 16*c.G₀ q*c.W q
def h := (8*c.R q*c.W q)^2

/-- The number of blocks is fixed before the number of trials. -/
def radius := 64+(q.grade:ℝ)+log (c.h q)+2*log (c.G q)
def N := ⌈c.radius q ^ 3⌉₊
def height := 1+(c.N q:ℝ)*c.h q*c.G q^2
def H := 2*q.label*c.height q ^ q.grade
def C₃ := (100*q.label*2^q.grade*c.G q)^20
def gap := 10^5*((levels q.width:ℝ)+2)*((c.N q:ℝ)+1)

/-- Accuracy parameters are specified by their reciprocals. -/
def Y := 8*c.H q^2*c.loss q
def Z := 128*c.loss q
def cov := c.R q*c.G q
def shift := (c.N q:ℝ)*c.h q*c.C₃ q
def spread :=
  (2*(q.grade:ℝ)+1)^2 * c.shift q * c.H q^4 * (1+c.shift q)^(2*q.grade)
def P := 16*c.R q*q.label*c.W q*c.spread q*c.Z q^2

def T := ⌈c.h q*c.P q⌉₊
def first := ⌈exp (c.size q ^ c.U) * c.P q^3⌉₊
def last := (c.first q:ℝ)^(ratio q.width ^ c.B)
def fine := 8*c.W q*c.G q*c.H q*c.P q*c.last q

def plan : Plan where
  n := q.grade
  N := c.N q
  T := c.T q
  m₀ := c.first q
  D₀ := q.width
  G := c.G q
  G₀ := c.G₀ q
  H := c.H q
  R := c.R q
  w := (c.W q)⁻¹
  h := c.h q
  σ := (c.gap q)⁻¹
  δ := c.delta q
  η := (c.Y q)⁻¹
  ζ := (c.Z q)⁻¹
  ε₁ := (c.P q)⁻¹
  εcov := (c.cov q)⁻¹
  ε := (c.fine q)⁻¹

end Rates

end LogRank.TangentBudget
