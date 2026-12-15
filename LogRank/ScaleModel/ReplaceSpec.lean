module
public import LogRank.ScaleModel.NumericStep

/-! Numerical hypotheses for the Gaussian comparison in a single pass step. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleCuts

namespace ReplaceData
variable (b : ReplaceData)

/-- Upper bound on the number of primitive slots and expansion lengths. -/
def Q : ℕ := 100*(b.m+b.p+2)^3
def width : ℝ := 100*(b.m+2:ℝ)*(b.d+b.e+b.h+b.z+1)
def baseCost : ℝ := 100*(b.m+b.p+2:ℝ)*(b.s.M+b.B₁+1)
def rate₀ : ℝ := b.rate-4*b.gap
def rate₁ : ℝ := b.rate-3*b.gap
def late : ℝ := b.rate-6*b.gap
def gain := multiplier b.s.C b.s.D finalRate
def variance := (4*b.s.K^(-finalRate/6))^2

/-- G covers all pointwise witness bounds and expansions. R also covers the
unrestricted operator norms that may involve the large partial coefficients.
The threshold τ gives correlation 100δ. We use κ for discarded errors and
ε for the additive tolerances in the relative and multilinear estimates. -/
structure Checks (G R τ δ κ ε : ℝ) : Prop where
  hm : 1 ≤ b.m
  hp : b.m ≤ b.p
  hd : 1 ≤ b.d
  he : 1 ≤ b.e
  hh : 1 ≤ b.h
  hz : 1 ≤ b.z
  hl : 1 ≤ b.l
  ht : b.l ≤ b.t
  ht' : b.t⁻¹ * b.s.T ≤ 1
  dimension : b.h * b.t⁻¹ ≤ b.s.T^2
  hB₀ : 1 ≤ b.B₀
  hB₁ : 10*(b.B₀+1)*(b.s.bound+1) ≤ b.B₁
  hP : 1 ≤ b.P
  hS : 1 ≤ b.S
  hω : 0 < b.ω
  hω' : b.ω ≤ 1
  hη : 0 < b.η
  hη' : b.η ≤ 1
  hgap : 0 < b.gap
  hgap' : b.gap ≤ 1/1000
  hrate : 1/10 ≤ b.rate
  hrate' : b.rate ≤ 1/5
  hG : b.baseCost^b.Q ≤ G
  hR : (G*b.P*b.S^b.p)^b.Q ≤ R
  hdim : b.width^b.Q ≤ b.s.K^b.s.D
  degree : b.a.q = b.p+b.p
  low : responseWidth b.p b.d ≤ b.a.d
  many : b.m*b.l+1 ≤ b.a.d
  high : 8*max b.e b.t ≤ b.a.e
  cap : 10*padFactor b.a.q*realFactor b.p*b.s.M*b.P ≤ b.a.P
  slope : responseSlope b.p b.S ≤ b.a.S
  hτ : 0 < τ
  step : G^4*τ ≤ b.η
  hδ : 0 < δ
  hδ' : δ ≤ τ
  prec : 100*δ ≤ precision b.s.C b.s.D R b.s.ξ τ b.Q b.Q
  fit : G^4*√b.ω ≤ δ
  hκ : 0 < κ
  small : R^4*κ ≤ b.ω
  hε : 0 < ε
  hε' : ε ≤ 1
  main : b.s.RegSize b.rate₀ b.rate₁ 1
  fresh : b.s.RegSize finalRate (base/64) (10*(b.m+1:ℝ))
  gap : 192/b.gap ≤ log b.s.K
  rate : 192/finalRate ≤ log b.s.K
  spare : R^4*b.s.K^base ≤ b.s.K^b.rate₀
  shift : b.s.K^(-b.gap/3) ≤ κ
  center : 4*b.s.K^(-finalRate/6) ≤ κ
  cover : b.s.CoverSize R
  list : log (2+((2^b.p+1)*exp (b.s.K^b.s.a)+1)^b.m) ≤ b.s.K^(10*b.s.a)
  cut : b.s.CutSize R τ b.Q b.Q
  cost : log (R/δ)+b.s.K^(base/64) ≤ b.s.K^(base/32)
  robust : b.s.K^b.rate₁ + (b.s.K^(base/2)+b.s.K^(base/32)) ≤ b.s.K^b.rate
  rel : (2+b.s.D+1/finalRate+log (2*R/ε))^b.s.L ≤ log b.s.K
  multi : (2+b.s.D+b.m+1/finalRate+log (2/ε))^b.s.L ≤ log b.s.K
  pair : b.gain^2 * (b.variance*b.t⁻¹*(b.h*R^2)) + ε^2 ≤ κ^2
  product : (2*b.gain^(2*b.m)*(b.variance*b.t⁻¹+b.l⁻¹*b.l⁻¹)*b.h+2*ε^2)*R^2 ≤ κ^2

end ReplaceData

def replacementCheck (b : ReplaceData) : Prop :=
  ∃ G R τ δ κ ε : ℝ, b.Checks G R τ δ κ ε

end LogRank.ScaleModel
