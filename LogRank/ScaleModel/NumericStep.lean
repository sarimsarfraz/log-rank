module
public import LogRank.ScaleModel.Corrects

/-! Explicit numerical interface for one real-field dimension step. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleCuts

def halfSize (n : ℕ) := (n+2)/2
def arity (n : ℕ) := 100*n^2
def Stage.bound (s : Stage) := 2*s.M

lemma Stage.bound_ge (s : Stage) : 1 ≤ s.bound := by
  unfold Stage.bound
  linarith only [s.hm]

/-- Dimension, value and partial coefficient allowances at a stage of a pass. -/
structure Tier where
  B : ℝ
  P : ℝ
  S : ℝ
  W : ℝ
  hB : 1 ≤ B
  hP : 1 ≤ P
  hS : 1 ≤ S
  hW : 1 ≤ W

structure Step where
  s : Stage
  n : ℕ
  m : ℕ
  k : ℕ
  start : Tier
  finish : Tier
  rate : ℝ
  gap : ℝ
  η : ℝ
  hn : 21 ≤ n
  hm : n ≤ m
  hk : halfSize n < k
  hk' : k ≤ n
  heta : 0 < η
  heta' : η ≤ 1

/-- The scalar parameters of the mixed moment comparison after the first compression.
The high slot has dimension at most h, and a final low slot at most e.
The threshold dimensions for the witness projections are t and l. -/
structure ReplaceData where
  s : Stage
  m : ℕ
  p : ℕ
  d : ℝ
  e : ℝ
  h : ℝ
  z : ℝ
  t : ℝ
  l : ℝ
  B₀ : ℝ
  B₁ : ℝ
  P : ℝ
  S : ℝ
  a : Allowance
  ω : ℝ
  η : ℝ
  rate : ℝ
  gap : ℝ

/-- Auxiliary quantities for the two compressions. The first fit has width d₀,e₀
and caps P₀,S₀. The first compression returns d₁,e₁ and P₁,S₁. Common upper bounds
for the two summands at the second compression have subscript two. -/
structure Work where
  τ : ℝ
  d₀ : ℝ
  e₀ : ℝ
  P₀ : ℝ
  S₀ : ℝ
  d₁ : ℝ
  e₁ : ℝ
  P₁ : ℝ
  S₁ : ℝ
  d₂ : ℝ
  e₂ : ℝ
  P₂ : ℝ
  S₂ : ℝ
  a : Allowance
  ω : ℝ

/-- A generous bound for telescoping words of affine Gaussian forms. -/
def wordLoss (m : ℕ) (B : ℝ) := (10*(m+1:ℝ)*(B+1))^(10*(m+1))

namespace Step
variable (b : Step)

def p := arity (b.n+b.m)
def q := b.p+b.p
def l := b.s.T^halfSize b.n
def t := b.s.T^(b.k-1)
def z := b.s.T^(b.n+1)
def d := b.start.W*b.l
def e := b.start.W*b.s.T^b.k
def M := b.s.bound
def B₀ := b.M*b.start.B+1
def B₁ := 10*(b.B₀+1)*(b.M+1)
def midCap (P : ℝ) := (b.p+1:ℝ)*(b.q+1)*(b.M*P)

def replacement (w : Work) : ReplaceData :=
  ⟨b.s,b.m,b.p,w.d₁,w.e₁,b.e,b.z,b.t,b.l,b.B₀,b.B₁,w.P₁,w.S₁,w.a,w.ω,
    b.η/3,b.rate,b.gap⟩

end Step

def Work.N (w : Work) : ℝ := Dictionary.count 1 (4/w.ω) w.ω

/-- Numerical obligations for a step. The condition on the residual comparison
is separated from the two compression estimates. -/
structure NumericStep (check : ReplaceData → Prop) (b : Step) (w : Work) : Prop where
  hτ : 0 < w.τ
  hτ' : w.τ ≤ 1
  hω : 0 < w.ω
  hω' : w.ω ≤ 1
  d₀ : 0 ≤ w.d₀
  e₀ : 0 ≤ w.e₀
  P₀ : 1 ≤ w.P₀
  S₀ : b.start.S ≤ w.S₀
  correction : Corrects b.p b.q b.d b.e b.z b.start.P b.start.S b.M
    w.d₀ w.e₀ w.P₀ w.S₀ w.τ (b.s.K^(12*base))
  compress₁ : Compress (b.p+b.q) b.p (b.d+w.d₀) b.z (b.midCap w.P₀)
    (b.start.P*w.S₀*2) w.S₁ w.τ (b.s.K^(4*base))
  dim₁ : b.d+w.d₀+1 ≤ w.d₁
  high₁ : w.e₀ ≤ w.e₁
  cap₁ : truncationFactor b.p * b.midCap w.P₀ ≤ w.P₁
  P₁ : b.start.P ≤ w.P₁
  S₁ : b.start.S ≤ w.S₁
  arity : w.a.q = b.q
  fitCost : Dictionary.expense 1 (4/w.ω) w.ω (b.s.K^b.rate) ≤ b.s.K^(b.rate+b.gap)
  comparison : check (b.replacement w)
  S₂ : 1 ≤ w.S₂
  dim₂ : w.d₁+1 ≤ w.d₂
  high₂ : w.e₁ ≤ w.e₂
  cap₂ : padFactor (b.p+b.q)*w.P₁ ≤ w.P₂
  slope₂ : w.S₁*2 ≤ w.S₂
  mix : b.start.S ≤ w.a.S*w.N
  mixDim : b.d+w.N*w.a.d ≤ w.d₂
  mixHigh : w.N*w.a.e ≤ w.e₂
  mixCap : b.B₀*b.midCap (4/w.ω*w.a.P) ≤ w.P₂
  mixSlope : b.start.P*(w.a.S*w.N)*2 ≤ w.S₂
  compress₂ : Compress (b.p+b.q) b.p (2*w.d₂) b.z (2*w.P₂) (w.S₂*2)
    b.finish.S w.τ (b.s.K^(4*base))
  dim : 2*w.d₂+1 ≤ b.finish.W*b.l
  high : 2*w.e₂ ≤ b.finish.W*b.t
  cap : truncationFactor b.p*(2*w.P₂) ≤ b.finish.P
  value : b.start.B+3+b.M*b.B₀ ≤ b.finish.B
  growP : b.start.P ≤ b.finish.P
  growS : b.start.S ≤ b.finish.S
  growW : b.start.W ≤ b.finish.W
  loss : wordLoss b.m b.B₁*(2*w.τ) ≤ b.η/3
  cost : b.s.K^(12*base) + b.s.K^(4*base) + b.s.K^(b.rate+b.gap) +
    b.s.K^(b.rate-3*b.gap) + b.s.K^(4*base) ≤ b.s.K^(b.rate+2*b.gap)
  future : b.s.K^(4*base)+b.s.K^(b.rate-10*b.gap) ≤ b.s.K^(b.rate-6*b.gap)
  robust : b.s.K^(b.rate-3*b.gap)+b.s.K^(b.rate-6*b.gap) ≤ b.s.K^b.rate

end LogRank.ScaleModel
