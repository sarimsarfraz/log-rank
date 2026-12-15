module
public import LogRank.ScaleModel.NumericStep
public import LogRank.ScaleModel.Spec

/-! Numerical schedule and terminal pruning conditions for common polynomial moments. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleCuts

/-- One pass over sizes n down to halfSize n. The k-indexed tier is the one
present before the step from k to k−1. The cost gives an upper bound on all
remaining changes at that index, including later passes. -/
structure Pass where
  s : Stage
  n : ℕ
  m : ℕ
  tier : ℕ → Tier
  cost : ℕ → ℝ
  rate : ℕ → ℝ
  gap : ℝ
  η : ℝ
  loss : ℝ
  W : ℝ
  W' : ℝ
  δ : ℝ
  δ' : ℝ
  c' : ℝ
  hn : 21 ≤ n
  hm : n ≤ m
  hw : 2 ≤ W
  hw' : 2 ≤ W'
  hδ : 0 < δ
  hδ' : 0 < δ'
  hc' : 0 ≤ c'
  hη : 0 < η
  hη' : η ≤ 1
  hloss : 1 ≤ loss

namespace Pass
variable (b : Pass)

def mid := halfSize b.n
def p := arity (b.n+b.m)
def low := (b.tier b.mid).W*b.s.T^b.mid
def z := b.s.T^(b.n+1)
def depth := b.tier b.mid
def step (k : ℕ) (hk : b.mid < k) (hk' : k ≤ b.n) : Step :=
  ⟨b.s,b.n,b.m,k,b.tier k,b.tier (k-1),b.rate k,b.gap,b.η,b.hn,b.hm,hk,hk',b.hη,b.hη'⟩

/-- Raw coefficient bound at terminal pruning. -/
def raw := b.depth.P * b.depth.S^b.p
def rankRate := b.rate b.mid
def count := (b.mid+2:ℝ)^(b.p+1)
def total := 10*b.W*b.count*(b.raw+1)
def trimError (ζ : ℝ) := b.total*(b.p+2)*ζ
def scale := multiplier b.s.C b.s.D b.rankRate

/-- Values of ζ and ε are free small tolerances. A polynomial threshold in
their logarithms suffices, even when the spectral bin count is exponential. -/
structure Tail (ζ ε : ℝ) : Prop where
  hζ : 0 < ζ
  hε : 0 < ε
  hε' : ε ≤ 1
  rate : 0 < b.rankRate
  rate' : b.rankRate ≤ 1
  grow : b.s.RegSize b.rankRate (b.rankRate+b.gap) (10*(b.n+2:ℝ))
  dimension : b.low^(b.p+1) ≤ b.s.K^b.s.D
  output : b.z ≤ b.s.K^b.s.D
  lower : 192/b.rankRate ≤ log b.s.K
  multi : (2+b.s.D+(b.p+1:ℝ)+1/b.rankRate+log (2/ε))^b.s.L ≤ log b.s.K
  operator : (2+b.s.D+1/b.rankRate+log (2*(4*b.raw)/ε))^b.s.L ≤ log b.s.K
  first : 10*(b.n+2:ℝ) * (b.s.T^9*(4*b.s.K^(-b.rankRate/3))/ζ^2) ≤ 1/4
  trim : b.scale^2 *
    ((2*b.scale^(2*(b.p+1))*(b.W/b.s.T)+2*ε^2)*b.raw^2+ε^2) ≤ ζ^2
  all : 10*(b.n+2:ℝ)*b.W*b.count*exp (-(b.s.K^(b.rankRate/2))) ≤ 1/4
  cost : b.s.K^(b.rankRate+b.gap)+log 2+b.c' ≤ b.cost b.mid
  fields : b.W+10*(b.n+2:ℝ)^2 ≤ b.W'
  width : b.depth.W ≤ b.W'
  approximate : wordLoss b.m b.total * b.trimError ζ ≤ b.η/2
  recurse : b.total^b.m*b.δ' ≤ b.η/2

/-- Sufficient conditions for a full pass. -/
structure Ready (check : ReplaceData → Prop) : Prop where
  stack : b.W*b.W ≤ b.s.T
  low : 4*b.W^2 ≤ (b.tier b.n).W
  width : ∀ k, b.mid ≤ k → k ≤ b.n → (b.tier k).W ≤ b.s.T
  baseP : 4^b.p ≤ (b.tier b.n).P
  steps : ∀ (k : ℕ) (hk : b.mid < k) (hk' : k ≤ b.n),
    ∃ w : Work, NumericStep check (b.step k hk hk') w
  cost : ∀ (k : ℕ), b.mid < k → k ≤ b.n →
    b.s.K^(b.rate k + 2*b.gap) + b.cost (k-1) ≤ b.cost k
  later : ∀ (k : ℕ), b.mid < k → k ≤ b.n →
    b.cost (k-1) ≤ b.s.K^(b.rate k - 10*b.gap)
  gain : ∀ (k : ℕ) (hk : b.mid < k) (hk' : k ≤ b.n),
    wordLoss b.m (b.step k hk hk').B₁ ≤ b.loss
  tail : ∃ ζ ε : ℝ, b.Tail ζ ε
  error : b.W^b.m * (b.η*(b.loss+1)^(b.n+1)) ≤ b.δ

end Pass

/-- The final regularization, with no subsequent changes of law. -/
structure SmallEnd (s : Stage) (n m : ℕ) (W δ c a b : ℝ) : Prop where
  hn : 9 ≤ n
  hn' : n ≤ 20
  hw : 2 ≤ W
  hδ : 0 < δ
  size : s.RegSize a b W
  dim : W*s.T^20 ≤ s.K^s.D
  rate : 192/a ≤ log s.K
  cost : s.K^b ≤ c
  error : wordLoss m 1 * √(W*s.T^20*(4*s.K^(-a/3))) ≤ δ

/-- A recursive parameter certificate. Both dimensions and costs are explicit,
including the parameters passed to the smaller problem. -/
inductive Program (check : ReplaceData → Prop) (K T : ℝ) :
    ℕ → ℕ → ℝ → ℝ → ℝ → Prop
  | small {s : Stage} {n m : ℕ} {W δ c a b : ℝ}
      (hk : s.K = K) (ht : s.T = T) (h : SmallEnd s n m W δ c a b) :
      Program check K T n m W δ c
  | step {b : Pass} {c : ℝ} (hk : b.s.K = K) (ht : b.s.T = T)
      (h : b.Ready check) (hc : b.cost b.n ≤ c)
      (next : Program check K T b.mid b.m b.W' b.δ' b.c') :
      Program check K T b.n b.m b.W b.δ c

def Schedule (check : ReplaceData → Prop) (α C : ℝ) : Prop :=
  ∀ {n : ℕ} {K δ : ℝ},
    9 ≤ n → 2 ≤ K → 0 < δ → δ < 1 →
    exp (C * (log (2+n:ℝ))^2) * (2 + log (2/δ))^C ≤ log K →
    Program check K (K^α) n (4*n) 2 δ (K^(1/4:ℝ))

end LogRank.ScaleModel
