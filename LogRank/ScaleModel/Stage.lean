module
public import LogRank.ScaleModel.Stable
public import LogRank.ScaleModel.Refresh
public import LogRank.ScaleModel.AtomSplit

/-! Common numerical parameters of the finite dimension-reduction estimates. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts

/-- The constants in force for all applications within one dimension pass. -/
structure Stage where
  K : ℝ
  D : ℝ
  α : ℝ
  C : ℝ
  ξ : ℝ
  L : ℕ
  J : ℕ
  hk : 2 ≤ K
  hd : 1 ≤ D
  hξ : 0 < ξ
  hξ' : ξ ≤ 1
  estimates : Estimates α C L
  reg : Regularization J

namespace Stage
variable (s : Stage)

def a := gaugeRate s.α
def T := s.K^s.α
def M := multiplier s.C s.D s.a

lemma hk' : 1 ≤ s.K := (by norm_num : (1:ℝ) ≤ 2).trans s.hk
lemma hk0 : 0 < s.K := zero_lt_one.trans_le s.hk'
lemma hd0 : 0 < s.D := zero_lt_one.trans_le s.hd
lemma hα : 0 < s.α := s.estimates.1
lemma hc : 1 ≤ s.C := s.estimates.2.2.1
lemma hL : 1 ≤ s.L := s.estimates.2.2.2.1
lemma ha0 : 0 < s.a := mul_pos (by norm_num) s.hα
lemma ha1 : s.a ≤ base/100 := s.estimates.2.1
lemma ha : s.a ≤ 1 := s.ha1.trans (by norm_num [base])
lemma ht : 1 ≤ s.T := one_le_rpow s.hk' s.hα.le
lemma hm : 1 ≤ s.M := by
  have := s.hc
  have := s.hd
  have := s.ha0
  exact Real.one_le_exp_iff.mpr (by positivity)
lemma extract : Extract s.α s.C s.L := s.estimates.2.2.2.2.1
lemma cover : Cover s.C s.L := s.estimates.2.2.2.2.2.1
lemma operator : Operator s.C s.L := s.estimates.2.2.2.2.2.2.1
lemma relative : Relative s.C s.L := s.estimates.2.2.2.2.2.2.2.1
lemma multi : Multi s.C s.L := s.estimates.2.2.2.2.2.2.2.2

def CoverSize (R : ℝ) := (2+s.D+1/s.a+log (2*R))^s.L ≤ log s.K
def RegSize (a b i : ℝ) := RegBudget s.K s.D a b i s.J
def CutSize (R τ i j : ℝ) := CutBudget s.K s.D R s.ξ τ i j s.L

/-- Sufficient scalar conditions for preparing the centered witness law. -/
structure PairSize (d e z t P R δ ε : ℝ) : Prop where
  hR : 4 ≤ R
  he : 0 < ε
  he' : ε ≤ 1
  hg : 192/finalRate ≤ log s.K
  hl : (2+log 3+log (2*s.D)+1/(base/64-finalRate))^s.J ≤ log s.K
  hl' : (2+s.D+1/finalRate+log (2*R/ε))^s.L ≤ log s.K
  hdU : 2*d+1 ≤ s.K^s.D
  hdH : 2*e ≤ s.K^s.D
  hdV : z ≤ s.K^s.D
  ht : 0 < t
  hp : 4*P ≤ R
  hδ : 0 ≤ δ
  small : (multiplier s.C s.D finalRate)^2 *
    ((4*s.K^(-finalRate/6))^2 * t⁻¹ * (z * R^2)) + ε^2 ≤ δ^2

variable {s}

lemma PairSize.preparation {d e z t P R δ ε : ℝ} {X U V H : Type}
    [Fintype X] [Fintype U] [Fintype V] [Fintype H]
    (h : s.PairSize d e z t P R δ ε)
    (hU : (Fintype.card U:ℝ) ≤ d) (hH : (Fintype.card H:ℝ) ≤ e)
    (hV : (Fintype.card V:ℝ) ≤ z) :
    PairPreparation X U H V s.K t P δ := by
  have := h.ht
  apply pair_preparation s.reg s.relative s.hk s.hd h.hR h.he h.he' h.hg h.hl h.hl'
    _ _ (hV.trans h.hdV) h.ht h.hp h.hδ
  · refine le_trans ?_ h.small
    gcongr
  · simp only [RealSpace,Fintype.card_sum,Nat.cast_add]
    linarith only [hU,h.hdU]
  · simp only [RealSpace,Fintype.card_sum,Nat.cast_add]
    linarith only [hH,h.hdH]

end Stage
end LogRank.ScaleModel
