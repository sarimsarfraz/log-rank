module
public import LogRank.TangentOptimize.Threshold

/-! Regularizing all the individual programs and their product tests in a single list. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {I : Type} [Fintype I]

abbrev Inputs (I : Type) := I ⊕ I ⊕ I

def space (S : I → Type) : Inputs I → Type
  | .inl i => S i
  | .inr (.inl i) => Unit × S i
  | .inr (.inr i) => (Unit × S i) × S i

variable {S : I → Type} [∀ i, Fintype (S i)]

@[instance_reducible] def spaceFinite (S : I → Type) [∀ i, Fintype (S i)] : ∀ j, Fintype (space S j)
  | .inl i => inferInstanceAs (Fintype (S i))
  | .inr (.inl i) => inferInstanceAs (Fintype (Unit × S i))
  | .inr (.inr i) => inferInstanceAs (Fintype ((Unit × S i) × S i))

attribute [local instance] spaceFinite

def constantOne (X : Type) (_ : X) (_ : Unit) := (1:ℝ)

def unitPair (s : Signal μ Z) (x : X) := prodVec (constantOne X x) (s.v x)

def unitTriple (s : Signal μ Z) (x : X) := prodVec (unitPair s x) (s.v x)

def inputs (s : ∀ i, Signal μ (S i)) : ∀ j, X → space S j → ℝ
  | .inl i => (s i).v
  | .inr (.inl i) => unitPair (s i)
  | .inr (.inr i) => unitTriple (s i)

omit [Fintype I] in
lemma inputs_bdd (s : ∀ i, Signal μ (S i)) (j : Inputs I) :
    Bdd μ (inputs s j) 1 := by
  have hj (i : I) : Bdd μ (unitPair (s i)) 1 := by
    have h := pair_bdd (unit_bdd μ) (signal_bdd (s i))
    rw [one_mul] at h
    exact h
  rcases j with i|i|i
  · exact signal_bdd (s i)
  · exact hj i
  · have h := pair_bdd (hj i) (signal_bdd (s i))
    rw [mul_one] at h
    exact h

omit [Fintype I] in
lemma input_dim {K c : ℝ} (hK : 1 ≤ K) (hc : 0 ≤ c)
    (hs : ∀ i, (Fintype.card (S i) : ℝ) ≤ K^c) (j : Inputs I) :
    (Fintype.card (space S j) : ℝ) ≤ K^(2*c) := by
  have hk := zero_lt_one.trans_le hK
  have hd := Real.rpow_le_rpow_of_exponent_le hK (by linarith only [hc] : c ≤ 2*c)
  rcases j with i|i|i
  · exact (hs i).trans hd
  · change (Fintype.card (Unit × S i) : ℝ) ≤ _
    rw [Fintype.card_prod,Fintype.card_unit,one_mul]
    exact (hs i).trans hd
  · change (Fintype.card ((Unit × S i) × S i) : ℝ) ≤ _
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_unit,one_mul,Nat.cast_mul,two_mul,rpow_add hk]
    exact mul_le_mul (hs i) (hs i) (Nat.cast_nonneg _) (by positivity)

namespace Batch
variable {n : ℕ} {K D M δ α σ : ℝ} (p : Batch K D M δ α σ n)
include p
local notation "N" => prepSize K D M δ
local notation "P" => programCost M δ

lemma regular (hr : Regularization n) (hI : (Fintype.card I : ℝ) ≤ M)
    (s : ∀ i, Signal μ (S i)) (hs : ∀ i, (Fintype.card (S i) : ℝ) ≤ K^P) :
    ∃ ν : Law X, Change μ ν (K^(α+σ/2)) ∧
      ∀ i, Scalar ν K α (unitTriple (s i)) ∧ Mixed ν K α (unitPair (s i)) (s i).v := by
  have h : (Fintype.card (Inputs I) : ℝ) ≤ 3*M := by
    rw [Fintype.card_sum,Fintype.card_sum,Nat.cast_add,Nat.cast_add]
    linarith only [hI]
  obtain ⟨ν,hν,h₁,h₂,_⟩ := p.margin.regular (W := space S) hr
    (by linarith only [p.p1] : 1 ≤ 2*P)
    (p.logCount (Nat.cast_nonneg _) h) p.logDim (input_dim p.k1 p.pp.le hs)
    (inputs s) (inputs_bdd s)
  exact ⟨ν,hν,fun i => ⟨h₁ (.inr (.inr i)),h₂ (.inr (.inl i)) (.inl i)⟩⟩

end Batch

end LogRank.TangentOptimize
