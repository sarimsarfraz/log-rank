module
public import LogRank.TangentOptimize.Trial

/-! Cost accounting through bin selection, regularization and the optional restriction. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {J : ℕ} {A B : Index J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]

namespace Trial
variable (t : Trial X Y A B) {n k : ℕ} {ν η : Law X} {q : Index J}
  {b : ∀ j, A j → ℝ} {f : X → Slots A B → ℝ}

local notation "fee" => t.K^(t.α+t.σ)
local notation "rate" => t.K^(t.α+2*t.σ)

lemma none_spent : Change t.μ t.μ (t.actual 0) := by
  intro x
  simp [actual,budget]

lemma spend {C : ℝ} (h : Change t.μ ν (t.actual n)) (hν : Change ν η C) (hc : C ≤ 3*fee) :
    Change t.μ η (t.actual (n+1)) := by
  refine (h.trans hν).mono ?_
  unfold actual budget
  push_cast
  linarith only [hc]

lemma afford (h : Change t.μ ν (t.actual n)) (hn : n ≤ attempts J t.H) :
    Change t.μ ν rate :=
  h.mono ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn)
    (by linarith only [t.costs.unit_price])).trans t.costs.full_price)

lemma spent_bin (h : Change t.μ ν (t.actual n))
    (hν : Change ν η (log (binCost t.H t.R t.β))) :
    Change t.μ η (t.actual (n+1)) :=
  t.spend h hν (by linarith only [t.costs.unit_price,t.costs.bin_price])

lemma spent_regular (h : Change t.μ ν (t.actual n))
    (hν : Change ν η (log (binCost t.H t.R t.β))) {τ : Law X} (hτ : Change η τ fee) :
    Change t.μ τ (t.actual (n+1)) :=
  t.spend h (hν.trans hτ) (by linarith only [t.costs.unit_price,t.costs.bin_price])

lemma spent_gain (h : Change t.μ ν (t.actual n))
    (hν : Change ν η (log (binCost t.H t.R t.β))) {τ ζ : Law X} (hτ : Change η τ fee)
    (hζ : Change τ ζ (log 2)) :
    Change t.μ ζ (t.actual (n+1)) :=
  t.spend h ((hν.trans hτ).trans hζ) (by linarith only [t.costs.unit_price,
    t.costs.bin_price,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])

end Trial

end LogRank.TangentOptimize
