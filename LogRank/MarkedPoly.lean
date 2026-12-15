module

public import LogRank.MarkedPoly.Agreement

/-!
# Marked records for the matrix inverse theorem
-/

@[expose] public section
noncomputable section
namespace LogRank.MarkedPoly
open Entropy Entropy.Law GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset Real
open scoped Classical ComplexConjugate InnerProductSpace Matrix

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
  {I : Type} [Fintype I] [DecidableEq I]
  {μ : Law (Key P)} {K L : ℝ} {d D : ℕ} {u : Key P → G → ℂ}

open MonoidRows

variable {B : Key P → Finset (Key P × Key P)}
  {book : Finset (I × Key P) → Finset (Key P)}
  {ready : MarkedRows.Record I (Key P) → Prop}
  {localData : MarkedRows.Record I (Key P) → LocalData P I}

open MatrixRows

/-- Incompatibility of weak parent bounds and short pair cancellation.
This uses finite sign probes and exact conditional resampling. -/
theorem impossible_key (h : MarkedRows.Scale d D (Fintype.card I) K L)
    (hh : log K ≤ 10^20*(D:ℝ)^2) (hs : Stretched.small μ K d)
    (hb : MonoidHeat.WeakBound μ K d) (hdec : Decoder μ K)
    (hg : RareBad μ K (fun a => a ≠ Key.bad))
    (hu : ∀ a, Coeff (charVal a) (u a)) (hn : ∀ a, 0 < μ a → size (u a) = 1)
    (hB : Book μ u D L B) (hc : MarkedRows.GoodBook μ K L D book)
    (hl : Localization μ u K D book ready localData) : False := by
  obtain ⟨E⟩ := scene_exists h (hh.trans (mul_le_mul_of_nonneg_left h.D3 (by norm_num))) hs hb hdec hc
  refine E.contradiction h (ready := ready) (B := B)
    (single := MatrixRows.single u localData) (joint := joint E u)
    (fun r hr => (hl.sound r hr).1) (fun a l h => (hB.good a l h).1) hB.card hB.miss
    (matching_bound E h hdec hg hu hl) (fixed E u) ?_
    (single_orth hu hl) (product_bound hu hn hl) (cross hu hB localData)
    (fun t ht => hB.mixed_unit (current E t) (E.sum t) hu hn (sum_eq E ht))
    (cancellation E hu hB)
  intro r hr
  exact (localData r).unit (hl.sound r hr).2.2 (hu r.1) (hn r.1 (hl.sound r hr).2.1)


end LogRank.MarkedPoly
