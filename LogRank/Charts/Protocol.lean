module
public import LogRank.Charts.Pullback
public import LogRank.SectionGroups
public import LogRank.Sections.Product

/-! Protocol transfer through arbitrary surjective charts. -/
@[expose] public section
noncomputable section
namespace LogRank.Charts
open Finset Matrix Module
open scoped Classical

variable {G H P X Y ι : Type} [Group G] [Group H] [Group P] [Fintype ι] [DecidableEq ι]
  [Fintype G] [Fintype H] {B : ℝ}

/-- No complexity or cardinality restriction on the private maps x and y. -/
theorem protocol (hs : Sections.Small G B) (ht : Sections.Small H B) (hB : 1 ≤ B)
    {f : P → Bool} {a : G → P} {b : H → P} {d e : ℕ}
    (ρ : P →* Matrix ι ι ℂ) (hf : (fun p => (sign (f p):ℂ)) ∈ entries ρ)
    (ha : Width (ρ ∘ a) d) (hb : Width (ρ ∘ b) e)
    (sa : Function.Surjective a) (sb : Function.Surjective b)
    (x : X → P) (y : Y → P) :
    ∃ k : ℕ, Protocol (fun i j => f (x i * y j)) k ∧
      (k:ℝ) ≤ max (B^218) (twoThirdsCost (d*e)) := by
  obtain ⟨k,hk,hc⟩ := SectionDescent.protocol_of_rank SectionDescent.inverse
    (hs.prod ht) hB _ (pull_rank ρ hf ha hb)
  exact ⟨k,private_protocol f sa sb x y hk,hc⟩

end LogRank.Charts
