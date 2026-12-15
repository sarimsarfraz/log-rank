module

public import LogRank.ScaleBundle.Reverse

/-!
# A fixed violating tuple from independent failure of the bundle test
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace Bundle

variable {H G I J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {s : ℕ}
  {N : Gauge (∀ j, W j)} {Y : Gauge G} {C : Matrix (∀ j, W j) (H × G) ℝ}
  {β : I → G → ℝ} {w : ∀ j, W j → ℝ} {p : Fin s → H → ℝ} {y : Fin s → G → ℝ}
  {F α Q R L h t b : ℝ}

variable {X : Type} [Fintype X] {μ : Law X}

/-- Swapping roles inside the two-input map preserves failure under
the product of the marginal laws. -/
lemma exchange_failure (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (μ : Law X) (b : ℝ) (x : X → H → ℝ) (z : X → G → ℝ) :
    failure μ N (exchange C) b z x = failure μ N C b x z := by
  simp only [failure,Law.prob_E,Pass,exchange_mul]
  exact μ.E_comm μ _

lemma violating {p : X → Fin s → H → ℝ} {y : X → Fin s → G → ℝ}
    (hs : 0 < (s:ℝ)) (hq : 0 < Q) (hm : 100*α ≤ Q*b)
    (hy : ∀ i, 0 < μ i → ∀ l, Y.adm (y i l))
    (hf : t < failure μ N (collect s C Q) b (fun x => pad (p x)) (fun i => pad (y i))) :
    ∃ z : Fin s → G → ℝ, (∀ l, Y.adm (z l)) ∧
      t < μ.prob (fun x => Violates N C α (p x) z) := by
  by_contra! h
  refine hf.not_ge (μ.E_le_of_forall_le fun i hi => ?_)
  exact (μ.prob_mono (fun x hx => pass_pad hq hs hm hx)).trans (h (y i) (hy i hi))

end Bundle

open Bundle

/-- In the Hilbert case use the interchanged readout uniformly across
the law. Otherwise the second ceiling is available at every label. -/
theorem bundle_principle : BundlePrinciple := by
  intro H G I J X _ _ _ _ _ W _ s T u μ N Y C β p y K D f F α Q R L
    hk hd hf hu ht hh hg hr hs hs' ha hq hm hrl ha' hq' hb hb' hc hy hn hβ hx
  have hH := card_space s hk hd hs' hh
  have hG := card_space s hk hd hs' hg
  have hN : ∀ j, Bound (N.B j) L := fun j => (hn j).mono hrl
  refine violating (y := y) hs hq hm (fun i hi => (hx i hi).second) ?_
  by_cases hl : Hilbert N Y
  · rw [← exchange_failure]
    exact selected_escape hk hd hf hu ht hG hH (reverse_budget hb hb')
      (reverse_maps hs ha hq hr hrl ha' hq' hc hβ) hN
      (fun x h => reverse_choice hl hs ha hb.slack hq (hx x h))
  exact selected_escape hk hd hf hu ht hH hG hb
    (direct_maps hs ha hb.slack hq hr hrl ha' hq' hc hy hβ) hN
    (fun x h => direct_choice hs ha hb.slack hq hl (hx x h))

#print axioms bundle_principle

end LogRank.ScaleTransfer.Coord
