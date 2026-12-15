module

public import LogRank.ScaleBundle.Linear

/-!
# Interchanging the input bundles when all norms are Hilbert norms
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

variable [Fintype I]

def vacuous (P V : Type) (i : Empty) : Matrix P V ℝ := i.elim

lemma reverse_choice (hl : Hilbert N Y) (hs : 0 < (s:ℝ)) (ha : 0 < α)
    (hf : gap ≤ F) (hq : 0 < Q) (hc : Candidate N Y C β F α Q p y) :
    Chosen N (vacuous _ _) (gauge s (firstGauge C β α)) (exchange (collect s C Q))
      F (pad y) (pad p) := by
  obtain ⟨w,h,hw,hq',hs',hc',_⟩ := hc.cert
  have hh := hq.trans_le hq'
  have hy := pad_unit hs (fun l => (hc.second l).1)
  have hp := gauge_pad hs (fun l => (first_adm hl ha _).mpr (hc.first l))
  refine ⟨hy,fun i => i.elim,hp,w,Q/h,hw,div_nonneg hq.le hh.le,
    (div_le_one hh).mpr hq',?_,?_,?_⟩
  · rw [exchange_target]
    exact pad_score hq hh hs'
  · intro z x hz _ hx
    refine (hilbert_bound hl ha hq hh hc' hz hx).trans ?_
    rw [le_div_iff₀ gap_pos]
    linarith only [gap_pos,hf]
  intro x hx
  exact hilbert_bound hl ha hq hh hc' hy.le hx

lemma reverse_maps (hs : 0 < (s:ℝ)) (ha : 0 < α) (hq : 0 < Q)
    (hr : 1 ≤ R) (hrl : R ≤ L) (ha' : (s:ℝ)*R/α ≤ L) (hq' : (s:ℝ)*R/Q ≤ L)
    (hc : Bound C R) (hb : ∀ i, Y.adm (β i)) :
    MapBounds (vacuous _ _) (gauge s (firstGauge C β α)) (exchange (collect s C Q)) L :=
  ⟨fun i => i.elim,gauge_bound s (hr.trans hrl)
    (first_bound hs ha (zero_le_one.trans hr) ha' hc hb),
    exchange_bound ((collect_bound s (zero_le_one.trans hr) hc hq).mono hq')⟩

lemma reverse_budget {T u v q r : ℕ} (hb : Budget T q u v r F L t)
    (hc : logCard (Fin s → Option I) ≤ T) :
    Budget T q (Fintype.card Empty) (Fintype.card (Fin s → Option I))
      r F L t := by
  refine ⟨hb.large,hb.slack,hb.slack_le,hb.op,hb.op_le,hb.rate,hb.rate_le,hb.tolerance,
    hb.factors,?_,hc,hb.output⟩
  have hh := logCard_le Empty
  have he : 2 + (Fintype.card Empty:ℝ) ≤ T := by
    rw [Fintype.card_empty,Nat.cast_zero]
    linarith only [hb.scale]
  exact hh.trans he

end Bundle
end LogRank.ScaleTransfer.Coord
