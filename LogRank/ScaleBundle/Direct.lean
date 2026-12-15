module

public import LogRank.ScaleBundle.Tests

/-!
# The direct order of the two bundled inputs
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

lemma block_feasible {x : Space s H → ℝ} (hs : 0 < (s:ℝ)) (ha : 0 < α) (hf : gap ≤ F)
    (ht : firstTests N (tests s C β α F) x 1) (l : Fin s) :
    ∃ u, feasible N C β (α*F) u ∧
      part x l = max (vnorm (part x l)) (interval s) • u := by
  let a := max (vnorm (part x l)) (interval s)
  have hpos := gap_pos.trans_le hf
  have hv := interval_pos hs
  have hu : interval s ≤ a := le_max_right _ _
  have hp := hv.trans_le hu
  have hk : 0 < α*F*interval s := by positivity
  refine ⟨a⁻¹ • part x l,⟨?_,?_⟩,(smul_inv_smul₀ hp.ne' _).symm⟩
  · rw [vnorm_scale,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
    exact le_max_left _ _
  intro i
  have h := ht (l,i)
  rw [tests_mul] at h
  have he := pass_scaled hk.le h
  rw [smul_inv_smul₀ hk.ne',mul_one] at he
  rw [Pass,scale_left,mulVec_smul]
  refine (pass_scaled (inv_pos.mpr hp).le he).mono ?_
  rw [inv_mul_le_iff₀ hp,mul_comm a]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

lemma direct_cap (hs : 0 < (s:ℝ)) (ha : 0 < α) (hf : gap ≤ F) (hq : 0 < Q)
    (hh : 0 < h) (hc : ceiling N Y C β (α*F) w ((F/gap)*h)) :
    Cap N (tests s C β α F) (gauge s Y) F (target (collect s C Q) w (Q/h)) := by
  intro x z hx ht hz
  have hp := gap_pos
  have h₁ := gap_pos.trans_le hf
  have he := combined hq hh (by norm_num : (0:ℝ) ≤ 2) (by positivity) hc
    (fun l => le_max_of_le_left (vnorm_nn (part x l)))
    (block_feasible hs ha hf ht) (max_bound hs hx) (gauge_parts hz)
  exact he.trans_eq (by field_simp)

lemma direct_choice (hs : 0 < (s:ℝ)) (ha : 0 < α) (hf : gap ≤ F) (hq : 0 < Q)
    (hno : ¬Hilbert N Y) (hc : Candidate N Y C β F α Q p y) :
    Chosen N (tests s C β α F) (gauge s Y) (collect s C Q) F (pad p) (pad y) := by
  obtain ⟨w,h,hw,hq',hs',hc',hor⟩ := hc.cert
  have hh := hq.trans_le hq'
  exact ⟨pad_unit hs (fun l => (hc.first l).1),pad_tests hs ha hf hc.first,
    gauge_pad hs hc.second,w,Q/h,hw,div_nonneg hq.le hh.le,(div_le_one hh).mpr hq',
    pad_score hq hh hs',direct_cap hs ha hf hq hh (hor.resolve_right hno),
    fixed_cap hs hq hh hc' hc.first⟩

lemma direct_maps (hs : 0 < (s:ℝ)) (ha : 0 < α) (hf : gap ≤ F) (hq : 0 < Q)
    (hr : 1 ≤ R) (hrl : R ≤ L) (ha' : (s:ℝ)*R/α ≤ L) (hq' : (s:ℝ)*R/Q ≤ L)
    (hc : Bound C R) (hy : ∀ j, Bound (Y.B j) R) (hb : ∀ i, Y.adm (β i)) :
    MapBounds (tests s C β α F) (gauge s Y) (collect s C Q) L :=
  ⟨fun i => (tests_bound hs ha hf (zero_le_one.trans hr) hc hb i).mono ha',
    fun j => (gauge_bound s hr hy j).mono hrl,
    (collect_bound s (zero_le_one.trans hr) hc hq).mono hq'⟩

end Bundle
end LogRank.ScaleTransfer.Coord
