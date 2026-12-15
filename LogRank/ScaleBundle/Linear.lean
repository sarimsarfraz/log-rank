module

public import LogRank.ScaleBundle.Direct

/-!
# Linear observations for the original first input in the Hilbert case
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

lemma hilbert_value (hl : Hilbert N Y) (x : G → ℝ) : gaugeValue Y x = vnorm x := by
  refine le_antisymm ?_ (norm_le_value _ _)
  rcases (vnorm_nn x).eq_or_lt with hx|hx
  · rw [vnorm_eq_zero.mp hx.symm,value_zero,vnorm_zero]
  have hh := adm_iff.mp (hl.1 (unitReal x) (unitReal_norm x))
  rwa [unitReal,value_scale,abs_of_pos (inv_pos.mpr hx),inv_mul_le_iff₀ hx,mul_one] at hh

variable [Fintype I]

def firstGauge (C : Matrix (∀ j, W j) (H × G) ℝ) (β : I → G → ℝ) (α : ℝ) :
    Gauge H where
  J := I
  E _ := (∀ j, W j)
  B i := α⁻¹ • insertMap C (β i)

lemma first_adm (hl : Hilbert N Y) (ha : 0 < α) (x : H → ℝ) :
    (firstGauge C β α).adm x ↔ feasible N C β α x := by
  apply and_congr_right
  intro _
  change (∀ i : I, vnorm ((α⁻¹ • insertMap C (β i)) *ᵥ x) ≤ 1) ↔ _
  refine forall_congr' fun i => ?_
  rw [smul_mulVec,insert_mul,vnorm_scale,abs_of_pos (inv_pos.mpr ha),
    inv_mul_le_iff₀ ha,mul_one,Pass,hl.2]

lemma first_bound (hs : 0 < (s:ℝ)) (ha : 0 < α) (hr : 0 ≤ R)
    (ha' : (s:ℝ)*R/α ≤ L) (hc : Bound C R) (hb : ∀ i, Y.adm (β i)) :
    ∀ i, Bound ((firstGauge C β α).B i) L := by
  intro (i : I)
  change Bound (α⁻¹ • insertMap C (β i)) L
  refine Bound.mono ((insert_bound hr hc (hb i).1).scale _) ?_
  rw [abs_of_pos (inv_pos.mpr ha),inv_mul_eq_div]
  exact (div_le_div_of_nonneg_right (le_mul_of_one_le_left hr (card_pos_one hs)) ha.le).trans ha'

lemma hilbert_bound (hl : Hilbert N Y) (ha : 0 < α) (hq : 0 < Q) (hh : 0 < h)
    (hc : ceiling N Y C β α w h) {x : Space s H → ℝ} {z : Space s G → ℝ}
    (hz : vnorm z ≤ 1) (hx : (gauge s (firstGauge C β α)).adm x) :
    |prodVec z x ⬝ᵥ target (exchange (collect s C Q)) w (Q/h)| ≤ 1 := by
  let Y' := firstGauge C β α
  have h₁ : (∑ l, gaugeValue Y (part z l)^2) ≤ 1 := by
    simp only [hilbert_value hl]
    exact parts_le hz
  have h₂ : (∑ l, gaugeValue Y' (part x l)^2) ≤ (1:ℝ)^2 := by
    rw [one_pow]
    exact gauge_parts hx
  have hn (l) : feasible N C β α (normalize Y' (part x l)) :=
    (first_adm hl ha _).mp (normalize_adm _ _)
  rw [exchange_target]
  refine (combined hq hh zero_le_one hh.le hc (fun l => value_nn Y' (part x l))
    (fun l => ⟨_,hn l,(normalize_eq _ _).symm⟩) h₂ h₁).trans_eq ?_
  rw [one_mul,div_self hh.ne']

end Bundle
end LogRank.ScaleTransfer.Coord
