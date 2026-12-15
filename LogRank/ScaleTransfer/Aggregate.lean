module

public import LogRank.ScaleTransfer.Layers

/-!
# A bounded potential across every level

The penalty is added back to each logarithm so that every term is
nonnegative. One violated level pays for a complete update.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {K D R e τ F d : ℝ} {S J u q n : ℕ}
variable {H G P X : Type} [Fintype H] [Fintype G] [Fintype P] [Fintype X]
  {W : P → Type} [∀ i, Fintype (W i)]
  {N : Gauge (∀ i, W i)} {Y : Gauge G} {C : Matrix (∀ i, W i) (H × G) ℝ}
  {l l' : Family G} {Z : H × G → ℝ} {w : ∀ i, W i → ℝ}

namespace Regime

variable (r : Regime K D R e τ F d S J u q n)

def atLevel (N : Gauge (∀ i, W i)) (Y : Gauge G)
    (C : Matrix (∀ i, W i) (H × G) ℝ) (l : Family G)
    (c : Cover Z τ S) (j : ℕ) :=
  (c.weights N Y C l (rewardWeight S) (pricePenalty S) (r.alpha_pos j).le).potential +
    pricePenalty S

def aggregate (N : Gauge (∀ i, W i)) (Y : Gauge G)
    (C : Matrix (∀ i, W i) (H × G) ℝ) (l : Family G)
    (c : Cover Z τ S) :=
  ∑ j : Fin (J+1), r.atLevel N Y C l c j

lemma aggregate_nn (N : Gauge (∀ i, W i)) (Y : Gauge G)
    (C : Matrix (∀ i, W i) (H × G) ℝ) (l : Family G)
    (c : Cover Z τ S) : 0 ≤ r.aggregate N Y C l c := by
  refine sum_nonneg fun j _ => ?_
  exact neg_le_iff_add_nonneg.mp (c.potential_lower N Y C l r.reward_pos.le
    r.penalty_pos.le (r.alpha_pos j).le)

lemma aggregate_upper (N : Gauge (∀ i, W i)) (Y : Gauge G)
    (C : Matrix (∀ i, W i) (H × G) ℝ) (l : Family G)
    (c : Cover Z τ S) (hz : vnorm Z ≤ R) :
    r.aggregate N Y C l c ≤ (S:ℝ)^110 := by
  let L := rewardWeight S*R + centerCost S + pricePenalty S
  have hh : r.aggregate N Y C l c ≤ ∑ _ : Fin (J+1), L :=
    sum_le_sum fun j _ => add_le_add_left
      (c.potential_upper N Y C l hz r.reward_pos.le r.penalty_pos.le (r.alpha_pos j).le) _
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hh
  have hJ := Fits.small r.two (Nat.cast_nonneg (α := ℝ) J) r.layers
  have hR := Fits.small r.two r.radius.le r.op_le
  have hs := Fits.self r.two
  have hL := ((((hs.pow 100).mul hR).add ((hs.pow 8).pow 10)).add (hs.pow 6))
  exact hh.trans (((hJ.add (Fits.one r.two)).mul hL).upper (by decide))

lemma atLevel_mono (N : Gauge (∀ i, W i)) (Y : Gauge G)
    (C : Matrix (∀ i, W i) (H × G) ℝ)
    (c : Cover Z τ S) (hl : l ⊆ l') (j : ℕ) :
    r.atLevel N Y C l' c j ≤ r.atLevel N Y C l c j :=
  add_le_add_left (c.potential_mono N Y C _ hl r.penalty_pos.le (r.alpha_pos j).le) _

lemma aggregate_drop (c : Cover Z τ S) (hl : l ⊆ l') (j : Fin (J+1))
    (h : r.atLevel N Y C l' c j + mesh S ≤ r.atLevel N Y C l c j) :
    r.aggregate N Y C l' c + mesh S ≤ r.aggregate N Y C l c := by
  have hh := sum_le_sum (s := univ.erase j) fun i _ => r.atLevel_mono N Y C c hl i
  unfold aggregate
  rw [← sum_erase_add _ _ (mem_univ j),← sum_erase_add _ (fun i : Fin (J+1) =>
    r.atLevel N Y C l c i) (mem_univ j),add_assoc]
  exact add_le_add hh h

lemma enough_rounds (r : Regime K D R e τ F d S J u q n) :
    (S:ℝ)^110 < (rounds S:ℝ)*mesh S := by
  rw [rounds,Nat.cast_pow,mesh,mul_one_div,lt_div_iff₀ (pow_pos r.positive _),← pow_add]
  exact pow_lt_pow_right₀ (by linarith only [r.two]) (by decide)

lemma enough_drop (r : Regime K D R e τ F d S J u q n) : mesh S ≤ d^2/R^2/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),le_div_iff₀ (sq_pos_of_pos r.radius),
    mul_comm (mesh S)]
  exact r.mesh_error

end Regime

end LogRank.ScaleTransfer.Coord
