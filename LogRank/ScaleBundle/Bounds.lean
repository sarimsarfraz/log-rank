module

public import LogRank.ScaleBundle.Pairing

/-!
# Extending pointwise caps to sums of block pairings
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

lemma aggregate {A B f : Fin s → ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hA : (∑ l, A l ^ 2) ≤ b^2) (hB : (∑ l, B l ^ 2) ≤ 1)
    (hf : ∀ l, |f l| ≤ A l * B l * t) : |∑ l, f l| ≤ b*t := by
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => hf l)).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right (le_of_sq_le_sq ?_ hb) ht
  exact (sum_mul_sq_le_sq_mul_sq _ A B).trans
    ((mul_le_mul hA hB (by positivity) (sq_nonneg _)).trans_eq (mul_one _))

lemma term_bound {x : H → ℝ} {z : G → ℝ} {a : ℝ}
    (hc : ceiling N Y C β α w t) (ha : 0 ≤ a)
    (hx : ∃ x', feasible N C β α x' ∧ x = a • x') :
    |evalPair C w x z| ≤ a * gaugeValue Y z * t := by
  obtain ⟨x',hx',rfl⟩ := hx
  have he : evalPair C w (a • x') z =
      a * gaugeValue Y z * evalPair C w x' (normalize Y z) := by
    rw [← eval_scale,normalize_eq]
  rw [he,abs_mul,abs_of_nonneg (mul_nonneg ha (value_nn _ _))]
  exact mul_le_mul_of_nonneg_left (hc x' _ hx' (normalize_adm _ _))
    (mul_nonneg ha (value_nn _ _))

lemma combined {x : Space s H → ℝ} {z : Space s G → ℝ} {a : Fin s → ℝ}
    (hq : 0 < Q) (hh : 0 < h) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hc : ceiling N Y C β α w t) (ha : ∀ l, 0 ≤ a l)
    (hx : ∀ l, ∃ x', feasible N C β α x' ∧ part x l = a l • x')
    (hA : (∑ l, a l ^ 2) ≤ b^2) (hz : (∑ l, gaugeValue Y (part z l) ^ 2) ≤ 1) :
    |prodVec x z ⬝ᵥ target (collect s C Q) w (Q/h)| ≤ b*t/h := by
  rw [collect_target hq,abs_div,abs_of_pos hh]
  exact div_le_div_of_nonneg_right (aggregate hb ht hA hz
    (fun l => term_bound hc (ha l) (hx l))) hh.le

lemma fixed_cap (hs : 0 < (s:ℝ)) (hq : 0 < Q) (hh : 0 < h)
    (hc : ceiling N Y C β α w h) (hp : ∀ l, feasible N C β α (p l)) :
    ∀ z, (gauge s Y).adm z →
      |prodVec (pad p) z ⬝ᵥ target (collect s C Q) w (Q/h)| ≤ 1 := by
  intro z hz
  have hs' : (∑ _l : Fin s, interval s ^ 2) ≤ (1:ℝ)^2 := by
    rw [interval_norm hs,one_pow]
  exact (combined hq hh zero_le_one hh.le hc (fun _ => (interval_pos hs).le)
    (fun l => ⟨p l,hp l,part_pad p l⟩) hs' (gauge_parts hz)).trans_eq
    (by rw [one_mul,div_self hh.ne'])

lemma max_bound {x : Space s H → ℝ} (hs : 0 < (s:ℝ)) (hx : vnorm x ≤ 1) :
    (∑ l, max (vnorm (part x l)) (interval s) ^ 2) ≤ (2:ℝ)^2 := by
  have hh (l : Fin s) :
      max (vnorm (part x l)) (interval s) ^ 2 ≤ vnorm (part x l)^2 + interval s^2 := by
    rcases max_choice (vnorm (part x l)) (interval s) with he|he <;>
      rw [he] <;> linarith only [sq_nonneg (vnorm (part x l)),sq_nonneg (interval s)]
  refine (sum_le_sum fun l _ => hh l).trans ?_
  rw [sum_add_distrib,interval_norm hs]
  linarith only [parts_le hx]

end Bundle
end LogRank.ScaleTransfer.Coord
