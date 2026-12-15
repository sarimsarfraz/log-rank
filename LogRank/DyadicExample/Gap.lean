module
public import LogRank.DyadicExample.Plane

/-! A fixed full-support law producing a superadditive price at every scale count. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic.Example
open Entropy Entropy.Law Finset Real
open scoped Classical
open Park

/-- Positive masses in the ratio 9 : 4 : 4 : 1. -/
def raw (a : Plane) : ℝ := if a = 0 then 9/18 else if a = t then 1/18 else 4/18

lemma raw_pos (a : Plane) : 0 < raw a := by
  unfold raw
  split_ifs <;> norm_num

def law : Law Plane where
  mass := raw
  nn a := (raw_pos a).le
  total := by
    rw [sum_plane]
    norm_num [raw,x,y,t,Prod.ext_iff]

lemma positive : ∀ z, 0 < law z := raw_pos

lemma shaped : Shape law := by
  change raw x + raw y < raw 0 + raw t ∧ raw 0 * raw t < raw x * raw y
  norm_num [raw,x,y,t,Prod.ext_iff]

lemma shaped_walk (i : ℕ) : Shape (law.walk (2^i)) := by
  induction i with
  | zero => rw [pow_zero,walk_one]; exact shaped
  | succ n ih => rw [walk_double]; exact convShape ih

lemma gap (w : Law Plane) (hp : ∀ a, 0 < w a) (hs : Shape w) :
    D w x + D w y < D w t := by
  have hl := log_lt_log (mul_pos (hp 0) (hp t)) hs.2
  rw [log_mul (hp 0).ne' (hp t).ne',log_mul (hp x).ne' (hp y).ne'] at hl
  have hh := mul_pos (sub_pos.mpr hs.1) (sub_pos.mpr hl)
  simp only [D_eq,E_plane,zero_add,binary,xt,yt,tx,ty,xy,yx]
  linarith only [hh]

lemma price_gap {N : ℕ} (hn : 1 ≤ N) :
    price law N x + price law N y < price law N t := by
  unfold price
  rw [← add_div,← sum_add_distrib]
  have h : (range N).Nonempty := ⟨0,mem_range.mpr hn⟩
  exact div_lt_div_of_pos_right
    (sum_lt_sum_of_nonempty h (fun i _ => gap _ (dyadic_pos positive i) (shaped_walk i)))
    (Nat.cast_pos.mpr hn)

theorem above_one {N : ℕ} (hn : 1 ≤ N) : 1 < k law N x y := by
  rw [k,xy,one_lt_exp_iff]
  linarith only [price_gap hn]

end LogRank.Dyadic.Example
