module
public import LogRank.ParkMany.Rate
public import LogRank.DyadicNoise.Main

/-! Quantitative fiber estimates for up to L input labels. -/
@[expose] public section
noncomputable section
namespace LogRank.Park.Many
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat Marton LogRank.Dyadic

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] [DecidableEq I]

variable {w p : Law G} {N T : ℕ} {L : ℝ}

theorem bound (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (hr : Regular p w N T L) (hb : ∀ a : G, a+a=0) (hw : ∀ a, 0 < w a)
    (hn : 1 ≤ N) (hL : 1000 ≤ L) (htop : (topTime N : ℝ) ≤ L)
    (ht : L^16 ≤ (T:ℝ)) (hq : (w.walk (topTime N)).H ≤ L^12)
    (he : ((w.walk (topTime N)).walk T).H ≤ L^29)
    (hu : (Fintype.card I:ℝ) ≤ L) (h : G) :
    mass w N I h ≤ exp (10*(Fintype.card I:ℝ)^3/L^4 +
        ((Nat.clog 2 (Fintype.card I):ℝ)+1)*D w h/N) := by
  have hp : 0 < L := by linarith
  have hn' : (N:ℝ) ≤ L := (show (N:ℝ) ≤ topTime N by exact_mod_cast le_topTime N).trans htop
  have hl := from_regular hr hb hL Fintype.card_pos hu ht he
  exact (full I hb hw hn (by positivity : 0 ≤ 5/L^11)
    (by positivity : 0 ≤ 5*(Fintype.card I:ℝ)/L^16) hl h).trans (exp_le_exp.mpr
      (rate_bound hL Fintype.card_pos hu hn hn' (D_nonneg hw h) (price_le hw N h) hq))

theorem exp_error (hL : 1000 ≤ L) {n : ℕ} (hu : (n:ℝ) ≤ L) :
    exp (10*(n:ℝ)^3/L^4) ≤ 1 + 20*(n:ℝ)^3/L^4 := by
  have hp : 0 < L := by linarith
  have h₀ : 10*(n:ℝ)^3/L^4 ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    calc
      _ = (n:ℝ)^3*(10*2) := by ring
      _ ≤ L^3*L := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 3)
        (by linarith) (by norm_num) (by positivity)
      _ = _ := (pow_succ _ 3).symm
  have hh : 0 < 1 - 10*(n:ℝ)^3/L^4 := by linarith
  refine (exp_bound_div_one_sub_of_interval (by positivity) (by linarith only [h₀])).trans ?_
  rw [div_le_iff₀ hh,show 20*(n:ℝ)^3/L^4 = 2*(10*(n:ℝ)^3/L^4) by ring]
  linarith only [mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ 10*(n:ℝ)^3/L^4)]

omit [DecidableEq I] in
theorem zero_weight (w : Law G) (N : ℕ) (x : I → G) :
    weight w N 0 x = ∏ j, exp (-price w N (x j)) := by
  rw [weight,price_zero,zero_sub,← Real.exp_sum,sum_neg_distrib]

theorem off_zero [Nonempty I] (hr : Regular p w N T L)
    (hb : ∀ a : G, a+a=0) (hw : ∀ a, 0 < w a) (hn : 1 ≤ N)
    (hL : 1000 ≤ L) (htop : (topTime N : ℝ) ≤ L)
    (ht : L^16 ≤ (T:ℝ)) (hq : (w.walk (topTime N)).H ≤ L^12)
    (he : ((w.walk (topTime N)).walk T).H ≤ L^29)
    (hu : (Fintype.card I:ℝ) ≤ L) :
    (∑ x ∈ (fiber I (0:G)).erase 0, ∏ j, exp (-price w N (x j))) ≤
      20*(Fintype.card I:ℝ)^3/L^4 := by
  have h := bound I hr hb hw hn hL htop ht hq he hu 0
  rw [D_zero,mul_zero,zero_div,add_zero] at h
  have h₁ := h.trans (exp_error hL hu)
  have hz : (0:I → G) ∈ fiber I 0 := by simp [fiber]
  simp_rw [← zero_weight]
  rw [sum_erase_eq_sub hz]
  have h₂ : weight w N 0 (0:I → G) = 1 := by simp [weight]
  rw [h₂]
  unfold mass at h₁
  linarith only [h₁]

end LogRank.Park.Many
