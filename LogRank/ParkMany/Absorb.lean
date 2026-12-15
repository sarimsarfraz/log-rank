module
public import LogRank.ParkMany.Telescope

/-! Removing the marginal entropy cost without any ambient dimension bound. -/
@[expose] public section
noncomputable section
namespace LogRank.Park.Many
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat Marton LogRank.Dyadic

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] [DecidableEq I]

variable {μ : Law (I → G)} {h : G} {w : Law G} {N : ℕ}

theorem prices_lower (μ : Law (I → G)) (hw : ∀ a, 0 < w a) (hn : 1 ≤ N) :
    entropySum μ - Fintype.card I*(w.walk (topTime N)).H ≤
      μ.E (fun t => ∑ j, price w N (t j)) := by
  have he := sum_le_sum (s := univ) fun i _ => price_lower (coord μ i) hw hn
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at he
  rw [E_sum]
  exact he.trans_eq (sum_congr rfl fun i _ => E_push _ _ _)

/-- A fixed total makes every one of the coordinates redundant. Combine
the resulting entropy saving with the price lower bound. -/
theorem Fixed.total_cost (hm : Fixed μ h) (hw : ∀ a, 0 < w a) (hn : 1 ≤ N) :
    entropySum μ + Fintype.card I * objective w N μ h ≤
      Fintype.card I * (price w N h + Fintype.card I * (w.walk (topTime N)).H) := by
  have h₁ := hm.total_le
  have h₂ := mul_le_mul_of_nonneg_left (prices_lower μ hw hn)
    (Nat.cast_nonneg (Fintype.card I) : (0:ℝ) ≤ _)
  unfold objective
  linarith

/-- A uniform affine estimate for individual input laws at the padded
noise lengths used by all the coordinates. -/
def Loss (w : Law G) (N n : ℕ) (ε θ : ℝ) : Prop :=
  ∀ i < N, ∀ X : Law G, Two.loss X ((w.walk (2^i)).walk n) ≤ ε + θ*X.H

variable {ε θ : ℝ}

theorem Loss.average (hl : Loss w N (Fintype.card I) ε θ) (hn : 1 ≤ N)
    (μ : Law (I → G)) :
    (∑ i ∈ range N, costs μ (w.walk (2^i)))/(N:ℝ) ≤
      Fintype.card I * ε + θ * entropySum μ := by
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ hn',mul_comm]
  calc
    _ ≤ ∑ _ ∈ range N, (Fintype.card I*ε + θ*entropySum μ) := by
      refine sum_le_sum fun i hi => ?_
      have h₁ := sum_le_sum (s := univ) fun j _ => hl i (mem_range.mp hi) (coord μ j)
      rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at h₁
      exact h₁
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

/-- The loss term proportional to each marginal entropy is absorbed
using the fixed-sum identity before optimizing over tuple laws. -/
theorem Fixed.absorb [Nonempty I] (hm : Fixed μ h) (hb : ∀ a : G, a+a=0)
    (hw : ∀ a, 0 < w a) (hn : 1 ≤ N) (hθ : 0 ≤ θ)
    (hl : Loss w N (Fintype.card I) ε θ) :
    (1 + θ * Fintype.card I) * objective w N μ h ≤
      (Nat.clog 2 (Fintype.card I):ℝ)*D w h / N + Fintype.card I * ε +
        θ * Fintype.card I * (price w N h + Fintype.card I * (w.walk (topTime N)).H) := by
  have h₁ := hm.telescope hb hw hn
  have h₂ := hl.average hn μ
  have h₃ := mul_le_mul_of_nonneg_left (hm.total_cost hw hn) hθ
  linarith

theorem Fixed.cap [Nonempty I] (hm : Fixed μ h) (hb : ∀ a : G, a+a=0)
    (hw : ∀ a, 0 < w a) (hn : 1 ≤ N) (hε : 0 ≤ ε) (hθ : 0 ≤ θ)
    (hl : Loss w N (Fintype.card I) ε θ) :
    objective w N μ h ≤
      (Nat.clog 2 (Fintype.card I):ℝ)*D w h / N + Fintype.card I * ε +
        θ * Fintype.card I * (price w N h + Fintype.card I * (w.walk (topTime N)).H) := by
  rcases le_total (objective w N μ h) 0 with hu|hu
  · have := D_nonneg hw h
    have := price_nonneg hw N h
    have := (w.walk (topTime N)).H_nonneg
    exact hu.trans (by positivity)
  exact (le_mul_of_one_le_left hu (le_add_of_nonneg_right (by positivity))).trans
    (hm.absorb hb hw hn hθ hl)

end LogRank.Park.Many
