module
public import LogRank.ParkMany.Split

/-! A logarithmic boundary term for any number of signals. -/
@[expose] public section
noncomputable section
namespace LogRank.Park.Many
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat Marton LogRank.Dyadic

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] [DecidableEq I]

/-- At most m boundary terms remain after shifting a finite sum by m,
even if the shift exceeds the length of the sum. -/
theorem sum_drop (f : ℕ → ℝ) (m N : ℕ) {B : ℝ} (hn : ∀ i, 0 ≤ f i)
    (hu : ∀ i, f i ≤ B) :
    ∑ i ∈ range N, (f i - f (m+i)) ≤ m*B := by
  have he := sum_range_add f m N
  rw [Nat.add_comm m N,sum_range_add] at he
  have h₁ := sum_le_sum (s := range m) fun i _ => hu i
  have h₂ : 0 ≤ ∑ i ∈ range m, f (N+i) := sum_nonneg fun i _ => hn _
  rw [sum_const,card_range,nsmul_eq_mul] at h₁
  rw [sum_sub_distrib]
  linarith

def objective (w : Law G) (N : ℕ) (μ : Law (I → G)) (h : G) :=
  μ.H + price w N h - μ.E (fun t => ∑ j, price w N (t j))

def costs (μ : Law (I → G)) (Y : Law G) :=
  ∑ i, Two.loss (coord μ i) (Y.walk (Fintype.card I))

theorem E_prices (w : Law G) (N : ℕ) (μ : Law (I → G)) :
    μ.E (fun t => ∑ j, price w N (t j)) =
      (∑ i ∈ range N, μ.E (fun t => ∑ j, D (w.walk (2^i)) (t j))) / (N:ℝ) := by
  rw [E_sum]
  simp only [E_sum,price,div_eq_mul_inv,E_mul_right,E_sum_finset,← sum_mul]
  rw [sum_comm]

variable {μ : Law (I → G)} {h : G} {w : Law G} {N : ℕ}

theorem Fixed.scale [Nonempty I] (hm : Fixed μ h) (hb : ∀ a : G, a+a=0)
    (hw : ∀ a, 0 < w a) (i m : ℕ) (hmul : Fintype.card I ≤ 2^m) :
    μ.H - μ.E (fun t => ∑ j, D (w.walk (2^i)) (t j)) ≤
      costs μ (w.walk (2^i)) - D (w.walk (2^(m+i))) h := by
  have h₁ := hm.info (dyadic_pos hw i)
  have h₂ := hm.residual_le hb (w.walk (2^i))
  have h₃ := D_walk_anti hw (t := Fintype.card I * 2^i) (u := 2^(m+i))
    (Nat.mul_pos Fintype.card_pos (Nat.pow_pos (by decide))) (by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ hmul) h
  rw [walk_walk] at h₁
  unfold costs
  linarith

/-- Project the joint noisy output onto its total before telescoping.
Only the dyadic shift corresponding to the arity is charged. -/
theorem Fixed.telescope [Nonempty I] (hm : Fixed μ h) (hb : ∀ a : G, a+a=0)
    (hw : ∀ a, 0 < w a) (hn : 1 ≤ N) :
    objective w N μ h ≤
      (Nat.clog 2 (Fintype.card I):ℝ)*D w h/N +
        (∑ i ∈ range N, costs μ (w.walk (2^i))) / (N:ℝ) := by
  let m := Nat.clog 2 (Fintype.card I)
  let d := fun i : ℕ => D (w.walk (2^i)) h
  have hh := sum_drop d m N (fun i => D_nonneg (dyadic_pos hw i) _)
    (fun i => D_walk_le hw (Nat.pow_pos (by decide)) h)
  have hs := sum_le_sum (s := range N) fun i _ =>
    hm.scale hb hw i m (Nat.le_pow_clog (by decide) _)
  rw [sum_sub_distrib] at hh
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hs
  have ht : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  rw [objective,E_prices,price]
  field_simp
  unfold d m at *
  linarith

end LogRank.Park.Many
