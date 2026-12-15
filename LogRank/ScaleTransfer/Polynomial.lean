module

public import LogRank.ScaleTransfer.Inserted

/-!
# Polynomial division by a binomial identity

Expand P^(2ℓ) as ((P+D)-D)^(2ℓ). Every term either contains at
least ℓ copies of the observable P+D or at least ℓ errors. We expand
the remaining copies of P+D only in the part left after this split.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {X : Type} [Fintype X] {n k ℓ : ℕ} {U V : ℝ}
  {a P D : X → ℂ}

lemma binomial_bound {K : ℝ}
    (h : ∀ j, j ≤ n → ‖∑ i, a i * D i^j * P i^(n-j)‖ ≤ K) :
    ‖∑ i, a i * (D i + P i)^n‖ ≤ 2^n * K := by
  have he : ∑ i, a i * (D i + P i)^n =
      ∑ j ∈ range (n+1), (∑ i, a i * D i^j * P i^(n-j)) * (n.choose j:ℂ) := by
    simp only [add_pow,mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range (n+1), K * (n.choose j:ℝ) := by
      refine sum_le_sum fun j hj => ?_
      rw [norm_mul,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (h j (by rw [mem_range] at hj; omega)) (by positivity)
    _ = _ := by
      rw [← mul_sum,mul_comm]
      norm_cast
      rw [Nat.sum_range_choose]

lemma div_error_term {K : ℝ}
    (h : ∀ j, j ≤ n → ‖∑ i, a i * D i^(k+j) * P i^(n-j)‖ ≤ K) :
    ‖∑ i, a i * (-D i)^k * (D i + P i)^n‖ ≤ 2^n * K := by
  have he : ∑ i, a i * (-D i)^k * (D i + P i)^n =
      (-1:ℂ)^k * ∑ i, (a i * D i^k) * (D i + P i)^n := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← neg_one_mul (D i),mul_pow]
    ring
  rw [he,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  apply binomial_bound
  intro j hj
  simpa only [pow_add,mul_assoc] using h j hj

lemma div_split (hk : k ≤ 2*ℓ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (herr : ∀ j, ℓ ≤ j → j ≤ 2*ℓ →
      ‖∑ i, a i * D i^j * P i^(2*ℓ-j)‖ ≤ 2^ℓ * decay^j * U)
    (hread : ∀ j, j ≤ ℓ →
      ‖∑ i, a i * (D i + P i)^ℓ * D i^j * P i^(ℓ-j)‖ ≤ 2^ℓ * decay^j * V) :
    ‖∑ i, a i * (-D i)^k * (D i + P i)^(2*ℓ-k)‖ ≤
      2^ℓ * (2^ℓ * decay^ℓ * U) + 2^ℓ * (2^ℓ * V) := by
  have hd := decay_pos
  by_cases h : ℓ ≤ k
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine le_trans (div_error_term (K := 2^ℓ * decay^ℓ * U) ?_)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity))
    intro j hj
    have ht := herr (k+j) (by omega) (by omega)
    rw [show 2*ℓ-(k+j) = 2*ℓ-k-j by omega] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hd.le decay_le (by omega)) (by positivity)) hU)
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  have he : ∑ i, a i * (-D i)^k * (D i + P i)^(2*ℓ-k) =
      ∑ i, (a i * (D i + P i)^ℓ) * (-D i)^k * (D i + P i)^(ℓ-k) := by
    refine sum_congr rfl fun i _ => ?_
    rw [show 2*ℓ-k = ℓ+(ℓ-k) by omega,pow_add]
    ring
  rw [he]
  refine le_trans (div_error_term (K := 2^ℓ * V) ?_)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity))
  intro j hj
  have ht := hread (k+j) (by omega)
  rw [show ℓ-(k+j) = ℓ-k-j by omega] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (by positivity) (pow_le_one₀ hd.le decay_le)) hV)


theorem divide_power (he : 0 < ℓ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (herr : ∀ j, ℓ ≤ j → j ≤ 2*ℓ →
      ‖∑ i, a i * D i^j * P i^(2*ℓ-j)‖ ≤ 2^ℓ * decay^j * U)
    (hread : ∀ j, j ≤ ℓ →
      ‖∑ i, a i * (D i + P i)^ℓ * D i^j * P i^(ℓ-j)‖ ≤ 2^ℓ * decay^j * V) :
    ‖∑ i, a i * P i^(2*ℓ)‖ ≤ U/16 + 16^ℓ * V := by
  have h := binomial_bound (D := fun i => -D i) (P := fun i => D i + P i)
    (fun k hk => div_split hk hU hV herr hread)
  simp only [neg_add_cancel_left] at h
  refine h.trans ?_
  have hcoeff : (16*decay)^ℓ ≤ 1/16 := by
    have h₁ : 0 ≤ 16*decay := by have := decay_pos; positivity
    exact (pow_le_pow_of_le_one h₁ (by norm_num [decay]) he).trans
      (by norm_num [decay])
  rw [mul_add]
  apply add_le_add
  · calc
      _ = (16*decay)^ℓ * U := by
        rw [mul_pow,pow_mul,show (16:ℝ) = 2^2*2*2 by norm_num,mul_pow,mul_pow]
        ring
      _ ≤ (1/16)*U := mul_le_mul_of_nonneg_right hcoeff hU
      _ = _ := by ring
  exact le_of_eq (by
    rw [pow_mul,show (16:ℝ) = 2^2*2*2 by norm_num,mul_pow,mul_pow]
    ring)

end LogRank.ScaleTransfer.Coord
