module
public import LogRank.ScaleNuclear.Basic

/-! A scalar estimate for odd differences across two spectral frames. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleSigns
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
  {A B H : Mat I} {r c D : ℝ} {n p : ℕ}

lemma mixed_pow (x y : ℝ) {i n : ℕ} (hi : i ≤ n) (hn : Even n) :
    x^i * y^(n-i) ≤ x^n + y^n := by
  apply (le_abs_self _).trans
  rw [abs_mul,abs_pow,abs_pow]
  rcases le_total |x| |y| with h|h
  · apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h i)
      (pow_nonneg (abs_nonneg _) _)).trans
    rw [← pow_add,Nat.add_sub_of_le hi,hn.pow_abs]
    exact le_add_of_nonneg_left (hn.pow_nonneg x)
  · apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h (n-i))
      (pow_nonneg (abs_nonneg _) _)).trans
    rw [← pow_add,Nat.add_sub_of_le hi,hn.pow_abs]
    exact le_add_of_nonneg_right (hn.pow_nonneg y)

lemma geometric_bound (x y : ℝ) (hn : Even n) :
    ∑ i ∈ range (n+1), x^i * y^((n+1)-1-i) ≤ (n+1:ℝ) * (x^n + y^n) := by
  have h := sum_le_sum (s := range (n+1)) fun i hi =>
    mixed_pow x y (Nat.le_of_lt_succ (mem_range.mp hi)) hn
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,Nat.add_sub_cancel] using h

theorem odd_test {x y u w : ℝ} (hn : Even n) (hr : r^2 = 1)
    (h : (x-y)*u = 2*r*w) :
    r * (w * ((x^(n+1)-y^(n+1))*u)) ≤
      2*(n+1:ℝ) * (w*(x^n*w) + w*(w*y^n)) := by
  rw [← geom_sum₂_mul, mul_assoc _ (x-y),h]
  have hh := mul_le_mul_of_nonneg_left (geometric_bound x y hn) (sq_nonneg w)
  have he : ∀ s : ℝ, r*(w*(s*(2*r*w))) = 2*(w^2*s) := by
    intro s
    calc
      _ = r^2 * (2*(w^2*s)) := by ring
      _ = _ := by rw [hr,one_mul]
  rw [he]
  linarith only [hh]

end LogRank.ScaleSigns
