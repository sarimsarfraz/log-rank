module
public import LogRank.ScalePass.Price

/-! A single polynomial in the original maximum grade bounds all fixed parameters. -/
@[expose] public section
noncomputable section
namespace LogRank.ScalePass
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers

variable {s : Stage} {A U W δ a b x y u v : ℝ} {n m i j k p q : ℕ}

lemma cap_bound (n : ℕ) : (cap (4*n):ℝ) ≤ (2+n:ℝ)^64 := by
  unfold cap arity
  push_cast
  have hh : 2 ≤ (2+n:ℝ) := le_add_of_nonneg_right (by positivity)
  have hr : 4*(n:ℝ)+100*(4*n+4*n)^2+2 ≤ 10000*(2+n:ℝ)^2 := by
    linarith only [Nat.cast_nonneg (α := ℝ) n,sq_nonneg (n:ℝ)]
  calc
    _ ≤ 100*(10000*(2+n:ℝ)^2)^3 := by gcongr
    _ = (100*10000^3)*(2+n:ℝ)^6 := by ring
    _ ≤ (2+n:ℝ)^58*(2+n:ℝ)^6 := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (by norm_num : (100:ℝ)*10000^3 ≤ 2^58).trans
        (pow_le_pow_left₀ zero_le_two hh 58)
    _ = _ := (pow_add _ 58 6).symm

lemma gap_bound (n : ℕ) : 1/gap (4*n) ≤ (2+n:ℝ)^64 := by
  have hh : 2 ≤ (2+n:ℝ) := le_add_of_nonneg_right (by positivity)
  unfold gap base
  rw [one_div,inv_div]
  push_cast
  calc
    _ ≤ 40000*(2+n:ℝ) := by linarith
    _ ≤ (2+n:ℝ)^63*(2+n:ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (by norm_num : (40000:ℝ) ≤ 2^63).trans (pow_le_pow_left₀ zero_le_two hh 63)
    _ = _ := (pow_succ _ 63).symm

lemma polynomial (α C : ℝ) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ n : ℕ,
      10000 ≤ (2+n:ℝ)^d ∧ (cap (4*n):ℝ) ≤ (2+n:ℝ)^d ∧
      1/gap (4*n) ≤ (2+n:ℝ)^d ∧ 1/α ≤ (2+n:ℝ)^d ∧ C ≤ (2+n:ℝ)^d := by
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (max (1/α) C) (show (1:ℝ) < 2 by norm_num)
  refine ⟨64+i,by omega,?_⟩
  intro n
  have ht : 2 ≤ (2+n:ℝ) := le_add_of_nonneg_right (by positivity)
  have hu : 1 ≤ (2+n:ℝ) := by linarith only [ht]
  have h₁ := pow_le_pow_right₀ hu (show 64 ≤ 64+i by omega)
  have h₂ := (pow_le_pow_left₀ zero_le_two ht i).trans
    (pow_le_pow_right₀ hu (show i ≤ 64+i by omega))
  have hh := max_le_iff.mp (hi.le.trans h₂)
  exact ⟨(le_trans (by norm_num : (10000:ℝ) ≤ 2^64)
    (pow_le_pow_left₀ zero_le_two ht 64)).trans h₁,(cap_bound n).trans h₁,
    (gap_bound n).trans h₁,hh⟩

end LogRank.ScalePass
