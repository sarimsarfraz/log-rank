module
public import LogRank.CubePower.Blocks

/-! Entropy telescope on the geometric grid. -/
@[expose] public section
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ τ σ : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype τ] [Fintype σ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] [DecidableEq σ] {μ : Law X}


namespace Signal
variable (a : Signal μ ι) (b : Signal μ κ)

theorem telescope {d J : ℕ} {c : ℝ} (hd : 0 < d)
    (hcard : Fintype.card κ ≤ Fintype.card ι ^ d)
    (hg : ∀ j < J, ((2*d:ℕ)^j:ℝ) * c ≤ a.gain b ((2*d)^j)) :
    (J:ℝ) * c ≤ 5 * log (Fintype.card ι:ℝ) := by
  have h (j : ℕ) (hj : j ≤ J) : a.potential b d ((2*d)^j) ≤
      ((2*d:ℕ)^j:ℝ) * (a.potential b d 1 - j*d*c) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',pow_succ',Nat.cast_succ]
      refine (a.potential_step b d _).trans ?_
      have h₁ := ih (Nat.le_of_succ_le hj)
      have h₂ := mul_le_mul_of_nonneg_left (hg j hj) (Nat.cast_nonneg (α := ℝ) d)
      push_cast
      push_cast at h₁ h₂
      have h₃ := mul_le_mul_of_nonneg_left (sub_le_sub h₁ h₂)
        (show (0:ℝ) ≤ 2*d by positivity)
      linarith
  have h₀ := le_trans (a.potential_nonneg b _ _) (h J le_rfl)
  have h' : 0 ≤ a.potential b d 1 - J*d*c :=
    nonneg_of_mul_nonneg_right h₀ (by positivity)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < d by positivity)
  linarith [a.potential_first b hcard]

end Signal
end LogRank.CubePower
