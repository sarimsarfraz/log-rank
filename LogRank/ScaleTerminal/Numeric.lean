module
public import LogRank.ScaleTerminal.Spectral
public import LogRank.ScaleTerminal.Substitution

/-! Numerical consequences of the pass certificate at the last grade. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleTerminal
open ScaleModel Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleFock
open scoped Classical Matrix Kronecker


namespace Numeric
variable (b : Pass)

lemma mid_min : 10 ≤ b.mid := by
  unfold Pass.mid halfSize
  have := b.hn
  omega

lemma mid_max : b.mid ≤ b.n := by
  unfold Pass.mid halfSize
  have := b.hn
  omega

lemma width : 1 ≤ b.W := le_trans (by norm_num) b.hw

lemma tpos : 0 < b.s.T := zero_lt_one.trans_le b.s.ht

lemma low : 1 ≤ b.low := one_le_mul_of_one_le_of_one_le b.depth.hW (one_le_pow₀ b.s.ht)

lemma raw : 1 ≤ b.raw := one_le_mul_of_one_le_of_one_le b.depth.hP (one_le_pow₀ b.depth.hS)

lemma count : 1 ≤ b.count := by
  unfold Pass.count
  exact one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) b.mid])

lemma cover : b.count*b.raw ≤ b.total := by
  have h₁ : 1 ≤ 10*b.W := by linarith only [b.hw]
  rw [Pass.total,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (show b.raw ≤ b.raw+1 by linarith)
    (zero_le_one.trans (count b))).trans (le_mul_of_one_le_left
      (mul_nonneg (zero_le_one.trans (count b)) (by linarith only [raw b])) h₁)

lemma total : 1 ≤ b.total :=
  (one_le_mul_of_one_le_of_one_le (count b) (raw b)).trans (cover b)

lemma total_raw : b.raw ≤ b.total :=
  (le_mul_of_one_le_left (zero_le_one.trans (raw b)) (count b)).trans (cover b)

lemma trim_nn {ζ : ℝ} (hζ : 0 ≤ ζ) : 0 ≤ b.trimError ζ := by
  have := total b
  unfold Pass.trimError
  positivity

lemma choices {I : Type} [Fintype I] [DecidableEq I] (hI : Fintype.card I ≤ b.p+1) :
    (Fintype.card (I → Bin b.mid):ℝ) ≤ b.count := by
  rw [Fintype.card_fun,Nat.cast_pow,Pass.count]
  refine (pow_le_pow_left₀ (by positivity) ?_ _).trans
    (pow_le_pow_right₀ (by linarith only [Nat.cast_nonneg (α := ℝ) b.mid]) hI)
  exact_mod_cast Bin.card b.mid

variable {b} {ε ζ : ℝ} (h : b.Tail ζ ε)
include h

lemma scale : 1 ≤ b.scale := by
  have := b.s.hc
  have := b.s.hd
  have := h.rate
  exact Real.one_le_exp_iff.mpr (by positivity)

lemma low_dim : b.low ≤ b.s.K^b.s.D := by
  refine le_trans ?_ h.dimension
  simpa only [pow_one] using pow_le_pow_right₀ (low b) (Nat.succ_pos b.p)

lemma product_dim {I : Type} [Fintype I] [DecidableEq I] {U : I → Type}
    [∀ i, Fintype (U i)] (hu : ∀ i, (Fintype.card (U i):ℝ) ≤ b.low)
    (hI : Fintype.card I ≤ b.p+1) :
    (Fintype.card (∀ i, U i):ℝ) ≤ b.s.K^b.s.D :=
  (pi_card hu).trans ((pow_le_pow_right₀ (low b) hI).trans h.dimension)

lemma multi_size {I : Type} [Fintype I] (hI : Fintype.card I ≤ b.p+1) :
    (2+b.s.D+Fintype.card I+1/b.rankRate+log (2/ε))^b.s.L ≤ log b.s.K := by
  have := b.s.hd
  have := h.rate
  have he := h.hε
  have hl := Real.log_nonneg ((one_le_div he).mpr (by linarith only [h.hε'] : ε ≤ 2))
  refine le_trans ?_ h.multi
  exact pow_le_pow_left₀ (by positivity)
    (add_le_add_left (add_le_add_left (add_le_add_right (by exact_mod_cast hI) _) _) _) _

end Numeric
end LogRank.ScaleTerminal
