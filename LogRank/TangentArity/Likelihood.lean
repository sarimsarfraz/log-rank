module
public import LogRank.TangentStates.Main

/-!
# An entropy bound from two likelihood estimates

The moderate tail controls the part below the log of the input dimension.
A half moment controls the rest without a factor of the auxiliary dimension.
-/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open TangentStates
open scoped Classical Matrix ComplexOrder Kronecker

lemma likelihood_log {x y d M : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hd : 1 ≤ d) (hm : 1 ≤ M) :
    log x - log y ≤ 2*log M + (if M^2*y < x then log d else 0) +
      2/√d * √(x/y) := by
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have hm' : 0 < M := zero_lt_one.trans_le hm
  rw [← log_div hx.ne' hy.ne']
  split
  · have h := log_le_sub_one_of_pos (show 0 < √(x/y)/√d by positivity)
    rw [log_div (by positivity) (by positivity),log_sqrt (by positivity),log_sqrt hd'.le] at h
    rw [div_mul_eq_mul_div,mul_div_assoc]
    linarith only [log_nonneg hm,h]
  · next h =>
    have ht := log_le_log (show 0 < x/y by positivity)
      ((div_le_iff₀ hy).mpr (le_of_not_gt h))
    rw [log_pow, Nat.cast_ofNat] at ht
    rw [add_zero]
    exact ht.trans (le_add_of_nonneg_right (by positivity))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R Z : State ι}

lemma weight_eq (i j : ι) : DPI.weight R Z i j = R.eigen i * (overlap R Z i j)^2 := by
  rw [DPI.weight, DPI.overlap, overlap, ← transpose_apply (Z.Uᵀ * R.U) i j,
    transpose_mul,transpose_transpose]

lemma likelihood_rel (hac : R.AC Z) {d M : ℝ} (hd : 1 ≤ d) (hm : 1 ≤ M) :
    R.rel Z ≤ 2*log M + log d * tail R Z (M^2) + 2/√d * halfMoment R Z := by
  rw [State.rel_eq, ← DPI.weighted_log_left R Z, ← DPI.weighted_log_right R Z]
  conv_rhs => lhs; lhs; rw [← mul_one (2*log M),← DPI.weight_sum R Z]
  simp only [tail,halfMoment,mul_sum,← sum_sub_distrib,← sum_add_distrib,← weight_eq]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [← mul_sub]
  by_cases hw : DPI.weight R Z i j = 0
  · simp [hw]
  obtain ⟨hx,hy⟩ := DPI.weight_pos hac hw
  have h := mul_le_mul_of_nonneg_left (likelihood_log hx hy hd hm) (DPI.weight_nn R Z i j)
  split <;> rename_i ht <;> simp [ht] at h <;>
    linarith only [h]

variable {X κ : Type} [Fintype X] [Fintype κ] [DecidableEq κ] {μ : Law X}

lemma II_bound (a : Signal μ ι) (b : Signal μ κ) {M α : ℝ}
    (h : Rare (a.prod b).ensemble.state (a.independent b).ensemble.state M α)
    (hm : 1 ≤ M) :
    a.II b ≤ 2*log M + log (Fintype.card ι : ℝ)*(2*M^(-α)+2/M) + 2 := by
  have hd : (1:ℝ) ≤ Fintype.card ι := by
    exact_mod_cast a.ensemble.state.rank_pos.trans_le (rank_le_card_width _)
  have hd' : 0 < (Fintype.card ι:ℝ) := zero_lt_one.trans_le hd
  rw [← a.rel_eq]
  refine (likelihood_rel (a.ac b) hd hm).trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.tail hm) (log_nonneg hd))) ?_)
  exact (mul_le_mul_of_nonneg_left (halfMoment_le a b) (by positivity :
    0 ≤ 2/√(Fintype.card ι : ℝ))).trans_eq (div_mul_cancel₀ _ (by positivity))

end LogRank.TangentArity

