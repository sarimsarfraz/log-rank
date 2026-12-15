module
public import LogRank.TangentCoarse.Flat

/-!
# Common scale for negligible errors and likelihood costs
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

/-- The discarded fraction is allowed to be much larger than the change
of any single scalar mean. -/
def tiny (K σ : ℝ) := K^(-σ/10^5)

structure Slack (K σ : ℝ) : Prop where
  two : 2 ≤ K
  pos : 0 < σ
  le : σ ≤ 1/10^4
  gap : 10^15/σ ≤ log K

namespace Slack

variable {K σ a b c : ℝ} {m n : ℕ} (q : Slack K σ)
include q

lemma k1 : 1 ≤ K := by linarith [q.two]
lemma k0 : 0 < K := zero_lt_one.trans_le q.k1
lemma log_small : 10^6/σ ≤ log K :=
  (div_le_div_of_nonneg_right (by norm_num) q.pos.le).trans q.gap

lemma log_linear (ha : σ ≤ a) : 192/a ≤ log K :=
  (div_le_div_of_nonneg_left (by norm_num) q.pos ha).trans
    ((div_le_div_of_nonneg_right (by norm_num) q.pos.le).trans q.log_small)

lemma lpos : 0 < tiny K σ := rpow_pos_of_pos q.k0 _

lemma lle : tiny K σ ≤ 1/10^6 := by
  rw [tiny,neg_div,rpow_neg q.k0.le,← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  rw [rpow_def_of_pos q.k0]
  exact le_trans (by linarith only [(div_le_iff₀ q.pos).mp q.gap]) (add_one_le_exp _)

lemma lone : tiny K σ ≤ 1 := q.lle.trans (by norm_num)

lemma lpow (h : n ≤ m) : tiny K σ ^ m ≤ tiny K σ ^ n :=
  pow_le_pow_of_le_one q.lpos.le q.lone h

lemma lpow_one (n : ℕ) : tiny K σ ^ n ≤ 1 :=
  pow_le_one₀ q.lpos.le q.lone

lemma absorb (h : c ≤ 10^6) (h' : n < m) : c*tiny K σ^m ≤ tiny K σ^n := by
  rcases le_total c 0 with hc|hc
  · exact (mul_nonpos_of_nonpos_of_nonneg hc (pow_nonneg q.lpos.le _)).trans
      (pow_nonneg q.lpos.le _)
  have hl : c*tiny K σ ≤ 1 := (mul_le_mul h q.lle q.lpos.le (by norm_num)).trans
    (by norm_num)
  calc
    _ ≤ c*tiny K σ^(n+1) := mul_le_mul_of_nonneg_left (q.lpow h') hc
    _ = (c*tiny K σ)*tiny K σ^n := by rw [pow_succ']; ring
    _ ≤ _ := mul_le_of_le_one_left (pow_nonneg q.lpos.le _) hl

lemma cover (h : c ≤ -σ/1000) : K^c ≤ tiny K σ^100 := by
  rw [tiny,← rpow_mul_natCast q.k0.le]
  exact rpow_le_rpow_of_exponent_le q.k1 (by push_cast; linarith only [h])

lemma cost (h : b*tiny K σ ≤ 1) : b*K^a ≤ K^(a+σ) := by
  rw [rpow_add q.k0,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg q.k0.le _)
  rw [tiny,neg_div,rpow_neg q.k0.le,← div_eq_mul_inv,div_le_one (rpow_pos_of_pos q.k0 _)] at h
  exact h.trans (rpow_le_rpow_of_exponent_le q.k1 (by linarith only [q.pos]))

lemma pay (h : b*tiny K σ ≤ 1) (hc : a+σ ≤ c) : b*K^a ≤ K^c :=
  (q.cost h).trans (rpow_le_rpow_of_exponent_le q.k1 hc)

lemma stable_loss : 2*K^(-σ/3) ≤ tiny K σ ^ 50 :=
  (mul_le_mul_of_nonneg_left (q.cover (by linarith only [q.pos])) (by norm_num)).trans
    (q.absorb (by norm_num) (by decide))

lemma external_loss : K^(-rate/10^5) ≤ tiny K σ := by
  exact rpow_le_rpow_of_exponent_le q.k1 (by unfold rate; linarith only [q.le])

variable {X V : Type} [Fintype X] [Fintype V] {μ ν : Law X} {v : X → V → ℝ}

lemma stable (ha : σ ≤ a) (ha' : a ≤ 1) (hv : Bdd μ v 1) (hc : Scalar μ K a v)
    (h : Shift μ ν (K^(a-σ))) :
    nuclear (second ν v - second μ v) ≤ tiny K σ^50 :=
  (nuclear_change q.two q.pos ha ha' q.log_small hc hv h).trans q.stable_loss

lemma shift_one (ha : σ ≤ a) (h : Shift μ ν 1) : Shift μ ν (K^(a-σ)) :=
  h.mono (one_le_rpow q.k1 (sub_nonneg.mpr ha))

lemma denominator : K^(-σ/20) ≤ tiny K σ :=
  rpow_le_rpow_of_exponent_le q.k1 (by linarith only [q.pos])

end Slack
end LogRank.TangentCoarse

