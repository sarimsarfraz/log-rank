module
public import LogRank.TangentChoice.Height

/-! A single schedule works for every index, including the last one. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Real
open TangentStates (exponent)

structure Schedule (I : Type) [Fintype I] (C r k F : ℝ) (n p N L Lr : ℕ) : Prop where
  levels : Levels r F p N
  const : 1 ≤ C
  cap : C ≤ F
  first : F^100 ≤ log (n:ℝ)
  second : (2*F*log (n:ℝ))^(depth L Lr) ≤ log k
  positive : 0 < k
  dim : (k^(1/100000:ℝ))^50 ≤ (Fintype.card I:ℝ)
  logdim : log (Fintype.card I:ℝ) ≤ n
  bound : (Fintype.card I:ℝ) ≤ k^r

namespace Schedule
variable {I : Type} [Fintype I] {C r k F : ℝ} {n p N L Lr : ℕ}
    (h : Schedule I C r k F n p N L Lr)
include h

lemma large : 1000 ≤ log (n:ℝ) := by
  have h₀ : 1 ≤ F := by linarith only [h.levels.large]
  have hF := (le_self_pow₀ h₀ (by decide : (100:ℕ) ≠ 0)).trans h.first
  linarith only [hF,h.levels.large]

lemma two : 2 ≤ k := by
  have ht : 2 ≤ 2*F*log (n:ℝ) := by
    have h₀ := one_le_mul_of_one_le_of_one_le
      (show 1 ≤ F by linarith only [h.levels.large])
      (show 1 ≤ log (n:ℝ) by linarith only [h.large])
    linarith only [h₀]
  have hh : 2 ≤ log k := ht.trans ((le_self_pow₀ (by linarith only [ht])
    (show depth L Lr ≠ 0 by unfold depth; omega)).trans h.second)
  exact hh.trans (log_le_self h.positive.le)

lemma d_one : 1 ≤ (Fintype.card I:ℝ) :=
  (one_le_pow₀ (Real.one_le_rpow (by linarith only [h.two]) (by norm_num))).trans h.dim

lemma index {t : ℕ} (ht : t ≤ N) : ((jump stride ^ t : ℕ):ℝ) ≤ F :=
  (Nat.cast_le.mpr (Nat.pow_le_pow_right (jump_pos stride) ht)).trans h.levels.index

lemma scale {i : ℕ} (hi : 1 ≤ i) : (n:ℝ) ≤ (((100*n)^i:ℕ):ℝ) := by
  have hn : (1:ℝ) ≤ n := by linarith only [h.large,log_le_self (Nat.cast_nonneg (α := ℝ) n)]
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
  exact (show (n:ℝ) ≤ 100*n by linarith only [hn]).trans
    (le_self_pow₀ (by linarith only [hn]) (by omega))

lemma span {t : ℕ} (ht : t ≤ N) :
    Span (((100*n)^(jump stride ^ t):ℕ):ℝ) k F L Lr := by
  have hi := Nat.one_le_pow t _ (jump_pos stride)
  have hy := log_power h.large hi
  have hn : (1000:ℝ) ≤ n := by exact_mod_cast large_nat h.large
  refine ⟨hn.trans (h.scale hi),h.levels.large,h.first.trans hy.1,h.two,?_⟩
  apply le_trans _ h.second
  apply pow_le_pow_left₀ (log_natCast_nonneg _)
  apply hy.2.trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.index ht) (by norm_num))
    (log_natCast_nonneg _)

lemma size {t : ℕ} (ht : t ≤ N) :
    Size I r k (((100*n)^(jump stride ^ t):ℕ):ℝ) := by
  have b := h.span ht
  exact ⟨h.levels.dimension,h.two,by linarith only [b.scale],
    h.logdim.trans (h.scale (Nat.one_le_pow t _ (jump_pos _))),h.bound,b.check h.levels⟩

end Schedule
end LogRank.TangentArity.Cut
