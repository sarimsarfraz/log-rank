module
public import LogRank.ScalePrice.Accuracy

/-! One fixed polynomial dominates the three growth thresholds. -/
@[expose] public section
noncomputable section
namespace LogRank.ScalePrice
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleTransfer ScaleCuts ScaleAssemble

variable {K D R p q ξ τ c A C α B a d κ Q : ℝ} {L Lp Lr Lt : ℕ}

def factor (a C : ℝ) := 40000 + 1/a + 10*C

structure Space (D p q ξ τ a Q B : ℝ) : Prop where
  four : 4 ≤ B
  inv : 1/a ≤ B
  dim : D ≤ B
  count : q ≤ B
  op : log Q ≤ B
  cond : log (2*Q/(τ/2)) ≤ B
  reg : 2+log (2+2)+log (2*D)+1/a ≤ B
  prod : 2+D+q ≤ B
  trans : 2+D+p+q+1/base+1/(ξ/1000)+log (2*Q/(τ/2)) ≤ B

namespace Data
variable (h : Data D R p q ξ τ)
include h

lemma size_bounds :
    2+D+p+q+1/ξ ≤ size D R p q ξ τ ∧ log (R/τ) ≤ size D R p q ξ τ := by
  unfold size
  constructor <;> linarith only [h.log_mono,h.log_nn,h.inv,h.dim,h.qnn,h.pnn]

lemma space (ha : 0 < a) (hc : 10000 ≤ C)
    (hb : factor a C * size D R p q ξ τ ^ 2 ≤ B) :
    Space D p q ξ τ a (enlarged R (tolerance D R p q ξ τ C) q) B := by
  let Q := enlarged R (tolerance D R p q ξ τ C) q
  let u := size D R p q ξ τ
  have hq : 0 < Q := h.enlarged_pos C
  have hu : 4 ≤ u := h.size_low
  have hu' : u ≤ u^2 := le_self_pow₀ (by linarith) (by decide : (2:ℕ) ≠ 0)
  have hinv : 0 < 1/a := by positivity
  have h₁ : 40000*u + 1/a + 10*C*penalty D p q ξ ≤ B := by
    have hn := mul_le_mul_of_nonneg_left h.weight_size (show 0 ≤ 10*C by linarith)
    have hg := le_mul_of_one_le_right hinv.le (show 1 ≤ u^2 by linarith)
    change factor a C * u^2 ≤ B at hb
    unfold factor at hb
    change 10*C*penalty D p q ξ ≤ 10*C*u^2 at hn
    linarith only [hb,hn,hg,hu']
  have h₂ := mul_nonneg (show 0 ≤ C by linarith) h.weight_pos.le
  have h₃ : 2+D+p+q+1/ξ ≤ u := h.size_bounds.1
  have h₄ : log (2*Q/(τ/2)) ≤ 12*u + 6*C*penalty D p q ξ :=
    (h.log_enlarged hc).trans (by unfold u; linarith only [h.size_bounds.2])
  have h₅ : log Q ≤ log (2*Q/(τ/2)) := by
    apply log_le_log hq
    rw [le_div_iff₀ (by linarith [h.tpos] : 0 < τ/2)]
    nlinarith only [hq,h.tle]
  have h₆ : 0 < 2*D := by linarith [h.dim]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [h₁,h₂,hu,hinv]
  · linarith only [h₁,h₂,hu]
  · linarith only [h₁,h₂,h₃,h.inv,h.pnn,h.qnn,hu,hinv]
  · linarith only [h₁,h₂,h₃,h.inv,h.pnn,h.dim,hu,hinv]
  · exact h₅.trans (by linarith only [h₁,h₂,h₄,hu,hinv])
  · change log (2*Q/(τ/2)) ≤ _
    linarith only [h₁,h₂,h₄,hu,hinv]
  · have hx : log (2+2) ≤ 2+2-1 := log_le_sub_one_of_pos (by norm_num)
    have hy : log (2*D) ≤ 2*D-1 := log_le_sub_one_of_pos h₆
    apply le_trans (b := 2 + (2+2-1) + (2*D-1) + 1/a)
    · exact add_le_add (add_le_add (add_le_add le_rfl hx) hy) le_rfl
    have hd : D ≤ u := by linarith only [h₃,h.inv,h.pnn,h.qnn]
    linarith only [h₁,h₂,hd,hu]
  · linarith only [h₁,h₂,h₃,h.inv,h.pnn,hu,hinv]
  · rw [show 1/base = 10000 by norm_num [base],show 1/(ξ/1000) = 1000*(1/ξ) by ring]
    change 2+D+p+q+10000+1000*(1/ξ)+log (2*Q/(τ/2)) ≤ B
    linarith only [h₁,h₂,h₃,h₄,h.pnn,h.qnn,h.dim,hu,hinv]

end Data

theorem exponent (ha : 0 < a) (hc : 10000 ≤ C) (Lr Lp Lt : ℕ) :
    ∃ L₀, ∀ L : ℕ, L₀ ≤ L → ∀ {u K : ℝ}, 4 ≤ u → u^L ≤ log K →
      ∃ B : ℝ, factor a C * u^2 ≤ B ∧ B^16 ≤ log K ∧ B^Lr ≤ log K ∧
        B^Lp ≤ log K ∧ B^Lt ≤ log K := by
  have hf : 1 ≤ factor a C := by unfold factor; linarith [one_div_pos.mpr ha]
  obtain ⟨m,_,hm⟩ := exists_nat_pow_near hf (by norm_num : (1:ℝ) < 2)
  let n := m+1+2
  refine ⟨n*(16+Lr+Lp+Lt),fun L hl u K hu hk => ⟨u^n,?_,?_,?_,?_,?_⟩⟩
  · unfold n
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (hm.le.trans (pow_le_pow_left₀ (by norm_num)
      (by linarith) _)) (sq_nonneg _)
  all_goals
    rw [← pow_mul]
    apply le_trans _ hk
    exact pow_le_pow_right₀ (by linarith) ((Nat.mul_le_mul_left n (by omega)).trans hl)

end LogRank.ScalePrice
