module
public import LogRank.GroupFourier.High

/-!
# Combining the two descent arguments

The original rank bound and the image bound are kept throughout. The
choice of irreducible representations after each restriction is free.
-/
@[expose] public section
noncomputable section
open scoped Classical
open Finset Real
namespace LogRank.GroupBranch

open GroupEntropy GroupEntropy.Table

variable {G A : Type} [Group G] [Fintype G] [Fintype A]

/-- A threshold used at all descendants of a single group. -/
def Threshold (R : ℕ) (K B C : ℝ) : Prop :=
  ∀ (G A : Type) [Group G] [Fintype G] [Fintype A] (P : Table G A) (f : G → Bool),
    (productMatrix f).rank ≤ R → P.SmallImages (P.active (value f)) B →
    P.NoFold (P.probability f) (P.active (value f)) K B → P.magnitude (value f) ≤ C

variable {B C K : ℝ} {R : ℕ}

theorem descent_aux (hb : 1 ≤ B) (hk : 1 ≤ K) (hc : 1 ≤ C)
    (ht : Threshold R K B C) (n : ℕ) :
    ∀ (G A : Type) [Group G] [Fintype G] [Fintype A] (P : Table G A) (f : G → Bool),
      (productMatrix f).rank ≤ R → P.SmallImages (P.active (value f)) B →
      ⌊rounds P f B K⌋₊ = n →
      ConstantCoset f (K * B * rounds P f B K + B * (C * log ((R:ℝ) + 1) + 1)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G A _ _ _ P f hr hi hn
    have hb' := zero_le_one.trans hb
    have hk' := zero_le_one.trans hk
    by_cases hl : P.magnitude (value f) ≤ C
    · exact (low P f hb' hc hi hr hl).mono (le_add_of_nonneg_left
        (mul_nonneg (mul_nonneg hk' hb') (rounds_nn P f hb hk)))
    obtain ⟨H,g,hH,hg⟩ := high_step P f hb hk hi (mt (ht G A P f hr hi) hl)
    let Q := unitaryTable H
    let F := slice f H g
    have hlt : ⌊rounds Q F B K⌋₊ + 1 ≤ n := by
      rw [← hn]
      apply Nat.le_floor
      rw [Nat.cast_add,Nat.cast_one]
      exact (add_le_add (Nat.floor_le (rounds_nn Q F hb hk)) le_rfl).trans hg
    have hnew := ih _ hlt H _ Q F ((slice_rank f H g).trans hr) (slice_images P hi H g) rfl
    refine (ConstantCoset.prepend H g hnew).mono ?_
    linarith only [hH, mul_le_mul_of_nonneg_left hg (mul_nonneg hk' hb')]

theorem descent (P : Table G A) (f : G → Bool)
    (hb : 1 ≤ B) (hk : 1 ≤ K) (hc : 1 ≤ C)
    (ht : Threshold (productMatrix f).rank K B C) (hi : P.SmallImages (P.active (value f)) B) :
    ConstantCoset f (6 * (K * B)^2 * log (3 * ((productMatrix f).rank : ℝ)) +
      B * (C * log (((productMatrix f).rank:ℝ) + 1) + 1)) := by
  refine (descent_aux hb hk hc ht _ G A P f le_rfl hi rfl).mono ?_
  have h := mul_le_mul_of_nonneg_left (rounds_le P f hb hk hi)
    (mul_nonneg (zero_le_one.trans hk) (zero_le_one.trans hb))
  linarith only [h]

lemma ceil_bits {n : ℕ} (hn : 0 < n) :
    (Nat.clog 2 n : ℝ) ≤ bits n + 1 := by
  by_cases h : 1 < n
  · have h2 := Nat.clog_pos (by norm_num : 1 < 2) h
    have hp : (2:ℝ) ^ (Nat.clog 2 n).pred < n := by
      exact_mod_cast Nat.pow_pred_clog_lt_self 2 h
    have hl := log_lt_log (by positivity) hp
    rw [log_pow] at hl
    have he : ((Nat.clog 2 n).pred : ℝ) ≤ bits n :=
      (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr hl.le
    have hd : (Nat.clog 2 n : ℝ) = (Nat.clog 2 n).pred + (1:ℝ) := by
      exact_mod_cast (Nat.succ_pred_eq_of_pos h2).symm
    rw [hd]
    exact add_le_add he le_rfl
  rw [show n = 1 by omega]
  simp [bits]

end LogRank.GroupBranch
