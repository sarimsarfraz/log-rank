module
public import LogRank.ScalePass.Main

/-! Initial logarithms for arbitrarily many fields and arbitrary word lengths. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleCommon
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers ScalePass

variable {α C E K U H δ : ℝ} {n d m i j k : ℕ}

def threshold (C : ℝ) (n d : ℕ) (H δ : ℝ) :=
  (2+n+d:ℝ)^(C*log (2+n:ℝ)) * (log (2*H)+log (2/δ))^C

/-- A common word budget. It dominates the combined degree of two words,
each with at most d factors of weight at most n. -/
def weightLimit (n d : ℕ) := 4*(n+d)^2

lemma high (n d : ℕ) : n ≤ weightLimit n d := by
  unfold weightLimit
  have := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (n+d)
  omega

lemma ample (n d : ℕ) : d*n+d*n ≤ weightLimit n d := by
  unfold weightLimit
  nlinarith

lemma input_logs (hh : 1 ≤ H) (hd : 0 < δ) (hd' : δ < 1) :
    1 ≤ log (2*H)+log (2/δ) ∧ Major (2*H) (log (2*H)+log (2/δ)) ∧
      Major δ⁻¹ (log (2*H)+log (2/δ)) := by
  have hb : (1:ℝ)/2 ≤ log 2 := by
    have hh := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at hh
    linarith only [hh]
  have ht := log_le_log zero_lt_two (show 2 ≤ 2*H by linarith)
  have hv := log_le_log zero_lt_two (show 2 ≤ 2/δ from
    (le_div_iff₀ hd).mpr (by linarith))
  refine ⟨by linarith only [hb,ht,hv],Major.of_log (by positivity)
    (by linarith only [hv,hb]),Major.of_neg_log hd ?_⟩
  rw [log_div (by norm_num) hd.ne']
  linarith only [hb,ht]

lemma log_base (n d : ℕ) : log (2+(((n+d)^2:ℕ):ℝ)) ≤ 2*log (2+n+d:ℝ) := by
  have hh := log_le_log (by positivity : (0:ℝ) < 2+(((n+d)^2:ℕ):ℝ))
    (show 2+(((n+d)^2:ℕ):ℝ) ≤ (2+n+d:ℝ)^2 by
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) d])
  rw [log_pow,Nat.cast_ofNat] at hh
  exact hh

end LogRank.ScaleCommon
