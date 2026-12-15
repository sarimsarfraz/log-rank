module
public import LogRank.TangentOptimize.Series
public import LogRank.ScaleModel.PowerLimit

/-! A polynomial bound on the number of program positions needed for inversion. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


def step (R : ℝ) := 1 / (R^9)^2
def length (R δ : ℝ) := ⌈(2*R^3)/(step R/2 * δ)⌉₊
def mapCost (D R : ℝ) := (2+D+R)^32

variable {R D δ : ℝ}

lemma step_pos (hr : 100 ≤ R) : 0 < step R := by unfold step; positivity

lemma step_le (hr : 100 ≤ R) : step R ≤ 1 :=
  div_le_one_of_le₀ (one_le_pow₀ (one_le_pow₀ (by linarith))) (sq_nonneg _)

lemma length_target (hr : 100 ≤ R) (hd : 0 < δ) :
    (1-step R/2)^(length R δ) * (2*R^3) ≤ δ := by
  have hp := step_pos hr
  refine decay_target (by positivity) (by linarith only [step_le hr]) hd ?_
  rw [mul_assoc]
  exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)

lemma length_bound (hr : 100 ≤ R) (hd : 0 < δ) (hd' : δ ≤ 1) (hD : 1 ≤ D) :
    (length R δ:ℝ)*(5*D) ≤ mapCost D R / δ := by
  have hp := step_pos hr
  let N := 2+D+R
  have hn : 2 ≤ N := by unfold N; linarith
  have hR : PowerLimit N 1 R := PowerLimit.basic hn (by linarith) (by unfold N; linarith)
  have hD' : PowerLimit N 1 D := PowerLimit.basic hn (by linarith) (by unfold N; linarith)
  have h5 : PowerLimit N 1 5 := PowerLimit.basic hn (by norm_num) (by unfold N; linarith)
  have h4 := h5.mono (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have h : PowerLimit N 23 (4*R^21 + 1) := (h4.mul (hR.pow 21)).add (PowerLimit.one hn)
  rw [le_div_iff₀ hd,mul_right_comm]
  refine le_trans ?_ ((h.mul (h5.mul hD')).inc (by decide : 23+(1+1) ≤ 32)).le
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
    (by positivity : 0 ≤ 2*R^3/(step R/2*δ))).le hd.le).trans ?_
  rw [add_mul,one_mul,div_mul_eq_div_div,div_mul_cancel₀ _ hd.ne']
  refine add_le_add ?_ hd'
  unfold step
  exact le_of_eq (by field_simp; ring)

lemma twice_cube (hr : 100 ≤ R) (hD : 1 ≤ D) :
    2*R^3 ≤ mapCost D R := by
  have hn : 2 ≤ 2+D+R := by linarith
  have h := PowerLimit.basic hn (by linarith : 0 ≤ R) (by linarith)
  exact (((h.mono (by norm_num : (0:ℝ) ≤ 2) (by linarith)).mul (h.pow 3)).inc
    (by decide : 1+1*3 ≤ 32)).le

lemma stepCost_bound (hr : 100 ≤ R) (hD : 1 ≤ D) :
    4*mapCost D R*(4*mapCost D R) ≤ stepCost D R := by
  have hn : 2 ≤ 2+D+R := by linarith
  have h4 := PowerLimit.basic hn (by norm_num : (0:ℝ) ≤ 4) (by linarith)
  have h : PowerLimit (2+D+R) 32 (mapCost D R) := ⟨hn,by unfold mapCost; positivity,le_rfl⟩
  exact (((h4.mul h).mul (h4.mul h)).inc (by decide : 1+32+(1+32) ≤ 100)).le

end LogRank.TangentOptimize
