module

public import LogRank.TangentAlgebra.Spec
public import LogRank.ScaleAlgebra.Simultaneous

/-!
# A continuous response for positive quadratic forms
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {I : Type} [Fintype I] {c : ℝ} {d : ℕ}

private lemma moment_shift (hc : 0 < c) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    2*c * x^k ≤ x^(k+1) + (2*c)^(k+1) := by
  rcases le_total x (2*c) with h|h
  · rw [pow_succ' (2*c)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h k)
      (by positivity)).trans (le_add_of_nonneg_left (by positivity))
  rw [pow_succ' x]
  exact (mul_le_mul_of_nonneg_right h (pow_nonneg hx _)).trans
    (le_add_of_nonneg_right (by positivity))

/-- At sufficiently high order the trace moment inequality controls
each eigenvalue, with a numerical constant independent of dimension. -/
lemma moment_bound (hc : 0 < c) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hd : Fintype.card I < d)
    (ht : ∑ i, f i ^ (d+d+1) ≤ c * (c^(d+d) + ∑ i, f i ^ (d+d))) (i : I) :
    f i ≤ 4*c := by
  let k := d+d
  have hs : 2*c * ∑ j, f j ^ k ≤ (∑ j, f j ^ (k+1)) + (Fintype.card I:ℝ) * (2*c)^(k+1) := by
    simpa only [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] using
      (sum_le_sum (s := (univ : Finset I)) fun j _ => moment_shift hc (hf j) k)
  have hb : 2*c * c^k ≤ (2*c)^(k+1) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le (by linarith) _) (by positivity)
  have hn : (Fintype.card I:ℝ) + 1 ≤ 2^(k+1) := by
    have h : Fintype.card I + 1 ≤ k+1 := by unfold k; omega
    exact_mod_cast h.trans (Nat.lt_two_pow_self (n := k+1)).le
  apply (pow_le_pow_iff_left₀ (hf i) (by positivity : (0:ℝ) ≤ 4*c)
    (Nat.succ_ne_zero k)).mp
  calc
    _ ≤ ∑ j, f j ^ (k+1) := single_le_sum (fun j _ => pow_nonneg (hf j) _) (mem_univ i)
    _ ≤ ((Fintype.card I:ℝ)+1) * (2*c)^(k+1) := by
      change (∑ i, f i^(k+1)) ≤ c * (c^k + ∑ i, f i^k) at ht
      linarith only [ht,hs,hb]
    _ ≤ 2^(k+1) * (2*c)^(k+1) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by rw [← mul_pow,show 2*(2*c) = 4*c by ring]

variable [DecidableEq I]

lemma frame_power (e : Frame I) (f : I → ℝ) (k : ℕ) :
    (e.op f)^k = e.op fun i => f i ^ k := by
  induction k with
  | zero => simp only [pow_zero,e.op_one]
  | succ k ih => simp only [pow_succ,ih,e.op_mul]

def order (I : Type) [Fintype I] : ℕ := Fintype.card I + 1

def divisor (c : ℝ) (B : Mat I) : ℝ := max (c ^ order I) (fnorm (B ^ order I))

/-- Truncating the denominator makes the response continuous even at zero. -/
def powerTest (c : ℝ) (B : Mat I) : Mat I :=
  (divisor c B)⁻¹ • B ^ order I

lemma divisor_pos (hc : 0 < c) (B : Mat I) : 0 < divisor c B :=
  (pow_pos hc _).trans_le (le_max_left _ _)

lemma powerTest_valid (hc : 0 < c) {B : Mat I} (hb : B.PosSemidef) :
    powerTest c B ∈ coneBall I := by
  have hp := divisor_pos hc B
  refine ⟨(hb.pow _).smul (inv_pos.mpr hp).le,?_⟩
  rw [powerTest,fnorm_scale,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
  exact le_max_right _ _

lemma powerTest_continuous (hc : 0 < c) : Continuous (powerTest c : Mat I → Mat I) := by
  have hp (k : ℕ) : Continuous (fun B : Mat I => B^k) := by
    induction k with
    | zero => simp only [pow_zero]; exact continuous_const
    | succ k ih => simp only [pow_succ]; exact ih.matrix_mul continuous_id
  have hd : Continuous (divisor c : Mat I → ℝ) :=
    continuous_const.max (ScaleAlgebra.fnorm_continuous.comp (hp _))
  exact (hd.inv₀ fun B => (divisor_pos hc B).ne').smul (hp _)

theorem powerTest_bound (hc : 0 < c) {B : Mat I} (hb : B.PosSemidef)
    (ht : ip B (powerTest c B * powerTest c B) ≤ c) :
    Dom B ((4*c) • (1 : Mat I)) := by
  let e := frame hb.isHermitian
  let f := hb.isHermitian.eigenvalues
  let d := order I
  have he : B = e.op f := (spectral hb.isHermitian).symm
  have hp := divisor_pos hc B
  have hm : divisor c B ^ 2 ≤ c^(d+d) + ∑ i, f i^(d+d) := by
    have hn : fnorm (B ^ d)^2 = ∑ i, f i ^ (d+d) := by
      rw [fnorm_sq,hs2_tr,symm_of_psd (hb.pow _),← pow_add,he,frame_power,e.op_trace]
    rw [divisor,max_def]
    split
    · exact (show fnorm (B^d)^2 ≤ _ from hn.le.trans
        (le_add_of_nonneg_left (pow_nonneg hc.le _)))
    change (c^d)^2 ≤ _
    rw [sq,← pow_add,← hn]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hs : (∑ i, f i ^ (d+d+1)) ≤ c * (c^(d+d) + ∑ i, f i^(d+d)) := by
    rw [powerTest,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,inv_pow,
      ip_smul_right,inv_mul_le_iff₀ (pow_pos hp 2),ip,symm_of_psd hb,← pow_add,
      ← pow_succ',mul_comm (divisor _ _ ^ 2)] at ht
    have ht' := ht.trans (mul_le_mul_of_nonneg_left hm hc.le)
    rw [he,frame_power,e.op_trace] at ht'
    exact ht'
  have h := e.op_dom (moment_bound hc f (spectral_nn hb) (Nat.lt_succ_self _) hs)
  rw [he,← e.op_one,e.op_scale]
  simpa only [mul_one] using h

end LogRank.TangentAlgebra

