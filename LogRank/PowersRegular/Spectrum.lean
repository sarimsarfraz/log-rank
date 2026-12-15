module

public import LogRank.PowersRegular.Covariance

/-!
# The regularized determinant and its spectral interpretation
-/

@[expose] public section
noncomputable section
namespace LogRank.PowersRegular
open Entropy Entropy.Law PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]
variable {a : X → ι → ℝ} {p₀ p q : Law X} {T F : Mat ι} {η β K : ℝ}

def jitter (R : ℝ) := (R^40)⁻¹

def Ternary (a : X → ι → ℝ) : Prop :=
  ∀ x i, a x i = -1 ∨ a x i = 0 ∨ a x i = 1

def gain (a : X → ι → ℝ) (p : Law X) (η : ℝ) :=
  log (ridge a p η).det - Fintype.card ι * log η

variable {R y : ℝ}

lemma log_large (hR : 16 ≤ R) : 1 ≤ log R := by
  have h := log_le_log (by norm_num : (0:ℝ) < 2^2) (show (2:ℝ)^2 ≤ R by linarith)
  rw [log_pow] at h
  push_cast at h
  linarith only [h,one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]

lemma jitter_pos (hR : 0 < R) : 0 < jitter R := by unfold jitter; positivity

lemma log_jitter (R : ℝ) : log (jitter R) = -(40 * log R) := by
  rw [jitter,log_inv,log_pow,Nat.cast_ofNat]

lemma jitter_log_gap (hR : 16 ≤ R) (hy : 0 ≤ y) (hy' : y ≤ R) :
    log (jitter R + y) - log (jitter R) ≤ 42 * log R := by
  have hp : 0 < R := by linarith
  have hu : jitter R ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hv := log_le_log (add_pos_of_pos_of_nonneg (jitter_pos hp) hy)
    (show jitter R + y ≤ R^2 by nlinarith only [hR,hu,hy'])
  rw [log_pow] at hv
  rw [log_jitter]
  push_cast at hv
  linarith only [hv]

lemma jitter_log_weighted (hR : 16 ≤ R) (hy : 0 ≤ y) (hy' : y ≤ R) :
    log (jitter R + y) - log (jitter R) ≤ 43 * log R * ((jitter R + y)⁻¹ * y) := by
  have hη := jitter_pos (show 0 < R by linarith)
  have hp := add_pos_of_pos_of_nonneg hη hy
  have hh := log_le_sub_one_of_pos (div_pos hp hη)
  rw [log_div hp.ne' hη.ne'] at hh
  have hv := mul_le_mul_of_nonneg_right (jitter_log_gap hR hy hy') hy
  rw [← mul_assoc, mul_right_comm, inv_eq_one_div, mul_one_div,le_div_iff₀ hp]
  have hb : (log (jitter R+y) - log (jitter R)) * jitter R ≤ y := by
    rw [← le_div_iff₀ hη]
    refine hh.trans_eq ?_
    field_simp
    ring
  linarith only [hv,hb,mul_le_mul_of_nonneg_right (log_large hR) hy]

omit [DecidableEq ι] in
theorem Ternary.trace_le (ha : Ternary a) (p : Law X) :
    (moment a p).trace ≤ Fintype.card ι := by
  simp only [moment,projector,trace_sum,trace_smul,trace_vecMulVec,smul_eq_mul]
  refine p.E_le_of_forall_le (f := fun x => a x ⬝ᵥ a x) fun x _ => ?_
  rw [dotProduct]
  refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)) fun i _ => ?_) (by simp)
  rcases ha x i with h|h|h <;> norm_num [h]

theorem Ternary.spectral (ha : Ternary a) (p : Law X) :
    ∃ (O : Frame ι) (v : ι → ℝ), moment a p = O.matrix v ∧
      (∀ i, 0 ≤ v i) ∧ (∀ i, v i ≤ Fintype.card ι) := by
  have hs := moment_psd a p.nn
  obtain ⟨O,v,hv⟩ := Frame.spectral hs.isHermitian
  rw [hv,O.psd] at hs
  have ht := ha.trace_le p
  rw [hv,O.trace] at ht
  exact ⟨O,v,hv,hs,fun i => (single_le_sum (fun j _ => hs j) (mem_univ i)).trans ht⟩

lemma ridge_spectral {O : Frame ι} {v : ι → ℝ}
    (hv : moment a p = O.matrix v) (η : ℝ) :
    ridge a p η = O.matrix (fun i => η + v i) := by
  rw [ridge,hv,← O.one,O.smul,O.add]
  simp only [mul_one]

lemma gain_sum {O : Frame ι} {v : ι → ℝ}
    (hv : moment a p = O.matrix v) (hη : 0 < η) :
    gain a p η = ∑ i, (log (η + v i) - log η) := by
  have hd := ridge_pd a p hη
  rw [ridge_spectral hv,O.pd] at hd
  rw [gain,ridge_spectral hv,O.logdet _ hd,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]

theorem gain_nonneg (a : X → ι → ℝ) (p : Law X) (hη : 0 < η) :
    0 ≤ gain a p η := by
  have hs := moment_psd a p.nn
  obtain ⟨O,v,hv⟩ := Frame.spectral hs.isHermitian
  rw [hv,O.psd] at hs
  rw [gain_sum hv hη]
  exact sum_nonneg fun i _ => sub_nonneg.mpr (log_le_log hη (le_add_of_nonneg_right (hs i)))

theorem Ternary.gain_le (ha : Ternary a) (p : Law X) (hR : 16 ≤ (Fintype.card ι:ℝ)) :
    gain a p (jitter (Fintype.card ι)) ≤ (Fintype.card ι:ℝ) * (42 * log (Fintype.card ι:ℝ)) := by
  obtain ⟨O,v,hv,hn,hu⟩ := ha.spectral p
  rw [gain_sum hv (jitter_pos (by linarith))]
  exact (sum_le_sum (s := univ) fun i _ => jitter_log_gap hR (hn i) (hu i)).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul])

lemma White.trace_spectral (hT : White T a p η) (hη : 0 < η)
    {O : Frame ι} {v : ι → ℝ} (hv : moment a p = O.matrix v) :
    p.E (score T a 1) = ∑ i, (η + v i)⁻¹ * v i := by
  let W := O.matrix fun i => (η + v i)⁻¹
  have hd := ridge_pd a p hη
  rw [ridge_spectral hv,O.pd] at hd
  have h₁ : ridge a p η * W = 1 := by
    rw [ridge_spectral hv]
    unfold W
    rw [O.mul,← O.one]
    exact congrArg O.matrix (funext fun i => mul_inv_cancel₀ (hd i).ne')
  have h₂ : Tᵀ*T * ridge a p η = 1 := by
    rw [Matrix.mul_assoc,mul_eq_one_comm]
    exact hT
  have he : Tᵀ*T = W := by
    calc
      _ = Tᵀ*T * (ridge a p η * W) := by rw [h₁,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,h₂,Matrix.one_mul]
  rw [score_trace,Matrix.one_mul,trace_mul_cycle,he,hv]
  unfold W
  rw [O.mul,O.trace]

/-- Controlling the whole whitened dimension through the effective
trace avoids choosing a spectral subspace of variable dimension. -/
theorem White.gain_bound (hT : White T a p (jitter (Fintype.card ι)))
    (ha : Ternary a) (hR : 16 ≤ (Fintype.card ι:ℝ)) :
    gain a p (jitter (Fintype.card ι)) ≤
      43 * log (Fintype.card ι:ℝ) * p.E (score T a 1) := by
  obtain ⟨O,v,hv,hn,hu⟩ := ha.spectral p
  have hη := jitter_pos (show 0 < (Fintype.card ι:ℝ) by linarith)
  rw [gain_sum hv hη,hT.trace_spectral hη hv,Finset.mul_sum]
  exact sum_le_sum fun i _ => jitter_log_weighted hR (hn i) (hu i)

end LogRank.PowersRegular
