module

public import LogRank.PowersRegular.Selection
public import LogRank.PowersRegular.Gram

/-!
# Effective dimension from independent integer rows
-/

@[expose] public section
noncomputable section
namespace LogRank.PowersRegular
open Entropy Entropy.Law PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]
variable {a : X → ι → ℝ} {p₀ p q : Law X} {T F : Mat ι} {η β K : ℝ}

def shiftScale (R : ℝ) := (R^3)⁻¹

lemma shiftScale_log {R : ℝ} (hR : 0 < R) :
    log (shiftScale R / jitter R) = 37 * log R := by
  have hδ : 0 < shiftScale R := by unfold shiftScale; positivity
  rw [log_div hδ.ne' (jitter_pos hR).ne',log_jitter,shiftScale,log_inv,log_pow]
  push_cast
  ring

lemma shiftScale_bound {R x : ℝ} (hR : 16 ≤ R) (hx : x ≤ 2 * R^2) :
    shiftScale R * x ≤ 1 := by
  have hp : 0 < R := by linarith only [hR]
  rw [shiftScale,inv_mul_le_iff₀ (by positivity),mul_one,pow_succ]
  exact hx.trans (by rw [mul_comm]; gcongr; linarith)

lemma trace_gram_bound {κ : Type} [Fintype κ] (A : Matrix κ ι ℝ)
    (ha : LinearIndependent ℝ A.row)
    (hb : ∀ x, quad (1:Mat ι) (T *ᵥ A x) ≤ 2 * (Fintype.card ι:ℝ)) :
    (T * (Aᵀ*A) * Tᵀ).trace ≤ 2 * (Fintype.card ι:ℝ)^2 := by
  have hw : (Fintype.card κ:ℝ) ≤ Fintype.card ι := Nat.cast_le.mpr
    (ha.fintype_card_le_finrank.trans_eq (Module.finrank_pi ℝ))
  rw [gram_trace]
  simp only [quad_one] at hb
  refine (sum_le_sum (s := univ) fun i _ => hb i).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (Fintype.card ι))]

/-- An upper bound for the log determinant of a low-leverage
comparison matrix, using only a trace in the whitened frame. -/
theorem White.trace_volume (hT : White T a p η) (hη : 0 < η)
    (hR : 16 ≤ (Fintype.card ι:ℝ)) {κ : Type} [Fintype κ] (A : Matrix κ ι ℝ)
    (ha : LinearIndependent ℝ A.row)
    (hb : ∀ x, quad (1:Mat ι) (T *ᵥ A x) ≤ 2 * (Fintype.card ι:ℝ)) :
    log (η • (1:Mat ι) + shiftScale (Fintype.card ι) • (Aᵀ*A)).det -
      log (ridge a p η).det ≤ 1 := by
  let δ := shiftScale (Fintype.card ι)
  have hd : 0 ≤ δ := by unfold δ shiftScale; positivity
  have hu := shiftScale_bound hR (trace_gram_bound A ha hb)
  have hp := (PosDef.one.smul hη).add_posSemidef ((gram_psd A).smul hd)
  obtain ⟨hw,he⟩ := logdet_whiten hp (ridge_pd a p hη) hT
  rw [← he]
  refine (logdet_trace hw).trans ?_
  have hm := hT.mean 1
  rw [Matrix.one_mul,trace_one] at hm
  have hn : 0 ≤ p.E (score T a 1) := p.E_nonneg fun _ => quad_nonneg PosSemidef.one _
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,Matrix.add_mul,
    Matrix.smul_mul,Matrix.smul_mul,trace_add,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul]
  unfold δ
  linarith only [hm,hn,hu]

/-- Lower bound from the independent integer rows. -/
theorem White.volume (hT : White T a p (jitter (Fintype.card ι)))
    (ha : Ternary a) (hR : 16 ≤ (Fintype.card ι:ℝ))
    {U : Finset X} (hi : LinearIndependent ℝ (fun x : U => a x))
    (hl : ∀ x ∈ U, score T a 1 x ≤ 2 * Fintype.card ι) :
    37 * U.card * log (Fintype.card ι:ℝ) ≤ gain a p (jitter (Fintype.card ι)) + 1 := by
  let A : Matrix U ι ℝ := of (fun (x : U) i => a x i)
  have hA : LinearIndependent ℝ A.row := hi
  have h₀ : 0 < (Fintype.card ι:ℝ) := by linarith only [hR]
  have hη := jitter_pos h₀
  have hδ : 0 < shiftScale (Fintype.card ι) := by unfold shiftScale; positivity
  have h₁ := gram_lower hA (fun x i => ha x i) hη hδ
  rw [Fintype.card_coe,shiftScale_log h₀] at h₁
  have h₂ := hT.trace_volume hη hR A hA (fun x => hl x x.property)
  unfold gain
  linarith only [h₁,h₂]

theorem effective_dimension
    (hop : Optimal p₀ p a (jitter (Fintype.card ι)) (K / Fintype.card ι))
    (hT : White T a p (jitter (Fintype.card ι)))
    (hR : 16 ≤ (Fintype.card ι:ℝ)) (hk : 1 ≤ K) (ha : Ternary a) (hs : Spread p₀ a K) :
    2/5 ≤ p.E (statistic T a 1) := by
  obtain ⟨U,hU,hi,hl⟩ := hop.independent hT hR hk ha hs
  have h₁ := hT.volume ha hR hi hl
  have h₂ := hT.gain_bound ha hR
  have h₃ : (Fintype.card ι:ℝ) ≤ 2 * U.card := by exact_mod_cast hU.le
  have h₀ : 0 < (Fintype.card ι:ℝ) := by linarith only [hR]
  have hh := log_large hR
  have hg := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ log (Fintype.card ι:ℝ) by linarith)
  have hm := mul_le_mul_of_nonneg_left hh h₀.le
  rw [mean_statistic,le_div_iff₀ h₀]
  apply le_of_mul_le_mul_left _ (show 0 < log (Fintype.card ι:ℝ) by linarith)
  linarith only [h₁,h₂,hg,hm,hR]

end LogRank.PowersRegular
