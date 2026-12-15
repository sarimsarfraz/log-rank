module

public import LogRank.ArraySpec
public import LogRank.Inverse
public import LogRank.CheapBranch

/-! Restoring the original scale and allowing nonintegral support exponents. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LogRank

lemma noFold_iff_cosetLoss {A : Type} [Fintype A] [AddCommGroup A]
    {p : A → ℝ} {S : Finset A} {K : ℝ} :
    NoFold p S K ↔ ∀ B : Finset A, (∀ b ∈ B, ∃ s ∈ S, ∃ t ∈ S, b = s - t) →
      cosetLoss S p (AddSubgroup.closure (B : Set A)) ≤ B.card / K := by
  simp only [NoFold, cosetLoss, inf'_le_iff, mem_filter, mem_powerset, and_assoc]

theorem array_of_threshold {d K c : ℝ} (hk : 1 ≤ K)
    (hi : Threshold ⌈d⌉₊ K c) : ArrayEstimate d K c := by
  intro A _ _ a S L hcard hloss
  by_cases hz : L = 0
  · rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact sum_nonneg fun _ _ => norm_nonneg _
  have hp : 0 < L := (sum_nonneg (fun _ _ => norm_nonneg _)).lt_of_ne (Ne.symm hz)
  let b (s : A) := a s / (L : ℂ)
  have hn (s : A) : ‖b s‖ = ‖a s‖ / L := by
    unfold b
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  have hb : (∑ s, ‖b s‖) = 1 := by
    simp_rw [hn]
    rw [← sum_div]
    exact div_self hz
  have hs (s : A) : s ∈ S ↔ b s ≠ 0 := by simp [b, S, hz]
  have hcard' : (S.card : ℝ) ≤ K ^ ⌈d⌉₊ := by
    rw [← Real.rpow_natCast]
    exact hcard.trans (Real.rpow_le_rpow_of_exponent_le hk (Nat.le_ceil d))
  have hnf : NoFold (fun s => ‖b s‖) S K := by
    simp_rw [hn]
    exact noFold_iff_cosetLoss.mpr hloss
  have h := hi A b S hb hs hcard' hnf
  have he (t : A) : ‖convSq b t‖ = ‖∑ s, a s * a (t - s)‖ / L ^ 2 := by
    simp only [convSq, b, div_mul_div_comm, ← sq, ← sum_div, norm_div, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  simp_rw [he] at h
  rw [← sum_div] at h
  exact (le_div_iff₀ (by positivity : 0 < L ^ 2)).mp h

theorem array_inverse : ArrayInverse := by
  intro d hd
  obtain ⟨K₀, c, hK, hc, hi⟩ := inverse_theorem ⌈d⌉₊ (Nat.ceil_pos.mpr (by linarith))
  exact ⟨K₀,c,hK,hc,fun K hK' => array_of_threshold (by linarith) (hi K hK')⟩

end LogRank
