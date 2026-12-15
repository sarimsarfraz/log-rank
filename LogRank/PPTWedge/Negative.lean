module
public import LogRank.PPTWedge.Asymmetric
public import LogRank.PPTWedge.Amplify

/-!
# Failure of the one-sided logarithmic estimate

For every fixed multiplier, every sufficiently large k has a symmetric
extension on which one separable accepting effect defeats the estimate
simultaneously for the entire separable hull.
-/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


open Filter Real Topology

lemma SepPositive.pt_psd {A B : Type} {M : Mat (A × B)} (h : SepPositive M) :
    (pt M).PosSemidef := by
  obtain ⟨R, _, P, Q, hpq, rfl⟩ := h
  have he : pt (∑ r, P r ⊗ₖ Q r) = ∑ r, P r ⊗ₖ (Q r)ᵀ := by
    ext
    simp only [pt, of_apply, Matrix.sum_apply, kroneckerMap_apply, transpose_apply]
  rw [he]
  exact posSemidef_sum _ fun r _ => (hpq r).1.kronecker (hpq r).2.transpose

lemma triple_dimension {k : ℕ} (hk : 3 ≤ k) :
    log ((2 * k + 3).choose 3 : ℝ) ≤ 6 * log (k : ℝ) := by
  have hp : 0 < (2 * k + 3).choose 3 := Nat.choose_pos (by omega)
  have hn : (2 * k + 3).choose 3 ≤ k ^ 6 := by
    rw [show 6 = (2:ℕ) * 3 by norm_num, pow_mul]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by nlinarith) _)
  have he := log_le_log (by positivity) (by exact_mod_cast hn :
    ((2 * k + 3).choose 3 : ℝ) ≤ (k : ℝ) ^ 6)
  simpa only [log_pow, Nat.cast_ofNat] using he

lemma small_rate (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, C * √(log ((2 * k + 3).choose 3 : ℝ) / k) < 1 / 3 := by
  have ht : Tendsto (fun k : ℕ => log (k : ℝ) / k) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun k : ℕ => |C| * √(6 * (log (k : ℝ) / k))) atTop (𝓝 0) := by
    simpa using ((ht.const_mul 6).sqrt.const_mul |C|)
  filter_upwards [eventually_ge_atTop (3 : ℕ), hs.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 3)]
    with k hk hg
  refine lt_of_le_of_lt ?_ hg
  refine mul_le_mul (le_abs_self _) (sqrt_le_sqrt ?_) (sqrt_nonneg _) (abs_nonneg _)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (triple_dimension hk) (by positivity)

/-- The same M defeats all separable approximants at all sites. -/
def Failure (C : ℝ) (k : ℕ) : Prop :=
  2 ≤ k ∧ ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (_ : DecidableEq A) (_ : DecidableEq B)
    (G : State (A × (Fin k → B))) (M : Mat (A × B)),
    Fintype.card A = (2 * k + 3).choose 3 ∧ Fintype.card B = (2 * k + 3).choose 2 ∧
    Site.Symmetric G ∧ M.PosSemidef ∧ (1 - M).PosSemidef ∧ SepPositive M ∧ (pt M).PosSemidef ∧
    ∀ i : Fin k, ∀ W ∈ convexHull ℝ (Set.range fun p : State A × State B => p.1.A ⊗ₖ p.2.A),
      (M * W).trace.re + C * √(log (Fintype.card A : ℝ) / k) < (M * (Site.one G i).A).trace.re

theorem no_logarithmic_bound (C : ℝ) : ∀ᶠ k : ℕ in atTop, Failure C k := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), small_rate C] with k hk hs
  obtain ⟨A, B, _, _, _, _, w, M, ha, hb, _, hp, hc, hsep, hu, _, _, hw, hsym, hm⟩ := one_sided k
  refine ⟨hk, A, B, inferInstance, inferInstance, inferInstance, inferInstance, ket w hw, M,
    ha, hb, hsym, hp, hc, hsep, hsep.pt_psd, ?_⟩
  intro i W hW
  rw [hm i, ha]
  linarith only [hull_bound hu hW, hs]

end LogRank.PPT.Wedge
