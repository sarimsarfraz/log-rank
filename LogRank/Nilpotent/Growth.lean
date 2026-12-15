module

public import LogRank.NilpotentSpec
public import LogRank.Products

/-!
# Fixed and growing nilpotency classes

For a fixed class one can absorb the power of the logarithm directly.
For a sequence of classes take one logarithm of the cost bound. The
extra term is then at most four times the class times log log r.
-/
@[expose] public section
noncomputable section
open scoped Classical
open Filter Asymptotics
namespace LogRank.Nilpotent

lemma fixed_power (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℝ, 1 ≤ r →
      (1 + 8 * Real.log r) ^ n * r ^ (ε / 2) ≤ D * r ^ ε := by
  let η := (ε / 2) / (n + 1 : ℝ)
  have hη : 0 < η := by unfold η; positivity
  have hηn : η * n ≤ ε / 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (show (n : ℝ) ≤ n + (1 : ℝ) by linarith) hη.le) ?_
    exact (div_mul_cancel₀ _ (by positivity)).le
  refine ⟨(1 + 8 / η) ^ n, by positivity, ?_⟩
  intro r hr
  have hr₀ := zero_lt_one.trans_le hr
  have hl := Real.log_nonneg hr
  have h₁ : 1 + 8 * Real.log r ≤ (1 + 8 / η) * r ^ η := by
    rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc]
    exact add_le_add (Real.one_le_rpow hr hη.le)
      (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hr₀.le hη) (by norm_num))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ n)
    (by positivity)).trans ?_
  rw [mul_pow, mul_assoc, ← Real.rpow_mul_natCast hr₀.le, ← Real.rpow_add hr₀]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr (by linarith))
    (by positivity)

lemma fixed_of_uniform (h : NilpotentUniform) : NilpotentSubpower := by
  intro c ε hε
  obtain ⟨C,hC,h⟩ := h (ε/2) (by positivity)
  obtain ⟨D,hD,h'⟩ := fixed_power (2*c) hε
  refine ⟨C*D, by positivity, ?_⟩
  intro G _ _ hn f
  obtain ⟨k,hk,hcost⟩ := h c G hn f
  refine ⟨k,hk,hcost.trans ?_⟩
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h' _ (Nat.one_le_cast.mpr (Products.rank_pos f))) hC.le

lemma growing_power {C ε r : ℝ} {c : ℕ}
    (hC : 0 < C) (hε : 0 < ε) (hr : 0 < r) (hlog : 9 ≤ Real.log r)
    (h₁ : Real.log C / (ε / 4) ≤ Real.log r)
    (h₂ : ‖(c : ℝ)‖ ≤ ε / 16 * ‖Real.log r / Real.log (Real.log r)‖) :
    C * (1 + 8 * Real.log r) ^ (2*c) * r ^ (ε / 2) ≤ r ^ ε := by
  have h₃ : 0 < Real.log r := by linarith
  have h₄ := Real.log_pos (show 1 < Real.log r by linarith)
  have h₅ : Real.log (1 + 8 * Real.log r) ≤ 2 * Real.log (Real.log r) := by
    have h := Real.log_le_log (by positivity : 0 < 1 + 8 * Real.log r)
      (show 1 + 8 * Real.log r ≤ Real.log r ^ 2 by nlinarith)
    rwa [Real.log_pow, Nat.cast_two] at h
  have h₆ := (div_le_iff₀ (by positivity : 0 < ε / 4)).mp h₁
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
    abs_of_pos (div_pos h₃ h₄), ← mul_div_assoc, le_div_iff₀ h₄] at h₂
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hC.ne' (by positivity),
    Real.log_pow, Nat.cast_mul, Nat.cast_two, Real.log_rpow hr, Real.log_rpow hr]
  linarith only [h₆,h₂,mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg (α := ℝ) c)]

lemma growing_of_uniform (h : NilpotentUniform) : NilpotentGrowing := by
  intro G _ _ f c hn r hr hsmall ε hε
  obtain ⟨C,hC,h⟩ := h (ε/2) (by positivity)
  have hlog : Tendsto (fun i => Real.log (r i)) atTop atTop :=
    Real.tendsto_log_atTop.comp hr
  filter_upwards [hlog.eventually_ge_atTop 9, hlog.eventually_ge_atTop (Real.log C / (ε / 4)),
    hsmall.def (by positivity : 0 < ε / 16)] with i hl hC' hc
  obtain ⟨k,hk,hcost⟩ := h (c i) (G i) (hn i) (f i)
  have hr' : 0 < r i := Nat.cast_pos.mpr (Products.rank_pos _)
  exact ⟨k,hk,hcost.trans (growing_power hC hε hr' hl hC' hc)⟩

lemma productClosed (c : ℕ) : Products.ProductClosed (NilpotentClass c) where
  pi := by
    intro n T _ _ h
    let _ : ∀ i, Group.IsNilpotent (T i) := fun i => ⟨⟨c, h i⟩⟩
    apply Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr
    rw [Group.nilpotencyClass_pi]
    exact Finset.sup_le fun i _ => Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp
      (h i)
  prod := by
    intro U V _ _ _ _ hu hv
    let : Group.IsNilpotent U := ⟨⟨c,hu⟩⟩
    let : Group.IsNilpotent V := ⟨⟨c,hv⟩⟩
    apply Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr
    rw [Group.nilpotencyClass_prod]
    exact max_le (Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp hu)
      (Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp hv)

end LogRank.Nilpotent
