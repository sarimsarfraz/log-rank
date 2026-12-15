module
public import LogRank.Restriction

/-! A uniform recursion for both protocol-to-parity lifting and subpower.
The invariant may include information about lifted characters or budgets. -/

@[expose] public section
noncomputable section
namespace LogRank
open scoped Classical
open Real

lemma log_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 - y / x ≤ log x - log y := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  linarith

lemma log_size_lower {r : ℕ} (hr : 0 < r) : 1 / 2 ≤ log (2 * (r : ℝ)) := by
  have h : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hh := log_gap (show (0:ℝ) < 2 by norm_num) zero_lt_one
  rw [log_one] at hh
  exact le_trans (by linarith : 1 / 2 ≤ log 2) (log_le_log (by norm_num) (by linarith))

abbrev Invariant := ∀ (G : Type) [AddCommGroup G] [Fintype G],
    (AddChar G ℂ → Prop) → (G → Bool) → Prop

def OneRound (P : Invariant) (T : ℝ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (Q : AddChar G ℂ → Prop) (f : G → Bool),
    P G Q f →
    (∃ n, Queries Q f n ∧ (n : ℝ) ≤ T) ∨
    ∃ B : Finset (AddChar G ℂ), (∀ q ∈ B, Q q) ∧ (B.card : ℝ) ≤ T ∧
      ∀ a, 8 * sparsity (slice f (ann B) a) ≤ 7 * sparsity f ∧
        P (ann B) (induced Q (ann B)) (slice f (ann B) a)

private lemma rounds_aux {P : Invariant} {T : ℝ} (hT : 0 ≤ T) (step : OneRound P T)
    (r : ℕ) :
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (Q : AddChar G ℂ → Prop) (f : G → Bool),
      P G Q f → sparsity f = r → Queries Q f ⌊8 * T * log (2 * (r : ℝ))⌋₊ := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro G _ _ Q f hP hf
    have hr : 0 < r := hf ▸ sparsity_pos f
    rcases step G Q f hP with ⟨n, hn, hcost⟩ | ⟨B, hB, hcost, ht⟩
    · apply hn.mono
      apply Nat.le_floor
      have h := mul_le_mul_of_nonneg_left (log_size_lower hr) hT
      linarith
    let y := 7 * (r : ℝ) / 8
    have hy : 0 < y := by unfold y; positivity
    have hy' : 1 ≤ y := by
      have hs := (ht 0).1
      have hp := sparsity_pos (slice f (ann B) 0)
      unfold y
      have : (8:ℝ) ≤ 7 * r := by exact_mod_cast (show 8 ≤ 7 * r by omega)
      linarith
    have children (a : G) :
        Queries (induced Q (ann B)) (slice f (ann B) a) ⌊8 * T * log (2 * y)⌋₊ := by
      rcases ht a with ⟨hsa, hPa⟩
      refine (ih _ (by show sparsity (slice f (ann B) a) < r; omega)
        _ _ _ hPa rfl).mono (Nat.floor_mono ?_)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hp := sparsity_pos (slice f (ann B) a)
      apply log_le_log (by positivity)
      rw [hf] at hsa
      have hs : (8:ℝ) * sparsity (slice f (ann B) a) ≤ 7 * r := by exact_mod_cast hsa
      unfold y
      linarith
    apply (Queries.branches B hB children).mono
    apply Nat.le_floor
    rw [Nat.cast_add]
    have h₁ := Nat.floor_le (show 0 ≤ 8 * T * log (2 * y) from
      mul_nonneg (by positivity) (log_nonneg (by linarith)))
    have h₂ : 1 / 8 ≤ log (2 * (r : ℝ)) - log (2 * y) := by
      refine le_trans ?_ (log_gap (by positivity) (by positivity))
      have he : 2 * y / (2 * r) = 7 / 8 := by
        unfold y
        have hne : (r : ℝ) ≠ 0 := by positivity
        field_simp
      rw [he]
      norm_num
    linarith [mul_le_mul_of_nonneg_left h₂ hT]

theorem rounds {P : Invariant} {T : ℝ} (hT : 0 ≤ T) (step : OneRound P T)
    {G : Type} [AddCommGroup G] [Fintype G] {Q : AddChar G ℂ → Prop} {f : G → Bool}
    (h : P G Q f) :
    ∃ n, Queries Q f n ∧ (n : ℝ) ≤ 8 * T * log (2 * (sparsity f : ℝ)) := by
  refine ⟨_, rounds_aux hT step _ G Q f h rfl, Nat.floor_le ?_⟩
  have := log_size_lower (sparsity_pos f)
  exact mul_nonneg (by positivity) (by linarith)

end LogRank
