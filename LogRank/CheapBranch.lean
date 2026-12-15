module
public import LogRank.Fold
public import LogRank.Bounded

/-!
# From the inverse inequality to a cheap constant coset

The induction budget is the integer part of 2K log Λ. It decreases by
at least the size of the batch. The support bound used for the inverse
inequality is preserved even if the ambient group changes.
-/
@[expose] public section
noncomputable section
namespace LogRank
open Real
open scoped Classical

def Threshold (d : ℕ) (K δ : ℝ) : Prop :=
  ∀ (A : Type) [Fintype A] [AddCommGroup A] (a : A → ℂ) (S : Finset A),
    (∑ s, ‖a s‖) = 1 → (∀ s, s ∈ S ↔ a s ≠ 0) → (S.card : ℝ) ≤ K ^ d →
    NoFold (fun s => ‖a s‖) S K → δ ≤ ∑ h, ‖convSq a h‖

private lemma cheap_aux {K δ C : ℝ} {d : ℕ} (hK : 0 < K) (hδ : 0 < δ)
    (hC : 1 ≤ C) (hC' : 1 / δ ≤ C) (ht : Threshold d K δ) (n : ℕ) :
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (Q : AddChar G ℂ → Prop) (f : G → Bool),
    Covers Q f → (sparsity f : ℝ) ≤ K ^ d → ⌊2 * K * log (spectralNorm f)⌋₊ = n →
    ConstantBranch Q f (2 * K * log (spectralNorm f) + 20 * C * log (2 * (sparsity f : ℝ))) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ Q f hQ hr hn
    by_cases hc : spectralNorm f ≤ C
    · exact (bounded_branch hQ hC hc).mono
        (le_add_of_nonneg_left (mul_nonneg (by positivity) (log_nonneg (spectralNorm_one_le f))))
    obtain ⟨B, hB, hb, a, ha⟩ :=
      fold_drop hQ hK (fail_noFold f hδ (hC'.trans_lt (lt_of_not_ge hc)) hr ht)
    let g := slice f (ann B) a
    have hs : (sparsity g : ℝ) ≤ sparsity f := Nat.cast_le.mpr (sparsity_slice_le _ _ _)
    have hh : B.card + ⌊2 * K * log (spectralNorm g)⌋₊ ≤ n := by
      rw [← hn]
      apply Nat.le_floor
      rw [Nat.cast_add]
      exact (add_le_add_right (Nat.floor_le
        (mul_nonneg (by positivity) (log_nonneg (spectralNorm_one_le g)))) _).trans ha
    have hr' := ih _ (show ⌊2 * K * log (spectralNorm g)⌋₊ < n by omega)
      _ _ g (hQ.slice _ _) (hs.trans hr) rfl
    refine (ConstantBranch.prepend B hB a hr').mono ?_
    rw [← add_assoc]
    refine add_le_add ha ?_
    have hg : 0 < (sparsity g : ℝ) := Nat.cast_pos.mpr (sparsity_pos g)
    have hcp : 0 < C := by linarith
    gcongr

/-- Each round preserves access to all supported characters and their
differences, via restriction from the preceding round. -/
private def normInv (R : ℕ) : Invariant := fun _ _ _ Q f => Covers Q f ∧ sparsity f ≤ R

private lemma branch_round {K δ C : ℝ} {d R : ℕ} (hK : 0 < K) (hδ : 0 < δ)
    (hC : 1 ≤ C) (hC' : 1 / δ ≤ C) (ht : Threshold d K δ) (hR : (R : ℝ) ≤ K ^ d) :
    OneRound (normInv R) ((2 * K + 20 * C) * log (2 * (R : ℝ))) := by
  intro G _ _ Q f hf
  obtain ⟨hQ, hr⟩ := hf
  have hp := sparsity_pos f
  have h1 : 0 < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc : 0 < C := by linarith
  by_cases h : 2 ≤ sparsity f
  · right
    obtain ⟨B, hB, hcost, hall⟩ := (cheap_aux hK hδ hC hC' ht _ G Q f hQ
      ((Nat.cast_le.mpr hr).trans hR) rfl).step h
    refine ⟨B, hB, hcost.trans ?_, fun a =>
      ⟨hall a, hQ.slice _ a, (sparsity_slice_le _ _ _).trans hr⟩⟩
    rw [add_mul]
    have h2 := zero_lt_one.trans_le (spectralNorm_one_le f)
    have h3 : spectralNorm f ≤ 2 * (R : ℝ) :=
      (spectralNorm_le_sparsity f).trans ((Nat.cast_le.mpr hr).trans (by linarith))
    gcongr
  · left
    refine ⟨_, Queries.all_support hQ.1, ?_⟩
    calc
      (sparsity f : ℝ) ≤ 1 := by exact_mod_cast (show sparsity f ≤ 1 by omega)
      _ ≤ (2 * K + 20 * C) * (1 / 2) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_size_lower (by omega)) (by positivity)

theorem query_budget {G : Type} [AddCommGroup G] [Fintype G] {Q : AddChar G ℂ → Prop}
    {f : G → Bool} {K δ C : ℝ} {d : ℕ}
    (hQ : Covers Q f) (hK : 0 < K) (hδ : 0 < δ) (hC : 1 ≤ C) (hC' : 1 / δ ≤ C)
    (ht : Threshold d K δ) (hR : (sparsity f : ℝ) ≤ K ^ d) :
    ∃ n, Queries Q f n ∧
      (n : ℝ) ≤ 8 * (2 * K + 20 * C) * log (2 * (sparsity f : ℝ)) ^ 2 := by
  have hcp : 0 < C := by linarith
  have ht' : 0 ≤ log (2 * (sparsity f : ℝ)) := by linarith [log_size_lower (sparsity_pos f)]
  obtain ⟨n, hn, hb⟩ := rounds (by positivity) (branch_round hK hδ hC hC' ht hR)
    (Q := Q) (f := f) ⟨hQ, le_rfl⟩
  exact ⟨n, hn, hb.trans_eq (by ring)⟩

end LogRank
