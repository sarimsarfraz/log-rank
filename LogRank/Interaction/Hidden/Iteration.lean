module
public import LogRank.Interaction.Hidden.Risk

/-!
# A finite entropy budget

A transition or a forward and reverse pair of transitions increases
the noise entropy by at most 4m. If the target variation bound failed
at every iterate, the scaled entropy potential would decrease by more
than 1/32 per step. Its nonnegativity bounds the number of steps.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Hidden
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {Ω G : Type} [Fintype Ω] [Fintype G] [AddCommGroup G] {m : ℝ}
  (μ : Law Ω) (U V : Ω → G) (ρ : Law G)

theorem find_noise (f : Law G → ℝ) (hm : 1 ≤ m)
    (h : ∀ ν : Law G, ∃ ν' : Law G, ν'.H ≤ ν.H + 4 * m ∧
      144 * m * potential ρ ν' + f ν ≤ 144 * m * potential ρ ν) :
    ∃ ν : Law G, ν.H ≤ 10^8 * m^2 * (1 + ρ.H) ∧
      f ν ≤ 1/32 := by
  by_contra! hbad
  let B := 144 * m * ρ.H
  let N := ⌊32 * B⌋₊ + 1
  have hm' : 0 ≤ m := by linarith
  have hB : 0 ≤ B := mul_nonneg (by linarith) ρ.H_nonneg
  have hN : (N : ℝ) ≤ 32 * B + 1 := by
    rw [show N = ⌊32 * B⌋₊ + 1 from rfl, Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  have hc (k : ℕ) (hk : k ≤ N) : (k:ℝ) * (4 * m) ≤ 10^8 * m^2 * (1 + ρ.H) := by
    refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hk).trans hN)
      (show 0 ≤ 4 * m by linarith)).trans ?_
    unfold B
    linarith only [mul_nonneg (sq_nonneg m) ρ.H_nonneg, hm',
      show m ≤ m^2 by nlinarith only [hm]]
  have aux (k : ℕ) (hk : k ≤ N) : ∃ ν : Law G, ν.H ≤ (k:ℝ) * (4 * m) ∧
      144 * m * potential ρ ν + (k:ℝ) / 32 ≤ B := by
    induction k with
    | zero =>
      refine ⟨atom 0, by simp, ?_⟩
      simp only [Nat.cast_zero, zero_div, add_zero]
      exact mul_le_mul_of_nonneg_left (potential_le _ _) (by linarith)
    | succ k ih =>
      obtain ⟨ν, he, hp⟩ := ih (by omega)
      obtain ⟨ν', he', hp'⟩ := h ν
      have hl := hbad ν (he.trans (hc k (by omega)))
      rw [Nat.cast_succ]
      exact ⟨ν', by linarith only [he, he'], by linarith only [hp, hp', hl]⟩
  obtain ⟨ν, _, hp⟩ := aux N le_rfl
  have hN' : 32 * B < (N:ℝ) := by
    rw [show N = ⌊32 * B⌋₊ + 1 from rfl, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hp' := mul_nonneg (show 0 ≤ 144 * m by linarith) (potential_nonneg ρ ν)
  linarith only [hp, hp', hN']

theorem iterate (hm : 1 ≤ m)
    (h : ∀ ν : Law G, ∃ ν' : Law G, ν'.H ≤ ν.H + 4 * m ∧
      144 * m * potential ρ ν' + loss μ U V ν ≤ 144 * m * potential ρ ν) :
    ∃ ν : Law G, ν.H ≤ 10^8 * m^2 * (1 + ρ.H) ∧
      μ.prob (fun w => 1/2 < tv ν (ν.shift (V w - U w))) ≤ 1/8 := by
  obtain ⟨ν, hc, hl⟩ := find_noise ρ (loss μ U V) hm h
  exact ⟨ν, hc, by linarith only [tail μ U V ν, hl]⟩

end LogRank.Interaction.Hidden
