module
public import LogRank.PPTLimit.Score

/-!
# Removing strict positivity of both quantum encoders
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Limit
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Filter Topology Table

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

/-- The compact subsequence is selected before the second encoder,
its dimension, or the test is given. -/
lemma on_full_support (h : PositiveUniversal)
    (μ : Law X) (ρ : X → State I) (m : ℕ) (hm : 1 ≤ m) (hμ : ∀ x, 0 < μ x) :
    ∃ p : Law (X × X), Coupling μ p ∧
      info μ p ≤ ((m:ℝ)-1)/2 * holevo μ ρ ∧
      ∀ {J : Type} [Fintype J] [DecidableEq J] (σ : X → State J)
        (T : Mat (I × J)), Test T →
        |μ.E (fun x => score T (ρ x) (σ x)) -
          p.E (fun z => score T (ρ z.1) (σ z.2))| ≤ √(2 * holevo μ σ / m) := by
  obtain ⟨U,hU⟩ := full (mean μ ρ)
  choose p hp hi hs using fun n => h μ (fun x => smooth n U (ρ x))
    m hm hμ (fun _ => smooth_pos n hU _) (step n) (step_pos n)
  let a := ((m:ℝ)-1)/2
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hm)) (by norm_num)
  let t : ℕ → X × X → ℝ := fun n z => p n z
  have ht (n : ℕ) : cost μ (t n) ≤ a*((coin n).H + holevo μ ρ) + step n :=
    (hi n).trans (add_le_add (mul_le_mul_of_nonneg_left (holevo_upper μ n U ρ) ha) le_rfl)
  have hc (n : ℕ) : t n ∈ feasible μ (a*(log 2+holevo μ ρ)+1) := by
    have hb : (coin n).H ≤ log 2 := by
      simpa using (coin n).H_le_log_card univ (by simp)
    exact ⟨⟨(p n).nn,(hp n).1,(hp n).2.1⟩,(hp n).2.2,(ht n).trans
      (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hb le_rfl) ha) (step_le n))⟩
  obtain ⟨q,hq,f,hf,hlim⟩ := (compact μ _).tendsto_subseq hc
  refine ⟨hq.1.law,(toLaw hq).1,information_limit hf hlim ht,?_⟩
  intro J _ _ σ T hT
  obtain ⟨V,hV⟩ := full (mean μ σ)
  exact error_limit U ρ V σ hf hlim (fun n => hs n (fun x => smooth n V (σ x))
    (fun _ => smooth_pos n hV _) T hT)

end LogRank.PPT.Limit

