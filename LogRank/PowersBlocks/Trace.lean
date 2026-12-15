module
public import LogRank.PowersBlocks.Likelihood

/-! The second measurement has a small partial trace at every
positive score. No error is multiplied by the number of first bins. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

namespace Second
variable (ρ : State (ι × κ))

lemma discard_le (S : Measurement α (ι × κ)) (j : α) (x : κ → ℝ) (hx : x ⬝ᵥ x = 1) :
    quad (ptr (S.F j)) x ≤ Fintype.card ι := by
  rw [quad_ptr]
  have h (i : ι) : quad (S.F j) (embedVec i x) ≤ 1 := by
    refine ((S.contractive j).le _).trans_eq ?_
    rw [dot_embed]
    simpa only [embedVec,ite_true] using hx
  exact (sum_le_sum fun i _ => h i).trans_eq (by simp)

lemma trace_budget (hr : 0 < Fintype.card ι) (l : Outcome U) (x : κ → ℝ) (hx : x ⬝ᵥ x = 1) :
    quad (ptr ((meter ρ U).F l)) x ≤ Fintype.card ι * exp (-score l) := by
  by_cases hl : l = 0
  · subst l
    simpa [score] using discard_le (meter ρ U) 0 x hx
  let T := Fintype.card ι * exp (-score l)
  let c (j : Bin κ) := T / height j
  have ht (j : Bin κ) : 0 < height j := height_pos (dimension ρ.marginal) _
  have hc (j) : 0 ≤ c j := div_nonneg (by unfold T; positivity) (ht _).le
  have h (i : ι) := Compression.test_quad ρ (test ρ) (label U (Fintype.card ι))
    l (embedVec i x) c hc (fun j t h₁ h₂ =>
      clip_lower (Nat.cast_pos.mpr hr) h₁ (ht j) hl h₂)
  rw [quad_ptr]
  refine (sum_le_sum (s := univ) fun i _ => h i).trans ?_
  rw [sum_comm]
  have hq (j : Bin κ) :
      c j * quad (ptr (Compression.block ρ (test ρ) j)) x ≤
        T * quad ((slices ρ.marginal).F j) x := by
    refine (mul_le_mul_of_nonneg_left (trace_le ρ j x) (hc _)).trans_eq ?_
    rw [← mul_assoc,show c j = T / height j from rfl,div_mul_cancel₀ _ (ht _).ne']
  simp_rw [← Finset.mul_sum,← quad_ptr]
  refine (sum_le_sum fun j _ => hq j).trans_eq ?_
  rw [← Finset.mul_sum,← quad_sum,Measurement.total,quad_one,hx,mul_one]

end Second
end LogRank.PowersBlocks
