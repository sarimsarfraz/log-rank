module
public import LogRank.PPTTable.Loss
public import LogRank.PPTDual.Minimax

/-! Universal simultaneous choice and an elementary scalar optimization. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Table
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Real Set

variable {X : Type} [Fintype X] {μ : Law X} {B C : ℝ} {p q : X × X → ℝ}

open LogRank.PPT.Dual

/-- One coupling for every test carrying a strip certificate. The certificate
may be chosen independently for each function on the labels. -/
theorem choose {r : ℂ → X × X → ℝ} (hr : ∀ z : ℂ, z.re = 1/2 → r z ∈ feasible μ B) :
    ∃ p ∈ feasible μ B, ∀ (A : X → X → ℝ) (d : ℝ),
      Certificate (fun z => loss μ A (r z)) d → loss μ A p ≤ -d := by
  obtain ⟨p,hp,h⟩ := simultaneous _ (convex μ B) (compact μ B) r hr
  refine ⟨p,hp,fun A d hd => sub_nonpos.mp ?_⟩
  exact h _ ((continuous_loss μ A).sub continuous_const) (loss_shift μ B A (-d))
    (by simpa only [add_neg_cancel] using! hd.shift (-d))

lemma optimize {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ s : ℝ, 0 < s → b ≤ a/s+s/2) :
    b ≤ √(2*a) := by
  rcases ha.eq_or_lt with h₀|hp
  · rw [← h₀,mul_zero,sqrt_zero]
    by_contra! hb
    have ht := h b hb
    rw [← h₀,zero_div] at ht
    linarith
  have hx : 0 < √(2*a) := by positivity
  apply (h _ hx).trans
  apply le_of_mul_le_mul_right _ hx
  rw [add_mul,div_mul_cancel₀ _ hx.ne',← sq,Real.sq_sqrt (by positivity)]
  nlinarith only [Real.sq_sqrt (show 0 ≤ 2*a by positivity)]

end LogRank.PPT.Table
