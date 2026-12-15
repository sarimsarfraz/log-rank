module

public import LogRank.Entropy.Lists

/-!
# Short lists for a summand given a sum

Theorem 'list_theorem' discharges the entropy interface. The proof also
supplies an explicit coefficient and threshold independent of list arity.
See 'Entropy.summand_entropy' for the underlying information estimate.
-/

@[expose] public section
noncomputable section

namespace LogRank

open Finset Real
open scoped Classical

namespace Entropy

/-- A sufficient threshold on K for the summand entropy estimate. -/
def threshold (d : ℕ) (C : ℝ) : ℝ := (1 + 2*C*((8*d : ℕ) : ℝ)^2)^8

/-- The uncertainty in the first summand of n+1 draws is O_d(log(2n)).
All probability laws here may have zero entries. -/
theorem summand_entropy {d : ℕ} (hd : 1 ≤ d)
    {C K : ℝ} (hC : 1 ≤ C) (hK : threshold d C ≤ K)
    {A : Type} [Fintype A] [AddCommGroup A] (μ : A → ℝ) (S : Finset A)
    (hs : ∀ x, x ∈ S ↔ μ x ≠ 0) (hc : (S.card : ℝ) ≤ K ^ d)
    (hnf : NoFold μ S K) (p : Law A) (hdom : ∀ x, p x ≤ C * μ x)
    (n : ℕ) (hn : 1 ≤ n) :
    p.loss n ≤ Law.budget (8*d) * log (2 * (n:ℝ)) := by
  have hC' : 0 ≤ C := by linarith
  have hK' : 0 ≤ K := le_trans (by unfold threshold; positivity) hK
  let X := K ^ ((8:ℕ) : ℝ)⁻¹
  have hX : 0 ≤ X := Real.rpow_nonneg hK' _
  have he : X^8 = K := Real.rpow_inv_natCast_pow hK' (by norm_num)
  have hx : 1 + 2*C*((8*d : ℕ) : ℝ)^2 ≤ X := by
    rw [← pow_le_pow_iff_left₀ (n := 8) (by positivity) hX (by norm_num),he]
    exact hK
  refine p.loss_bound hx hC' (by omega) (μ := μ) (S := S) ?_ ?_ hdom ?_ n hn
  · intro x hx
    apply (hs x).mpr
    intro h
    have := hdom x
    rw [h,mul_zero] at this
    exact hx.not_ge this
  · rw [pow_mul,he]
    exact hc
  · rw [he]
    exact hnf

end Entropy

/-- List size (2n)^(16·budget(8d)) and failure probability at most 1/16. -/
theorem list_theorem : ListTheorem := by
  intro d hd
  refine ⟨16 * Entropy.Law.budget (8*d),?_⟩
  intro C hC n hn
  refine ⟨Entropy.threshold d C,?_⟩
  intro K hK A _ _ μ S _ hs hc hnf ν hν hdom
  let p : Entropy.Law A := ⟨ν,hν.1,hν.2⟩
  exact p.lists_of_loss hn (Entropy.summand_entropy hd hC hK μ S hs hc hnf p hdom n hn)

end LogRank
