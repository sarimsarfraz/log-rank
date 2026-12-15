module
public import LogRank.PPTLimit.Main

/-!
# Product of the two Holevo informations and the dimension bound
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

namespace Limit

lemma order {b ε : ℝ} (hb : 0 ≤ b) (he : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ ((m:ℝ)-1)/2 ≤ b/ε^2 ∧ √(2*b/m) ≤ ε := by
  let q := 2*b/ε^2
  have hq : 0 ≤ q := by unfold q; positivity
  let m := max 1 ⌈q⌉₊
  have hm : 1 ≤ m := le_max_left _ _
  have h₁ : q ≤ (m:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have h₂ : (m:ℝ) ≤ q+1 := by
    rw [show m = max 1 ⌈q⌉₊ from rfl,Nat.cast_max,Nat.cast_one]
    exact max_le (le_add_of_nonneg_left hq) (Nat.ceil_lt_add_one hq).le
  refine ⟨m,hm,?_,?_⟩
  · unfold q at h₂
    rw [mul_div_assoc] at h₂
    linarith only [h₂]
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [sqrt_le_iff,and_iff_right he.le,div_le_iff₀ hp,mul_comm (ε^2)]
  exact (div_le_iff₀ (sq_pos_of_pos he)).mp h₁

end Limit

theorem product_of_universal (h : Universal) : ProductBound := by
  intro X I J _ _ _ _ _ μ ρ σ ε he
  obtain ⟨m,hm,hb,he'⟩ := Limit.order (holevo_nn μ σ) he
  obtain ⟨p,hp,hi,ht⟩ := h μ ρ m hm
  refine ⟨p,hp,hi.trans ?_,fun T hT => (ht σ T hT).trans he'⟩
  exact (mul_le_mul_of_nonneg_right hb (holevo_nn μ ρ)).trans_eq (by ring)

theorem coupling_of_product (h : ProductBound) : CouplingTheorem := by
  refine ⟨1,zero_lt_one,?_⟩
  intro X I J _ _ _ _ μ ρ σ ε he _
  obtain ⟨p,hp,hi,ht⟩ := h μ ρ σ ε he
  refine ⟨p,hp,hi.trans ?_,ht⟩
  obtain ⟨j,_⟩ := (mean μ σ).spectrum.exists_pos
  have hj : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨j⟩
  have hσ := (holevo_le μ σ).trans
    (log_le_log hj (show (Fintype.card J:ℝ) ≤ 2*Fintype.card J by linarith only [hj]))
  have hρ := holevo_nn μ ρ
  rw [show 1/ε^2*(1+holevo μ ρ)*log (2*(Fintype.card J:ℝ)) =
    (1+holevo μ ρ)*log (2*(Fintype.card J:ℝ))/ε^2 by ring]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (le_add_of_nonneg_left zero_le_one) hσ (holevo_nn μ σ) (by positivity))
    (sq_nonneg _)

end LogRank.PPT

