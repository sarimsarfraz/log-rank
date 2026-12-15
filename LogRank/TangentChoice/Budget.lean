module
public import LogRank.TangentChoice.Schedule
public import LogRank.TangentChoice.Length
public import LogRank.TangentCuts.Main

/-! Checking every spectral cut and the charge at a single recurrence step. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Real
open TangentStates (exponent)

namespace Schedule
variable {I : Type} [Fintype I] {C r k F : ℝ} {n p N L Lr : ℕ}
    (h : Schedule I C r k F n p N L Lr)
include h

theorem budget {t j m : ℕ} (ht : t ≤ N) (hj : stride ≤ j) (hj' : j < jump stride)
    (hm : 0 < m) (hm' : m < (100*n)^(jump stride ^ t)) :
    let i := jump stride ^ t
    let S := (((100*n)^i:ℕ):ℝ)
    Budget I m ((100*n)^(j*i)) p 1200 n S k (k^(1/100000:ℝ)) C r (allowance S t) L Lr := by
  intro i S
  have v := h.levels
  have w := h.span ht
  have hp := (h.size ht).logdim
  have ha : (m:ℝ)+1 ≤ S := by
    unfold S
    exact_mod_cast (show m+1 ≤ (100*n)^i from hm')
  have hy := (log_power h.large (Nat.one_le_pow t _ (jump_pos stride))).2
  have hf := w.fee v t
  have he := exponent_ge v.dimension
  have h₀ : 0 < log S := w.y_pos
  refine ⟨w.scale,ha,v.order,by unfold bandWidth; positivity,w.width_le v,
    w.cost_le v.bounded,hf.1,hf.2,?_,w.room,h.dim,?_,?_,?_,?_⟩
  · apply w.fits
    push_cast
    linarith only [v.bounded,v.large]
  · rw [power_swap]
    exact w.long hj
  · rw [power_swap]
    exact w.short hj'
  · intro u hu _
    exact soft_choice h.large hu w.scale hy
  · intro u hu hu'
    exact cut_budget hm ha v.order hu hu' h.const h.cap v.dimension v.ratio v.bounded
      v.large w.first w.scale w.base w.second h.d_one hp h.bound

lemma charge_bound {t : ℕ} (ht : t ≤ N) :
    let i := jump stride ^ t
    let S := (((100*n)^i:ℕ):ℝ)
    2*toll S (allowance S t) + 2*(log (2*(meanLimit r S+1))+7) ≤ charge (100*n) i t := by
  intro i S
  apply ((h.span ht).payment h.levels t).trans
  unfold charge i
  rw [Nat.cast_pow,log_pow,mul_assoc]

end Schedule
end LogRank.TangentArity.Cut
