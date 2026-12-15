module

public import LogRank.TangentBridge.Parameters

/-!
# Communication and arbitrary joint laws from tangent rectangles
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentBridge
open Entropy Fractional PowersPeel ScaleBridge TangentBalance
open Finset Matrix Real ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {N : ℕ} {t : ℝ}

lemma log_rank_lower (r : ℕ) : 1/2 ≤ log (2+(r:ℝ)) := by
  have h : 1/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
    rw [log_div one_ne_zero (by norm_num),log_one] at h
    linarith
  exact h.trans (log_le_log (by norm_num) (by simp))

/-- The same parameters apply to every submatrix of the given input. -/
theorem boxes (h : Rectangles N) (r : ℕ) (ht : t = log (2+(r:ℝ))) :
    Boxes (r+1) (ScaleBalance.charge (budget N t) (2+(r:ℝ)) + 4) := by
  have h₀ : 1/2 ≤ t := ht.symm ▸ log_rank_lower r
  have hk := (budget_large N h₀).1
  have hd := dimension N h₀
  rw [show exp t = 2+(r:ℝ) from ht ▸ exp_log (by positivity)] at hd
  intro X Y _ _ M p q hr hm
  apply h (by linarith only [hk]) (width_ge N t) (degree_budget N h₀) hd hm _ p q
  have hh : (M.rank:ℝ) ≤ ((r+1+1:ℕ):ℝ) := Nat.cast_le.mpr hr
  push_cast at hh
  linarith only [hh]

/-- The saving and coefficient are explicit functions of the exponent
in the rectangle threshold. The estimate includes rank zero. -/
theorem protocol_cost (h : Rectangles N) {X Y : Type} [Fintype X] [Fintype Y]
    (g : Bool → ℝ) (hg : Function.Injective g) (f : X → Y → Bool) :
    let r := (Matrix.of fun x y => g (f x y)).rank
    ∃ d : ℕ, Protocol f d ∧ (d:ℝ) ≤ tangentRate (5*coefficient N) (saving N) r := by
  intro r
  let t := log (2+(r:ℝ))
  have h₀ : 1/2 ≤ t := log_rank_lower r
  obtain ⟨hK,hk⟩ := budget_large N h₀
  have hp : 0 ≤ ScaleBalance.charge (budget N t) (2+(r:ℝ)) + 4 := by
    have ht : 0 ≤ t := by linarith
    have hh : 0 ≤ budget N t := by linarith
    change 0 ≤ budget N t * t + budget N t/2 + 1 + 4
    positivity
  obtain ⟨d,hd,hc⟩ := ScaleBridge.protocol (boxes h r (show t = _ from rfl)) hg
    (by omega) hp f (Nat.le_succ _)
  refine ⟨d,hd,(hc.trans (ScaleBridge.protocol_cost r rfl hK hk)).trans_eq ?_⟩
  rw [budget,← exp_nat_mul,← mul_assoc]
  push_cast
  rfl

theorem bound (h : ∃ N, Rectangles N) : TangentBound := by
  obtain ⟨N,hN⟩ := h
  exact ⟨5*coefficient N,saving N,mul_pos (by norm_num) (coefficient_pos N),
    saving_pos N,saving_lt N,fun g hg f => by
      obtain ⟨d,hd,hc⟩ := protocol_cost hN g hg f
      exact ⟨⟨d,hd,hc⟩,hd.joint hc⟩⟩

#print axioms bound

end LogRank.TangentBridge
