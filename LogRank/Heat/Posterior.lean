module
public import LogRank.Heat.Laws

/-! Finite conditioning on an event or on a fiber of an observation. -/

@[expose] public section
noncomputable section
namespace LogRank
open Finset Real
open scoped Classical

namespace Entropy.Law
variable {Ω : Type} [Fintype Ω] (μ : Law Ω) (P : Ω → Prop)

def prob : ℝ := ∑ x, if P x then μ x else 0

theorem prob_E : μ.prob P = μ.E (fun x => if P x then 1 else 0) := by
  simp [prob,E,mul_ite]

theorem prob_nn : 0 ≤ μ.prob P :=
  sum_nonneg fun _ _ => by split; exact μ.nn _; exact le_rfl

theorem prob_le_one : μ.prob P ≤ 1 := by
  rw [prob_E]
  exact μ.E_le_of_forall_le fun _ _ => by split <;> simp

theorem prob_ge {x : Ω} (hx : P x) : μ x ≤ μ.prob P := by
  simpa only [prob,ite_eq_left hx] using
    single_le_sum (f := fun y => if P y then μ y else 0)
      (fun _ _ => by split; exact μ.nn _; exact le_rfl) (mem_univ x)

theorem prob_mono {P Q : Ω → Prop} (h : ∀ x, P x → Q x) : μ.prob P ≤ μ.prob Q := by
  refine sum_le_sum fun x _ => ?_
  by_cases hx : P x
  · rw [ite_eq_left hx,ite_eq_left (h _ hx)]
  rw [ite_eq_right hx]
  split; exact μ.nn _; exact le_rfl

theorem push_eq_prob {A : Type} [Fintype A] (Z : Ω → A) (a : A) :
    μ.push Z a = μ.prob (fun x => Z x = a) := by rw [prob_E,push_apply]

/-- Normalization on a positive event. The arbitrary zero-event value
is the reference law, and is never used on an observed fiber. -/
def condition : Law Ω := if h : 0 < μ.prob P then
    { mass := fun x => (if P x then μ x else 0) / μ.prob P
      nn := fun x => div_nonneg (by split; exact μ.nn _; exact le_rfl) h.le
      total := by rw [← sum_div]; exact div_self h.ne' }
  else μ

theorem condition_apply (h : 0 < μ.prob P) (x : Ω) :
    μ.condition P x = (if P x then μ x else 0) / μ.prob P := by
  rw [condition,dite_eq_left h]

theorem condition_pos_iff (h : 0 < μ.prob P) (x : Ω) :
    0 < μ.condition P x ↔ 0 < μ x ∧ P x := by
  rw [condition_apply _ _ h]
  by_cases hx : P x
  · rw [ite_eq_left hx,div_pos_iff_of_pos_right h,and_iff_left hx]
  simp [hx]

theorem E_condition (h : 0 < μ.prob P) (f : Ω → ℝ) :
    (μ.condition P).E f = μ.E (fun x => if P x then f x else 0) / μ.prob P := by
  simp only [E,condition_apply _ _ h,ite_mul,mul_ite,zero_mul,mul_zero,div_mul_eq_mul_div,
    ← sum_div]

theorem condition_dom (h : 0 < μ.prob P) (x : Ω) :
    μ.condition P x ≤ (μ.prob P)⁻¹ * μ x := by
  rw [condition_apply _ _ h,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr h.le)
  split; exact le_rfl; exact μ.nn _

end Entropy.Law

namespace Heat
open Entropy Entropy.Law
variable {Ω B A : Type} [Fintype Ω] (μ : Law Ω) (F : Ω → B)

/-- Law on the observed fiber through x. -/
def posterior (x : Ω) : Law Ω := μ.condition (fun y => F y = F x)

theorem fiber_pos {x : Ω} (hx : 0 < μ x) : 0 < μ.prob (fun y => F y = F x) :=
  hx.trans_le (μ.prob_ge _ rfl)

theorem posterior_apply {x : Ω} (hx : 0 < μ x) (y : Ω) :
    posterior μ F x y = (if F y = F x then μ y else 0) / μ.prob (fun z => F z = F x) :=
  μ.condition_apply _ (fiber_pos μ F hx) _

theorem posterior_eq {x y : Ω} (h : F x = F y) : posterior μ F x = posterior μ F y := by
  unfold posterior
  rw [h]

theorem posterior_pos_iff {x : Ω} (hx : 0 < μ x) (y : Ω) :
    0 < posterior μ F x y ↔ 0 < μ y ∧ F y = F x :=
  μ.condition_pos_iff _ (fiber_pos μ F hx) _

theorem posterior_self {x : Ω} (hx : 0 < μ x) : 0 < posterior μ F x x :=
  (posterior_pos_iff μ F hx x).mpr ⟨hx,rfl⟩

theorem balance (x y : Ω) : μ x * posterior μ F x y = μ y * posterior μ F y x := by
  rcases (μ.nn x).eq_or_lt with hx|hx
  · rw [← hx,zero_mul]
    rcases (μ.nn y).eq_or_lt with hy|hy
    · rw [← hy,zero_mul]
    rw [posterior_apply μ F hy,← hx,ite_self,zero_div,mul_zero]
  rw [posterior_apply μ F hx]
  rcases (μ.nn y).eq_or_lt with hy|hy
  · rw [← hy,ite_self,zero_div,mul_zero,zero_mul]
  rw [posterior_apply μ F hy]
  by_cases he : F x = F y
  · rw [ite_eq_left he.symm,ite_eq_left he,he,mul_div_assoc',mul_div_assoc',mul_comm (μ x)]
  simp [he,Ne.symm he]

theorem E_swap (f : Ω → Ω → ℝ) :
    μ.E (fun x => (posterior μ F x).E (f x)) =
      μ.E (fun y => (posterior μ F y).E (fun x => f x y)) := by
  simp only [E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by
    rw [← mul_assoc,balance,mul_assoc]

theorem E_posterior (f : Ω → ℝ) :
    μ.E (fun x => (posterior μ F x).E f) = μ.E f := by
  rw [E_swap μ F (fun _ => f)]
  simp only [E_const]

theorem E_fiber (f : Ω → Ω → ℝ)
    (hf : ∀ x y, 0 < μ x → 0 < μ y → F x = F y → f x y = f y y) :
    μ.E (fun x => (posterior μ F x).E (f x)) = μ.E (fun y => f y y) := by
  rw [← E_posterior μ F (fun y => f y y)]
  refine μ.E_congr fun x hx => (posterior μ F x).E_congr fun y hy => ?_
  obtain ⟨hy,he⟩ := (posterior_pos_iff μ F hx y).mp hy
  exact hf x y hx hy he.symm

variable [Fintype A] (Z : Ω → A)

/-- Self-information of the realized outcome given F. -/
def surprise (x : Ω) : ℝ := -log ((posterior μ F x).push Z (Z x))

def condH : ℝ := μ.E (surprise μ F Z)

def truncH (L : ℝ) : ℝ := μ.E (fun x => min (surprise μ F Z x) L)

theorem observation_pos {x : Ω} (hx : 0 < μ x) : 0 < (posterior μ F x).push Z (Z x) :=
  (posterior_self μ F hx).trans_le ((posterior μ F x).le_push Z x)

theorem surprise_nn (x : Ω) : 0 ≤ surprise μ F Z x :=
  neg_nonneg.mpr (log_nonpos (Law.nn _ _) (Law.le_one _ _))

theorem condH_nn : 0 ≤ condH μ F Z := μ.E_nonneg (surprise_nn μ F Z)

theorem condH_eq : condH μ F Z = μ.E (fun x => ((posterior μ F x).push Z).H) := by
  unfold condH surprise H
  simp_rw [E_push,← E_neg]
  exact (E_fiber μ F (fun x y => -log ((posterior μ F x).push Z (Z y)))
    (fun x y _ _ he => by rw [posterior_eq μ F he])).symm

end Heat
end LogRank
