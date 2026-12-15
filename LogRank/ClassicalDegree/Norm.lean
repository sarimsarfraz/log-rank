module
public import LogRank.ClassicalDegree.Fixed

/-!
# A hyperbolic pair for the standard Hermitian form

For a nontrivial involution on a finite field, the norm map is
surjective onto the fixed units. The argument uses the elementary
quadratic Hilbert 90 identity and two counts of the group of units.
-/

@[expose] public section
noncomputable section
namespace LogRank.ClassicalDegree
open Subgroup Real
open scoped Classical Matrix MatrixGroups commutatorElement

variable {n t F ι : Type} [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t]
  [Field F] [Fintype ι] [DecidableEq ι]



def normHom (σ : F →+* F) : Fˣ →* Fˣ := MonoidHom.id _ * Units.map σ.toMonoidHom

def ratioHom (σ : F →+* F) : Fˣ →* Fˣ := MonoidHom.id _ / Units.map σ.toMonoidHom

variable {σ : F →+* F} (hs : Function.Involutive σ) (hn : σ ≠ RingHom.id F)

lemma ratio_eq (u v : Fˣ) : ratioHom σ u = v ↔ (u:F) = (v:F) * σ (u:F) := by
  change u / Units.map σ.toMonoidHom u = v ↔ _
  constructor
  · intro h
    have he := div_mul_cancel u (Units.map σ.toMonoidHom u)
    rw [h] at he
    exact congrArg Units.val he.symm
  intro h
  apply mul_right_cancel (b := Units.map σ.toMonoidHom u)
  rw [div_mul_cancel]
  exact Units.ext h

lemma norm_eq (u v : Fˣ) : normHom σ u = v ↔ (u:F) * σ (u:F) = (v:F) :=
  ⟨fun h => congrArg Units.val h,fun h => Units.ext h⟩

include hs

lemma norm_fixed : (normHom σ).range ≤ (ratioHom σ).ker := by
  rintro _ ⟨u,rfl⟩
  rw [MonoidHom.mem_ker,ratio_eq]
  change (u:F) * σ (u:F) = 1 * σ ((u:F) * σ (u:F))
  rw [map_mul,hs,one_mul,mul_comm]

lemma ratio_norm : (ratioHom σ).range ≤ (normHom σ).ker := by
  rintro _ ⟨u,rfl⟩
  have h := (ratio_eq (σ := σ) u (ratioHom σ u)).mp rfl
  rw [MonoidHom.mem_ker,norm_eq]
  apply mul_right_cancel₀ (Units.ne_zero u)
  have hy := congrArg σ h
  rw [map_mul,hs] at hy
  rw [mul_assoc,← hy,← h,Units.val_one,one_mul]

include hn

lemma ratio_range : (ratioHom σ).range = (normHom σ).ker := by
  apply le_antisymm (ratio_norm hs)
  intro v hv
  rw [MonoidHom.mem_ker,norm_eq,Units.val_one] at hv
  by_cases h : (v:F) = -1
  · obtain ⟨x,hx⟩ := moved hn
    refine ⟨Units.mk0 (σ x - x) (sub_ne_zero.mpr hx), (ratio_eq _ _).mpr ?_⟩
    change σ x - x = (v:F) * σ (σ x - x)
    rw [h,map_sub,hs,neg_one_mul,neg_sub]
  refine ⟨Units.mk0 ((v:F) + 1) (mt eq_neg_of_add_eq_zero_left h), (ratio_eq _ _).mpr ?_⟩
  change (v:F) + 1 = (v:F) * σ ((v:F) + 1)
  rw [map_add,map_one,mul_add,hv,mul_one,add_comm]

lemma norm_range [Finite F] : (normHom σ).range = (ratioHom σ).ker := by
  apply eq_of_le_of_card_ge (norm_fixed hs)
  apply le_of_eq
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := (ratioHom σ).range))
  rw [Nat.mul_comm,card_ker_mul_card_range,ratio_range hs hn,card_ker_mul_card_range]

lemma norm_pair [Finite F] : ∃ d e : F, e ≠ d ∧ σ d * d = -1 ∧ σ e * e = -1 := by
  have h : (-1 : Fˣ) ∈ (normHom σ).range := by
    rw [norm_range hs hn,MonoidHom.mem_ker,ratio_eq]
    change (-1 : F) = 1 * σ (-1)
    rw [map_neg,map_one,one_mul]
  obtain ⟨d,hd⟩ := h
  obtain ⟨x,hx⟩ := moved hn
  have hz : x ≠ 0 := fun h => hx (by rw [h,map_zero])
  let u := Units.mk0 x hz
  have hi : ratioHom σ u ≠ 1 := by
    rw [Ne,ratio_eq,Units.val_one,one_mul]
    exact Ne.symm hx
  let e := d * ratioHom σ u
  have he : normHom σ e = -1 := by
    have hr : ratioHom σ u ∈ (normHom σ).ker := ratio_norm hs ⟨u,rfl⟩
    unfold e
    rw [map_mul,hd,MonoidHom.mem_ker.mp hr,mul_one]
  refine ⟨d,e,fun h => hi (mul_left_cancel (show d * ratioHom σ u = d * 1 by
    rw [mul_one]; exact Units.ext h)),?_,?_⟩
  · rw [mul_comm]
    exact (norm_eq _ _).mp hd
  rw [mul_comm]
  exact (norm_eq _ _).mp he

end LogRank.ClassicalDegree
