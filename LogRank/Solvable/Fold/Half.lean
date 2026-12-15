module
public import LogRank.Solvable.Fold.Critical
public import LogRank.Solvable.Fold.Normal
public import LogRank.UnitaryBasis

/-! Subnormal restriction and transitivity of constituent occurrence. -/
@[expose] public section
noncomputable section
namespace LogRank.GroupEntropy
open Interaction.Clifford Module Finset Subgroup
open scoped ComplexConjugate Matrix Classical

variable {G ι A : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] [Fintype A]

namespace Table
variable {T K : Subgroup G} {L : Subgroup T}

def nestedInclusion (h : K ≤ L.map T.subtype) : K →* L where
  toFun k := ⟨⟨k,(h.trans (map_subtype_le _)) k.property⟩,by
    obtain ⟨x,hx,he⟩ := mem_map.mp (h k.property)
    have hx' : x = (⟨k,(h.trans (map_subtype_le _)) k.property⟩ : T) := Subtype.ext he
    exact hx' ▸ hx⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def along (U : URep L ι) (h : K ≤ L.map T.subtype) : URep K ι where
  mat := U.mat.comp (nestedInclusion h)
  inv k := by
    change U.mat (nestedInclusion h k⁻¹) = _
    rw [map_inv,U.inv]
    rfl

variable {B : Type} [Fintype B] (P : Table L A) (Q : Table K B)

theorem nested_occurrence (U : URep G ι) {b : B} (hb : b ∈ types Q U)
    (h : K ≤ L.map T.subtype) :
    ∃ a ∈ types P (U.restrict T), b ∈ occurs Q (along (P.rep a) h) := by
  let V := (U.restrict T).restrict L
  have he (k : K) : (U.restrict K).chi k =
      ∑ a, (P.multiplicity V a:ℂ) * (along (P.rep a) h).chi k :=
    congrFun (P.decompose V) (nestedInclusion h k)
  have hh : (∑ k : K, (U.restrict K).chi k * conj ((Q.rep b).chi k)) ≠ 0 := by
    rw [URep.char_inner]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr ((mem_types Q U b).mp hb).ne')
  by_contra! hn
  apply hh
  simp_rw [he,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_eq_zero
  intro a _
  rw [← mul_sum,URep.char_inner]
  by_cases ha : a ∈ types P (U.restrict T)
  · have hz : Q.multiplicity (along (P.rep a) h) b = 0 :=
      Nat.eq_zero_of_not_pos fun hp => hn a ha ((mem_occurs _ _ _).mpr hp)
    rw [multiplicity] at hz
    rw [hz,Nat.cast_zero,mul_zero,mul_zero]
  have hz : P.multiplicity V a = 0 :=
    Nat.eq_zero_of_not_pos fun hp => ha ((mem_types _ _ _).mpr hp)
  rw [hz,Nat.cast_zero,zero_mul]

/-- At any subnormal subgroup where an irreducible splits, every label
of its restriction has degree at most half the original degree. -/
theorem subnormal_dim_half (U : URep G ι) [Nonempty ι] (hU : U.Scalar)
    (hk : K.IsSubnormal) (hs : ¬ (U.restrict K).Scalar) {b : B} (hb : b ∈ types Q U) :
    2 * Q.dim b ≤ Fintype.card ι := by
  have ht : (U.restrict ⊤).Scalar := by
    intro M hM
    apply hU
    rw [URep.mem_inter_iff] at hM ⊢
    exact fun g => hM ⟨g,Subgroup.mem_top _⟩
  obtain ⟨T,L,hn,h,hg,hbad⟩ := URep.first_bad hk hs ⊤ le_top ht
  let _ : L.Normal := hn
  let P := unitaryTable L
  obtain ⟨a,ha,ha'⟩ := nested_occurrence P Q U hb h
  have hi := Interaction.Clifford.dim_le Q _ ha'
  rw [Fintype.card_fin] at hi
  exact (Nat.mul_le_mul_left 2 hi).trans (P.normal_dim_half (U.restrict T) hg hbad ha)

end Table
end LogRank.GroupEntropy
