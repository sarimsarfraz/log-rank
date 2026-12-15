module
public import LogRank.Interaction.Clifford.Transitive

/-! A reducible restriction to a normal subgroup halves every constituent degree. -/
@[expose] public section
noncomputable section
namespace LogRank.GroupEntropy
open Interaction.Clifford Module Finset
open scoped ComplexConjugate Matrix Classical

variable {G ι A : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] [Fintype A]

theorem URep.Scalar.energy [Nonempty ι] {U : URep G ι} (hU : U.Scalar) :
    ∑ g, U.chi g * conj (U.chi g) = (Fintype.card G:ℂ) := by
  rw [U.char_inner,hU.inter_self,Nat.cast_one,mul_one]

theorem URep.scalar_of_energy [Nonempty ι] {U : URep G ι}
    (h : ∑ g, U.chi g * conj (U.chi g) = (Fintype.card G:ℂ)) : U.Scalar := by
  rw [U.char_inner] at h
  have hd : finrank ℂ (U.inter U) = 1 := by
    have hG : (Fintype.card G:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact_mod_cast (mul_left_cancel₀ hG (h.trans (mul_one _).symm))
  have he : Submodule.span ℂ {(1 : Matrix ι ι ℂ)} = U.inter U := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le,Set.singleton_subset_iff]
      change (1 : Matrix ι ι ℂ) ∈ U.inter U
      rw [U.mem_inter_iff]
      simp
    rw [finrank_span_singleton one_ne_zero,hd]
  intro M hM
  rw [← he,Submodule.mem_span_singleton] at hM
  exact ⟨hM.choose,hM.choose_spec.symm⟩

theorem Table.normal_dim_half {H : Subgroup G} [H.Normal]
    (P : Table H A) (U : URep G ι) [Nonempty ι] (hU : U.Scalar)
    (hb : ¬ (U.restrict H).Scalar) {a : A} (ha : a ∈ types P U) :
    2 * P.dim a ≤ Fintype.card ι := by
  let V := U.restrict H
  have hm : 0 < P.multiplicity V a := (mem_types P U a).mp ha
  have hdim : Fintype.card ι = (∑ b, P.multiplicity V b) * P.dim a := by
    rw [← dimension_sum P V,sum_mul]
    apply sum_congr rfl
    intro b _
    by_cases ht : b ∈ types P U
    · obtain ⟨g,rfl⟩ := transitive_full P U hU ha ht
      rw [dim_act]
    have hz : P.multiplicity V b = 0 :=
      Nat.eq_zero_of_not_pos fun h => ht ((mem_types P U b).mpr h)
    rw [hz,zero_mul,zero_mul]
  rw [hdim]
  apply Nat.mul_le_mul_right
  by_contra! hn
  have he : (∑ b, P.multiplicity V b) = 1 := by
    have h := hm.trans_le (single_le_sum (f := P.multiplicity V)
      (fun _ _ => Nat.zero_le _) (mem_univ a))
    omega
  have he' (b) : P.multiplicity V b ≤ 1 := by
    rw [← he]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ b)
  have hs (b) : (P.multiplicity V b:ℂ)^2 = (P.multiplicity V b:ℂ) := by
    rcases (he' b).eq_or_lt with h|h
    · simp [h]
    simp [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)]
  apply hb
  apply URep.scalar_of_energy
  rw [P.energy V]
  simp_rw [hs]
  rw [← Nat.cast_sum,he,Nat.cast_one,mul_one]

end LogRank.GroupEntropy
