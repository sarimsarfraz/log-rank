module

public import LogRank.GroupEntropy.Equivalent
public import LogRank.UnitaryBasis.Characters

/-!
# Constituents of unitary matrix representations

An occurrence means positive intertwiner dimension. The sum of
multiplicities times degrees is the original dimension. In particular
the set of distinct constituents has at most that many elements.
-/
@[expose] public section
noncomputable section
namespace LogRank.Interaction.Clifford
open GroupEntropy Finset
open scoped Matrix ComplexConjugate Classical

variable {G A ι : Type} [Group G] [Fintype G] [Fintype A] [Fintype ι] [DecidableEq ι]

section Constituents
variable (P : Table G A) (U : URep G ι)

def occurs : Finset A := univ.filter fun a => 0 < P.multiplicity U a

@[simp] theorem mem_occurs (a : A) : a ∈ occurs P U ↔ 0 < P.multiplicity U a := by
  simp [occurs]

theorem inter_exists {a : A} (ha : a ∈ occurs P U) :
    ∃ M ∈ U.inter (P.rep a), M ≠ 0 := by
  rw [mem_occurs, Table.multiplicity] at ha
  exact (Submodule.ne_bot_iff _).mp fun he => ha.ne' (Submodule.finrank_eq_zero.mpr he)

theorem dimension_sum : ∑ a, P.multiplicity U a * P.dim a = Fintype.card ι := by
  have he := congrFun (P.decompose U) 1
  simp only [URep.chi_one,Table.combine,P.chi_one] at he
  exact_mod_cast he.symm

theorem occurs_card : (occurs P U).card ≤ Fintype.card ι := by
  calc
    _ = ∑ _a ∈ occurs P U, 1 := by simp
    _ ≤ ∑ a ∈ occurs P U, P.multiplicity U a * P.dim a :=
      sum_le_sum fun a ha => Nat.one_le_iff_ne_zero.mpr
        (mul_ne_zero ((mem_occurs P U a).mp ha).ne' (Nat.one_le_iff_ne_zero.mp (P.pos a)))
    _ ≤ ∑ a, P.multiplicity U a * P.dim a :=
      sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = _ := dimension_sum P U

theorem dim_le {a : A} (ha : a ∈ occurs P U) : P.dim a ≤ Fintype.card ι := by
  rw [← dimension_sum P U]
  exact (Nat.le_mul_of_pos_left _ ((mem_occurs P U a).mp ha)).trans
    (single_le_sum (fun b _ => Nat.zero_le (P.multiplicity U b * P.dim b)) (mem_univ a))

theorem occurs_nonempty [Nonempty ι] : (occurs P U).Nonempty := by
  by_contra hn
  have he (a : A) : P.multiplicity U a = 0 :=
    Nat.eq_zero_of_le_zero (le_of_not_gt fun h => hn ⟨a,(mem_occurs P U a).mpr h⟩)
  have hh := dimension_sum P U
  simp only [he,zero_mul,sum_const_zero] at hh
  exact Fintype.card_ne_zero hh.symm

theorem exists_label (he : ∑ g, U.chi g * conj (U.chi g) = (Fintype.card G : ℂ)) :
    ∃ a : A, P.chi a = U.chi := by
  have h : (occurs P U).Nonempty := by
    by_contra hn
    have hm (a : A) : P.multiplicity U a = 0 :=
      Nat.eq_zero_of_le_zero (le_of_not_gt fun h => hn ⟨a,(mem_occurs P U a).mpr h⟩)
    rw [P.energy] at he
    simp only [hm,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),sum_const_zero,mul_zero] at he
    exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card G:ℂ) ≠ 0) he.symm
  obtain ⟨a,ha⟩ := h
  exact ⟨a,(P.constituent U he ((mem_occurs P U a).mp ha)).symm⟩

theorem scalar (a : A) : (P.rep a).Scalar :=
  fun M hM => P.schur a M hM

end Constituents

variable {H : Subgroup G} (P : Table H A) (U : URep G ι)

def types : Finset A := occurs P (U.restrict H)

@[simp] theorem mem_types (a : A) : a ∈ types P U ↔ 0 < P.multiplicity (U.restrict H) a :=
  mem_occurs _ _ _

theorem types_card : (types P U).card ≤ Fintype.card ι :=
  occurs_card _ _

theorem type_dim_le {a : A} (ha : a ∈ types P U) : P.dim a ≤ Fintype.card ι :=
  dim_le P (U.restrict H) ha

theorem types_nonempty [Nonempty ι] : (types P U).Nonempty :=
  occurs_nonempty _ _

omit [Fintype G] in
abbrev conjH (H : Subgroup G) [H.Normal] : G →* MulAut H := MulAut.conjNormal

omit [Fintype G] in
@[simp] theorem conjH_apply (H : Subgroup G) [H.Normal] (g : G) (h : H) :
    (conjH H g h : G) = g * h * g⁻¹ := MulAut.conjNormal_apply _ _

end LogRank.Interaction.Clifford
