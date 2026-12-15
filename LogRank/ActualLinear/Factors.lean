module

public import LogRank.ActualLinear.Field
public import LogRank.SimpleDegree.Size
public import LogRank.Alphabet.Closure
public import LogRank.LinearSpec
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The actual nonabelian composition factors of finite linear groups
-/

@[expose] public section
noncomputable section
namespace LogRank.ActualLinear
open Matrix.SpecialLinearGroup Subgroup Finset
open scoped Classical Matrix MatrixGroups commutatorElement

variable {n F : Type} [Fintype n] [DecidableEq n] [Field F]

lemma tiny {G : Type} [Group G] [Finite G] (h : Nat.card G ≤ 81) :
    OnFactors G ListedFactor := by
  intro H _ S _ _ _ p hp
  refine Or.inr (Or.inr (Or.inr ?_))
  have hs := ((Nat.card_le_card_of_surjective p hp).trans H.card_le_card_group).trans h
  exact (Real.log_le_self (Nat.cast_nonneg (Nat.card S))).trans
    ((Nat.cast_le.mpr hs).trans (by norm_num))

lemma rank_zero_or_one [Subsingleton n] :
    IsMulCommutative (Matrix.SpecialLinearGroup n F) := by
  refine ⟨⟨fun A B => Subtype.ext (Matrix.ext fun i j => ?_)⟩⟩
  have : Unique n := ⟨⟨i⟩,fun _ => Subsingleton.elim _ _⟩
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fintype.sum_unique,
    Subsingleton.elim i default,Subsingleton.elim j default,mul_comm]

variable (F) [Finite F]

theorem listed_sl_fin (m : ℕ) : OnFactors (SL(m,F)) ListedFactor := by
  rcases le_or_gt 2 m with hm|hm
  · have : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp
      (by rw [Fintype.card_fin]; exact hm)
    by_cases ht : m < 3 ∧ Nat.card F < 4
    · apply tiny
      refine SimpleDegree.sl_size.trans ?_
      rw [Fintype.card_fin,show m = 2 by omega]
      exact (Nat.pow_le_pow_left (by omega : Nat.card F ≤ 3) _).trans (by norm_num)
    have : IsSimpleGroup (PSL(m,F)) := by
      rcases le_or_gt 3 m with hn|hn
      · exact psl_simple (by rw [Fintype.card_fin]; exact hn)
      exact psl_simple_field (by omega)
    refine OnFactors.normal (center (SL(m,F))) OnFactors.of_solvable ?_
    exact OnFactors.of_simple (G := PSL(m,F)) (fun _ _ e =>
      Or.inr (Or.inl ⟨F,inferInstance,inferInstance,m,hm,⟨e.symm⟩⟩))
  have : Subsingleton (Fin m) := Fintype.card_le_one_iff_subsingleton.mp
    (by rw [Fintype.card_fin]; omega)
  have := rank_zero_or_one (n := Fin m) (F := F)
  exact OnFactors.of_solvable

variable (n)

theorem listed_sl : OnFactors (Matrix.SpecialLinearGroup n F) ListedFactor := by
  let e := (Matrix.SpecialLinearGroup.reindex F (Fintype.equivFin n)).symm
  exact (listed_sl_fin F _).of_surjective e.toMonoidHom e.surjective

theorem listed_psl : OnFactors (Matrix.ProjectiveSpecialLinearGroup n F) ListedFactor :=
  (listed_sl n F).of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)

theorem listed_gl : OnFactors (GL n F) ListedFactor := by
  let p : GL n F →* Fˣ := Matrix.GeneralLinearGroup.det
  refine OnFactors.extension p.rangeRestrict p.rangeRestrict_surjective ?_ OnFactors.of_solvable
  rw [MonoidHom.ker_rangeRestrict]
  exact (listed_sl n F).of_surjective toGLKerEquiv.toMonoidHom toGLKerEquiv.surjective

theorem listed_pgl : OnFactors (GL n F ⧸ center (GL n F)) ListedFactor :=
  (listed_gl n F).of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)

/-- This covers all determinant restrictions, and their arbitrary quotients. -/
theorem listed_intermediate (H : Subgroup (GL n F)) (h : toGL.range ≤ H) :
    OnFactors H ListedFactor := by
  rw [range_toGL_eq_ker_det] at h
  have ht : _root_.commutator (GL n F) ≤ H :=
    (Group.Abelianization.commutator_le_ker _).trans h
  have hn : H.Normal := by
    constructor
    intro x hx g
    have he : ⁅g,x⁆ * x = g*x*g⁻¹ := by rw [commutatorElement_def,inv_mul_cancel_right]
    exact he ▸ H.mul_mem (ht (commutator_mem_commutator (mem_top _) (mem_top _))) hx
  exact (listed_gl n F).subnormal hn.isSubnormal

#print axioms listed_gl
#print axioms listed_sl
#print axioms listed_psl
#print axioms listed_pgl
#print axioms listed_intermediate

end LogRank.ActualLinear
