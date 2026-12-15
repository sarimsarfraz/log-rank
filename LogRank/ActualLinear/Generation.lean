module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.GroupTheory.IsPerfect

/-!
# Elementary generation and perfectness of the special linear group
-/

@[expose] public section
noncomputable section
namespace LogRank.ActualLinear
open Matrix.SpecialLinearGroup Subgroup Finset
open scoped Classical Matrix MatrixGroups commutatorElement

variable {n F : Type} [Fintype n] [DecidableEq n] [Field F]

/-- The diagonal change of two coordinates is a product of six elementary
transvections, in all characteristics. -/
lemma pair_decomposition {i j : n} (hij : i ≠ j) (a : F) (ha : a ≠ 0) :
    diag2n hij a ha =
      transvection hij a * transvection hij.symm (-a⁻¹) * transvection hij a *
      transvection hij (-1) * transvection hij.symm 1 * transvection hij (-1) := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul,diag2n_coe,transvection_coe,Matrix.add_mul,Matrix.mul_add,
    Matrix.mul_one,Matrix.one_mul,add_zero,
    Matrix.single_mul_single_same,Matrix.single_mul_single_of_ne _ _ _ _ hij,
    Matrix.single_mul_single_of_ne _ _ _ _ hij.symm]
  ext k l
  simp only [Matrix.add_apply,Matrix.diagonal_apply,Matrix.single_apply,Matrix.one_apply]
  by_cases hk : k = i <;> by_cases hk' : k = j <;> by_cases hl : l = i <;>
    by_cases hl' : l = j <;> simp_all [eq_comm]

/-- All transvections, over the whole field, suffice to generate SL. -/
theorem generate [Nontrivial n] (H : Subgroup (Matrix.SpecialLinearGroup n F))
    (h : ∀ (i j : n) (hij : i ≠ j) (a : F), transvection hij a ∈ H) : H = ⊤ := by
  apply top_unique
  intro M _
  refine diagonal_transvection_induction' (fun g => g ∈ H) M ?_ h
    (fun _ _ => H.mul_mem)
  intro i j hij a ha
  rw [pair_decomposition hij a ha]
  repeat' first | apply H.mul_mem | exact h _ _ _ _


lemma elementary_commutator {i j k : n} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j)
    (a : F) :
    ⁅transvection hik a,transvection hkj 1⁆ = transvection hij a := by
  have h : transvection hik a * transvection hkj 1 =
      transvection hij a * transvection hkj 1 * transvection hik a := by
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul,transvection_coe,
      Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,
      Matrix.single_mul_single_same,Matrix.single_mul_single_of_ne _ _ _ _ hkj.symm,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,mul_one,add_zero]
    abel
  rw [commutatorElement_def,h,mul_inv_cancel_right,mul_inv_cancel_right]

theorem sl_perfect (hn : 3 ≤ Fintype.card n) : Group.IsPerfect (Matrix.SpecialLinearGroup n F) := by
  have : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨generate _ ?_⟩
  intro i j hij a
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {i,j}) (t := univ) (by simp [hij]; omega)
  have hki : k ≠ i ∧ k ≠ j := by simpa using hk
  rw [← elementary_commutator hij hki.1.symm hki.2 a]
  exact commutator_mem_commutator (mem_top _) (mem_top _)

end LogRank.ActualLinear
