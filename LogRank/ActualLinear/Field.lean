module

public import LogRank.ActualLinear.Simple
public import LogRank.SimpleDegree.Torus

/-!
# Simplicity in dimension two and larger when the field has at least four elements
-/

@[expose] public section
noncomputable section
namespace LogRank.ActualLinear
open Matrix.SpecialLinearGroup Subgroup Finset
open scoped Classical Matrix MatrixGroups commutatorElement

variable {n F : Type} [Fintype n] [DecidableEq n] [Field F]

lemma torus_commutator {i j : n} (hij : i ≠ j) (a : F) (ha : a ≠ 0)
    (b : F) :
    ⁅(diag2n hij.symm a ha)⁻¹,transvection hij b⁆ =
      transvection hij ((a^2-1)*b) := by
  rw [commutatorElement_def,inv_inv,mul_assoc (diag2n _ _ _)⁻¹,
    SimpleDegree.torus_move hij a ha b,inv_mul_cancel_left,
    transvection_inv,← transvection_add,sub_mul,one_mul,sub_eq_add_neg]

theorem sl_perfect_field [Nontrivial n] (hq : 4 ≤ Nat.card F) :
    Group.IsPerfect (Matrix.SpecialLinearGroup n F) := by
  have : Finite F := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card F)).2
  let _ := Fintype.ofFinite F
  have ht : ({0,1,-1} : Finset F).card < (univ : Finset F).card := by
    rw [Nat.card_eq_fintype_card] at hq
    rw [card_univ]
    exact lt_of_le_of_lt (card_insert_le _ _) (by
      have h := card_insert_le (1:F) {(-1:F)}
      rw [card_singleton] at h
      omega)
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card ht
  have hh : a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1 := by simpa using ha
  have hs : a^2-1 ≠ 0 := sub_ne_zero.mpr (fun h =>
    (sq_eq_one_iff.mp h).elim hh.2.1 hh.2.2)
  refine ⟨generate _ ?_⟩
  intro i j hij b
  have hm := torus_commutator hij a hh.1 (b / (a^2-1))
  rw [mul_div_cancel₀ _ hs] at hm
  rw [← hm]
  exact commutator_mem_commutator (mem_top _) (mem_top _)

theorem psl_simple_field [Nontrivial n] (hq : 4 ≤ Nat.card F) :
    IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup n F) := by
  have := sl_perfect_field (n := n) hq
  exact simple_of_perfect

#print axioms psl_simple_field

end LogRank.ActualLinear
