module
public import LogRank.SimpleDegree.Row

/-! Square-class torus translates, including rank one. -/
@[expose] public section
noncomputable section
namespace LogRank.SimpleDegree
open Finset
open scoped Classical Pointwise

open GroupEntropy Subgroup Real
open scoped Classical Matrix ComplexConjugate

variable {n F ι : Type} [Fintype n] [DecidableEq n] [Field F] [Fintype ι] [DecidableEq ι]

open Matrix.SpecialLinearGroup
open scoped MatrixGroups

variable {i j : n}

lemma torus_move (hij : i ≠ j) (a : F) (ha : a ≠ 0) (t : F) :
    transvection hij t * diag2n hij.symm a ha =
    diag2n hij.symm a ha * transvection hij (a^2 * t) := by
  ext k l
  rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul,
    diag2n_coe,Matrix.mul_diagonal,Matrix.diagonal_mul,transvection_coe,transvection_coe]
  by_cases hk : k = i <;> by_cases hl : l = j <;> by_cases hkl : k = l <;>
    simp_all [Matrix.single_apply]
  field_simp
  all_goals grind

def squares (F : Type) [Field F] [Fintype F] [DecidableEq F] : Finset F :=
  (univ.erase 0).image (fun a : F => a^2)

lemma squares_card (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card F - 1 ≤ 2 * (squares F).card := by
  have hh : (univ.erase (0:F)).card = Fintype.card F - 1 := by simp
  rw [← hh]
  refine card_le_mul_card_image _ _ fun b hb => ?_
  obtain ⟨a,_,rfl⟩ := mem_image.mp hb
  refine (card_le_card (t := {a,-a}) fun x hx => ?_).trans ?_
  · simpa [sq_eq_sq_iff_eq_or_eq_neg] using (mem_filter.mp hx).2
  exact (card_insert_le a {-a}).trans (by simp)

theorem torus_family (F : Type) [Field F] [Finite F] (hij : i ≠ j) :
    ∃ (I : Type) (_ : Finite I) (g : I → Matrix.SpecialLinearGroup n F),
      Nat.card F - 1 ≤ 2 * Nat.card I ∧
      ∀ x y, x ≠ y → ∃ t, ∃ h ∈ row F i,
        t * g x = g x * h ∧ t * g y = g y * (h * transvection hij 1) := by
  let _ := Fintype.ofFinite F
  let S := squares F
  have he (x : S) : ∃ a : F, a ≠ 0 ∧ a^2 = x.val := by
    obtain ⟨a,ha,he⟩ := mem_image.mp x.property
    exact ⟨a,(mem_erase.mp ha).1,he⟩
  choose a ha ha' using he
  let g (x : S) := diag2n hij.symm (a x) (ha x)
  refine ⟨↥S,inferInstance,g,?_,fun x y hxy => ?_⟩
  · rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_coe]
    exact squares_card F
  have hne : (y:F) ≠ x := fun h => hxy (Subtype.ext h.symm)
  let t := ((y:F) - x)⁻¹
  have ht : y.val * t = x.val * t + 1 := by
    have h : (y.val-x.val) * t = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hne)
    rw [sub_mul,sub_eq_iff_eq_add,add_comm] at h
    exact h
  refine ⟨transvection hij t,transvection hij (x.val*t),row_mem hij _,?_,?_⟩ <;>
    unfold g <;> rw [torus_move,ha']
  rw [ht,transvection_add]
/-- At most two nonzero field elements are spent per dimension. This
also works in characteristic two, where squaring is injective. -/
theorem torus_degree [Finite F] (U : URep (Matrix.SpecialLinearGroup n F) ι)
    (hij : i ≠ j) (hz : U.mat (transvection hij 1) ≠ 1) :
    Nat.card F - 1 ≤ 2 * Fintype.card ι := by
  obtain ⟨I,_,g,hc,ht⟩ := torus_family F hij
  exact hc.trans (Nat.mul_le_mul_left 2 (probe_bound U _ _ (row_mem hij 1) hz g ht))

end LogRank.SimpleDegree
