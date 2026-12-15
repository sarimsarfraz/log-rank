module
public import LogRank.ClassicalDegree.Blocks

/-!
# Elementary perfectness of the special linear subgroup

For dimensions at least three every transvection is a commutator.
The two-coordinate diagonal matrices in elimination are products of
six transvections, also over fields of characteristic two.
-/

@[expose] public section
noncomputable section
namespace LogRank.ClassicalDegree
open Subgroup Real
open scoped Classical Matrix MatrixGroups commutatorElement

variable {n t F ι : Type} [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t]
  [Field F] [Fintype ι] [DecidableEq ι]

open Matrix.SpecialLinearGroup

lemma add_column (A : Matrix.SpecialLinearGroup n F) {i j : n}
    (h : i ≠ j) (c : F) (k l : n) :
    (A * transvection h c) k l =
      A k l + if l = j then A k i * c else 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul,transvection_coe,mul_add,mul_one,Matrix.add_apply]
  by_cases e : l = j
  · subst l
    rw [Matrix.mul_single_apply_same,ite_eq_left rfl]
  rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ e,ite_eq_right e]

lemma diagonal_decompose {i j : n} (h : i ≠ j) (c : F) (hc : c ≠ 0) :
    diag2n h c hc = transvection h c * transvection h.symm (-c⁻¹) * transvection h c *
      transvection h (-1) * transvection h.symm 1 * transvection h (-1) := by
  apply Matrix.SpecialLinearGroup.ext
  intro k l
  rw [diag2n_coe, Matrix.diagonal_apply]
  by_cases h₁ : l = i
  · subst l
    simp only [add_column,ite_eq_left,ite_eq_right h,add_zero]
    by_cases h₂ : k = i
    · subst k
      simp [transvection_coe,h,h.symm,
        mul_inv_cancel₀ hc]
    by_cases h₃ : k = j
    · subst k
      simp [transvection_coe,h,h.symm,
        inv_mul_cancel₀ hc]
    simp [transvection_coe,h₂,h₃,Ne.symm h₂]
  by_cases h₂ : l = j
  · subst l
    simp only [add_column,ite_eq_left,ite_eq_right h,ite_eq_right h₁,add_zero]
    by_cases h₃ : k = i
    · subst k
      simp [transvection_coe,h,h.symm,
        mul_inv_cancel₀ hc]
    by_cases h₄ : k = j
    · subst k
      simp [transvection_coe,h,h.symm,
        inv_mul_cancel₀ hc]
    simp [transvection_coe,h₃,h₄,Ne.symm h₃]
  simp only [add_column,ite_eq_right h₁,ite_eq_right h₂,add_zero]
  by_cases h₃ : k = l
  · subst k
    simp [transvection_coe,h₁,h₂,Ne.symm h₁]
  simp [transvection_coe,h₃,Ne.symm h₂]

lemma elementary_commutator {i j k : n} (h : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j)
    (a : F) : ⁅transvection hik a,transvection hkj 1⁆ = transvection h a := by
  rw [commutatorElement_def,mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul,transvection_coe,mul_add,add_mul,one_mul,mul_one,
    Matrix.single_mul_single_same,Matrix.single_mul_single_of_ne _ _ _ _ h.symm,
    Matrix.single_mul_single_of_ne _ _ _ _ hkj.symm,add_zero]
  abel

theorem sl_perfect (hn : 3 ≤ Fintype.card n) :
    _root_.commutator (Matrix.SpecialLinearGroup n F) = ⊤ := by
  let _ := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < Fintype.card n by omega)
  let C := _root_.commutator (Matrix.SpecialLinearGroup n F)
  have he {i j : n} (h : i ≠ j) (a : F) : transvection h a ∈ C := by
    have hs : ({i,j} : Finset n).card < (Finset.univ : Finset n).card := by
      rw [Finset.card_univ,Finset.card_pair h]
      exact hn
    obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hs
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    rw [← elementary_commutator h (Ne.symm hk.1) hk.2]
    exact commutator_mem_commutator (mem_top _) (mem_top _)
  apply top_unique
  intro A _
  refine diagonal_transvection_induction' (fun M => M ∈ C) A ?_
    (fun _ _ h c => he h c) (fun _ _ => C.mul_mem)
  intro i j h c hc
  rw [diagonal_decompose h c hc]
  repeat' first | apply C.mul_mem | apply he

lemma image_derived {G H : Type} [Group G] [Group H] (f : G →* H)
    (h : _root_.commutator G = ⊤) (g : G) : f g ∈ _root_.commutator H := by
  have hm : f g ∈ (⊤ : Subgroup G).map f := ⟨g,mem_top _,rfl⟩
  rw [← h,_root_.commutator_def,map_commutator] at hm
  exact (commutator_mono le_top le_top) hm

end LogRank.ClassicalDegree
