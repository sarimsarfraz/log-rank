module
public import LogRank.SimpleDegree.Row

/-! A family of q^(n−2) distinct translates detected by one root element. -/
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

variable [Finite F] {i j : n}

theorem column_family (F : Type) [Field F] [Finite F] (hij : i ≠ j) :
    ∃ (I : Type) (_ : Finite I) (g : I → Matrix.SpecialLinearGroup n F),
      Nat.card F ^ (Fintype.card n - 2) ≤ Nat.card I ∧
      ∀ x y, x ≠ y → ∃ t, ∃ h ∈ row F i,
        t * g x = g x * h ∧ t * g y = g y * (h * transvection hij 1) := by
  let S : Finset n := ({i,j} : Finset n)ᶜ
  let w (x : S → F) (k : n) := if hk : k ∈ S then x ⟨k,hk⟩ else 1
  have hw (x) : w x j = 1 := by simp [w,S]
  let g (x : S → F) := column j (w x) (hw x)
  have hs : Nat.card ↥S = Fintype.card n - 2 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    simp [S,card_compl,hij]
    omega
  rw [← hs,← Nat.card_fun]
  refine ⟨S → F,inferInstance,g,le_rfl,fun x y hxy => ?_⟩
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hxy
  have hi : (k:n) ≠ i ∧ (k:n) ≠ j := by simpa [S] using k.property
  have hik := hi.1.symm
  let t := (y k - x k)⁻¹
  have ht : t * w y k = t * w x k + 1 := by
    have hh : t * (y k - x k) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hk.symm)
    rw [mul_sub,sub_eq_iff_eq_add,add_comm] at hh
    simpa [w,k.property] using hh
  refine ⟨transvection hik t,transvection hik t * transvection hij (t * w x k),
    (row F i).mul_mem (row_mem hik t) (row_mem hij _),
    column_move hij hik hi.2 _ _ _,?_⟩
  unfold g
  rw [column_move hij hik hi.2,ht,transvection_add,mul_assoc]
/-- The representation need only detect the transvection in one fixed
position. It need not be faithful. -/
theorem column_degree (U : URep (Matrix.SpecialLinearGroup n F) ι)
    (hij : i ≠ j) (hz : U.mat (transvection hij 1) ≠ 1) :
    Nat.card F ^ (Fintype.card n - 2) ≤ Fintype.card ι := by
  obtain ⟨I,_,g,hc,ht⟩ := column_family F hij
  exact hc.trans (probe_bound U _ _ (row_mem hij 1) hz g ht)

end LogRank.SimpleDegree
