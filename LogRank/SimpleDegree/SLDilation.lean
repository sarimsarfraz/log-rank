module
public import LogRank.SimpleDegree.DilationDifference

/-! Full field dilations from a single special linear block of dimension at least three. -/
@[expose] public section
noncomputable section
namespace LogRank.SimpleDegree
open Finset
open scoped Classical Pointwise

open GroupEntropy Subgroup Real
open scoped Classical Matrix ComplexConjugate

variable {n F G S : Type} [Fintype n] [DecidableEq n] [Field F] [Group G] [Group S]


open Matrix.SpecialLinearGroup
open scoped MatrixGroups

variable {i j k : n}

lemma sl_dilation (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (c : Fˣ) (t : F) :
    transvection hij t * diag2n hjk (c:F) c.ne_zero =
    diag2n hjk (c:F) c.ne_zero * transvection hij ((c:F) * t) := by
  ext a b
  rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul,
    diag2n_coe,Matrix.mul_diagonal,Matrix.diagonal_mul,transvection_coe,transvection_coe]
  by_cases ha : a = i <;> by_cases hb : b = j <;> by_cases hab : a = b <;>
    simp_all [Matrix.single_apply,mul_comm]
  all_goals grind

variable [Finite F] [Finite S]

/-- A single conjugacy class of nonzero transvections suffices. -/
theorem sl_criteria {m : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (p : Matrix.SpecialLinearGroup n F →* S)
    (hz : p (transvection hij 1) ≠ 1)
    (hs : Nat.card S ≤ Nat.card F^m) (hm : m ≤ 125000) :
    ManySeparated S ∧ FewDifferences S := by
  let g (c : Fˣ) := diag2n hjk (c:F) c.ne_zero
  exact ⟨dilation_separation (transvection hij) (transvection_add hij)
      Units.val Units.val_injective g (sl_dilation hij hik hjk) p hz
      (by rw [Nat.card_units]; omega) hs (by omega),
    dilation_differences (transvection hij) (transvection_add hij)
      Units.val Units.val_injective g (sl_dilation hij hik hjk) p hz hs hm⟩

omit [Finite S] in
theorem cover_three [Finite G] {m : ℕ}
    (e : SL(3,F) →* G) (he : Function.Injective e)
    (p : G →* S) (hp : Function.Surjective p) (hk : p.ker ≤ center G)
    (hs : Nat.card G ≤ Nat.card F^m) (hm : m ≤ 125000) :
    ManySeparated S ∧ FewDifferences S := by
  let _ := Finite.of_surjective _ hp
  have hij : (0 : Fin 3) ≠ 1 := by decide
  exact sl_criteria hij (k := 2) (by decide) (by decide) (p.comp e)
    (fun h => not_central e he hij (hk (MonoidHom.mem_ker.mpr h)))
    ((Nat.card_le_card_of_surjective _ hp).trans hs) hm

end LogRank.SimpleDegree
