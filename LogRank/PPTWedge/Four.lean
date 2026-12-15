module
public import LogRank.PPTWedge.Expand
public import LogRank.PPTWedge.Swap
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-! Swapping two of four elementary registers has sign one. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


abbrev Double (H : Type) := H × H
abbrev Four (H : Type) := Double H × Double H

def decode (H : Type) : Four H ≃ (Fin 4 → H) where
  toFun x := ![x.1.1, x.1.2, x.2.1, x.2.2]
  invFun f := ((f 0, f 1), (f 2, f 3))
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i <;> rfl

variable {S H : Type} [DecidableEq S] {i j : S} (h : i ≠ j)

def twoSwaps (i j : S) : Perm (S × Fin 4) :=
  Equiv.prodCongrLeft ![Equiv.swap i j, Equiv.swap i j, (1 : Perm S), (1 : Perm S)]

lemma twoSwaps_even [Fintype S] (i j : S) : phase (twoSwaps i j) = 1 := by
  rw [phase, twoSwaps, Perm.sign_prodCongrLeft, Fin.prod_univ_four]
  by_cases h : i = j <;> simp [h]

lemma crossing (r : Rest h → (Fin 4 → H)) (x y : Four H) :
    Function.uncurry (put h r (decode H (y.1,x.2)) (decode H (x.1,y.2))) =
      Function.uncurry (put h r (decode H x) (decode H y)) ∘ twoSwaps i j := by
  funext ⟨s,t⟩
  by_cases hi : s = i
  · subst s
    fin_cases t <;> simp [twoSwaps, put_left, put_right] <;> rfl
  by_cases hj : s = j
  · subst s
    fin_cases t <;> simp [twoSwaps, put_left, put_right] <;> rfl
  have he : twoSwaps i j (s,t) = (s,t) := by
    fin_cases t <;> simp [twoSwaps, Equiv.swap_apply_of_ne_of_ne hi hj]
  simp only [Function.comp_apply, he, Function.uncurry_apply_pair]
  let p : Rest h := ⟨⟨s, hi⟩, fun e => hj (congrArg Subtype.val e)⟩
  exact congrFun ((put_other h r (decode H (y.1,x.2)) (decode H (x.1,y.2)) p).trans
    (put_other h r (decode H x) (decode H y) p).symm) t

abbrev Local (S : Type) := Cells S (Fin 4)
abbrev Letters (S : Type) := S × Fin 4

variable [Fintype S]

lemma expanded_fixed (r : Rest h → Local S)
    (u : Four (Letters S) × Four (Letters S)) :
    ((embed (decode (Letters S)) ⊗ₖ embed (decode (Letters S))) *ᵥ slice h r) (cross u) =
      ((embed (decode (Letters S)) ⊗ₖ embed (decode (Letters S))) *ᵥ slice h r) u := by
  rcases u with ⟨x,y⟩
  rw [cross, expand, expand, volume_comp _ (crossing h (restWords h r) x y),
    twoSwaps_even, one_mul]

def testFour (H : Type) [Fintype H] [DecidableEq H] : Mat (Space (Fin 4) H × Space (Fin 4) H) :=
  effect (embed (decode H)) (embed (decode H))

lemma slice_fixed (r : Rest h → Local S) : testFour (Letters S) *ᵥ slice h r = slice h r :=
  effect_fixed _ _ (isometry _) (isometry _) _ (expanded_fixed h r)

end LogRank.PPT.Wedge
