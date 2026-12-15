module
public import LogRank.SimpleDegree.DilationDifference

/-! A matrix criterion for one-class differences in central quotients. -/
@[expose] public section
noncomputable section
namespace LogRank.SimpleDegree
open Finset
open scoped Classical Pointwise

open GroupEntropy Subgroup Real
open scoped Classical Matrix ComplexConjugate

variable {F S : Type} [Field F] [Finite F] [Group S]


open Matrix

theorem matrix_differences {n : Type} [DecidableEq n] [Fintype n]
    (hn : Fintype.card n ≤ 350) (G : Subgroup (GeneralLinearGroup n F))
    (u : F → GeneralLinearGroup n F) (hum : ∀ x, u x ∈ G)
    (hadd : ∀ x y, u (x + y) = u x * u y)
    (a : Fˣ → F) (ha : Function.Injective a) (g : Fˣ → GeneralLinearGroup n F)
    (hgm : ∀ x, g x ∈ G) (hg : ∀ i x, u x * g i = g i * u (a i * x))
    (r : GeneralLinearGroup n F) (hr : r ∈ G) (he : r * u 1 ≠ u 1 * r)
    (p : G →* S) (hp : Function.Surjective p) (hk : p.ker ≤ center G) :
    FewDifferences S := by
  let _ := Finite.of_surjective _ hp
  have hi : Function.Injective (fun x : G => x.val.val) :=
    fun _ _ h => Subtype.ext (Units.ext h)
  have hs := (Nat.card_le_card_of_surjective _ hp).trans (matrix_size _ hi)
  refine dilation_differences (fun x => (⟨u x,hum x⟩ : G))
    (fun x y => Subtype.ext (hadd x y)) a ha
    (fun i => (⟨g i,hgm i⟩ : G)) (fun i x => Subtype.ext (hg i x)) p ?_ hs
    ((Nat.pow_le_pow_left hn 2).trans (by decide))
  intro hz
  exact he (congrArg Subtype.val
    (mem_center_iff.mp (hk (MonoidHom.mem_ker.mpr hz)) ⟨r,hr⟩))

end LogRank.SimpleDegree
