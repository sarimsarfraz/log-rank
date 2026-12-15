module
public import LogRank.SimpleDegree.Separation

/-! Dilation witnesses in nontrivial central quotients. -/
@[expose] public section
noncomputable section
namespace LogRank.SimpleDegree
open Finset
open scoped Classical Pointwise

open GroupEntropy Subgroup Real
open scoped Classical Matrix ComplexConjugate

variable {G S F I : Type} [Group G] [Group S] [Field F]


variable [Finite I] [Nonempty I] [Nontrivial S]

/-- If a central quotient kills the distinguished root element then
there was only one scaling, so a singleton witness suffices. -/
theorem dilation_indexed_central
    (u : F → G) (hadd : ∀ x y, u (x + y) = u x * u y) (hiu : Function.Injective u)
    (a : I → F) (ha : Function.Injective a) (g : I → G)
    (hg : ∀ i x, u x * g i = g i * u (a i * x))
    (p : G →* S) (hk : p.ker ≤ center G)
    (hc : log (Nat.card S:ℝ) ≤ 10^6 * log (2*(Nat.card I:ℝ))^2) :
    ManySeparated S := by
  by_cases hz : p (u 1) = 1
  · have h (i : I) : a i = 1 := by
      apply hiu
      apply mul_left_cancel (a := g i)
      have hm := mem_center_iff.mp (hk (MonoidHom.mem_ker.mpr hz)) (g i)
      rw [hg,mul_one] at hm
      exact hm.symm
    obtain ⟨z,hz⟩ := exists_ne (1:S)
    exact Separation.indexed (zpowers z) z (mem_zpowers z) hz (fun _ : I => 1)
      (fun i j hij => False.elim (hij (ha ((h i).trans (h j).symm)))) hc
  exact dilation_indexed u hadd a ha g hg p hz hc

variable [Finite G]

theorem dilation_central_separation {m : ℕ}
    (u : F → G) (hadd : ∀ x y, u (x + y) = u x * u y) (hiu : Function.Injective u)
    (a : I → F) (ha : Function.Injective a) (g : I → G)
    (hg : ∀ i x, u x * g i = g i * u (a i * x))
    (p : G →* S) (hp : Function.Surjective p) (hk : p.ker ≤ center G)
    (hq : Nat.card F - 1 ≤ 2 * Nat.card I)
    (hs : Nat.card G ≤ Nat.card F^m) (hm : m ≤ 250000) :
    ManySeparated S := by
  let _ := Finite.of_surjective _ hp
  exact dilation_indexed_central u hadd hiu a ha g hg p hk
    (separation_size hm Nat.card_pos hq Nat.card_pos
      ((Nat.card_le_card_of_surjective _ hp).trans hs))


open Matrix

variable [Finite F]

/-- Matrix criterion with one torus element for each nonzero field
parameter. Counting matrices suffices in dimensions through 500. -/
theorem matrix_separation {n : Type} [DecidableEq n] [Fintype n]
    (hn : Fintype.card n ≤ 500) (G : Subgroup (GeneralLinearGroup n F))
    (u : F → GeneralLinearGroup n F) (hum : ∀ x, u x ∈ G)
    (hadd : ∀ x y, u (x + y) = u x * u y) (hiu : Function.Injective u)
    (a : Fˣ → F) (ha : Function.Injective a) (g : Fˣ → GeneralLinearGroup n F)
    (hgm : ∀ x, g x ∈ G) (hg : ∀ i x, u x * g i = g i * u (a i * x))
    (p : G →* S) (hp : Function.Surjective p) (hk : p.ker ≤ center G) :
    ManySeparated S := by
  have he : Function.Injective (fun x : G => x.val.val) :=
    fun _ _ h => Subtype.ext (Units.ext h)
  exact dilation_central_separation (fun x => (⟨u x,hum x⟩ : G))
    (fun x y => Subtype.ext (hadd x y))
    (fun _ _ h => hiu (congrArg Subtype.val h)) a ha
    (fun i => (⟨g i,hgm i⟩ : G)) (fun i x => Subtype.ext (hg i x))
    p hp hk (by rw [Nat.card_units]; omega) (matrix_size _ he)
    (Nat.pow_le_pow_left hn 2)

end LogRank.SimpleDegree
