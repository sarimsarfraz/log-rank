module
public import LogRank.Degree.Protocol

/-!
# Protocols with a representation test on the simple factors
-/
public section
namespace LogRank
open Real
open scoped Classical

theorem degree_two_thirds_on {G X Y : Type} [Group G] [Fintype G] {r : ℕ}
    (h : OnFactors G (DegreeTest r)) (f : G → Bool) (hr : (productMatrix f).rank ≤ r)
    (x : X → G) (y : Y → G) :
    ∃ k : ℕ, Protocol (fun i j => f (x i * y j)) k ∧
      (k:ℝ) ≤ exp (10^23 * log (2*(r:ℝ))^(2/3:ℝ)) :=
  Degree.protocol (Degree.condition h ((Products.rank_pos f).trans_le hr)) f hr x y

theorem degree_two_thirds : DegreeTwoThirds := by
  intro G _ _ f h
  exact degree_two_thirds_on h f le_rfl id id

theorem quadratic_factor_two_thirds : QuadraticFactorTwoThirds := by
  intro G _ _ h f
  exact degree_two_thirds G f (Degree.factors h (Products.rank_pos f))

end LogRank
