module
public import LogRank.Switching.Straighten

/-!
# Explicit smooth polynomial involutions for the cubic and quadratic graphs
-/
@[expose] public section
noncomputable section
namespace LogRank.Switching
open scoped Classical ContDiff

def reflectCubic {R : Type} [CommRing R] (a : Fin 4 → R) : Fin 4 → R :=
  ![a 0,a 1,a 2,-(a 0 ^ 3 + a 1 * a 2 + a 3)]

def reflectQuadrics {R : Type} [CommRing R] (a : Fin 5 → R) : Fin 5 → R :=
  ![a 0,a 1,a 2,-(a 0 ^ 2 + a 1 * a 2 + a 3),a 1 ^ 2 - a 4]

def cubicCoords : Straightens Cubic {3} where
  F := reflectCubic
  involutive a := by
    funext i
    fin_cases i <;> simp [reflectCubic]
    ring
  smooth := by
    have h (i : Fin 4) : ContDiff ℝ ∞ fun a : Fin 4 → ℝ => a i :=
      contDiff_apply ℝ _ _
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact h 0
    · exact h 1
    · exact h 2
    exact ((((h 0).pow 3).add ((h 1).mul (h 2))).add (h 3)).neg
  polynomial i := by
    refine ⟨reflectCubic MvPolynomial.X i,fun a => ?_⟩
    fin_cases i <;> simp [reflectCubic]
  plane a := by
    simp only [Set.forall_mem_singleton]
    exact neg_eq_zero.symm

def quadricsCoords : Straightens Quadrics {3,4} where
  F := reflectQuadrics
  involutive a := by
    funext i
    fin_cases i <;> simp [reflectQuadrics]
    ring
  smooth := by
    have h (i : Fin 5) : ContDiff ℝ ∞ fun a : Fin 5 → ℝ => a i :=
      contDiff_apply ℝ _ _
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact h 0
    · exact h 1
    · exact h 2
    · exact ((((h 0).pow 2).add ((h 1).mul (h 2))).add (h 3)).neg
    exact ((h 1).pow 2).sub (h 4)
  polynomial i := by
    refine ⟨reflectQuadrics MvPolynomial.X i,fun a => ?_⟩
    fin_cases i <;> simp [reflectQuadrics]
  plane a := by
    simp only [Set.forall_mem_insert,Set.forall_mem_singleton]
    exact and_congr neg_eq_zero.symm (eq_comm.trans sub_eq_zero.symm)

theorem cubic_irreducible : AlgebraicallyIrreducible Cubic := cubicCoords.irreducible

theorem quadrics_irreducible : AlgebraicallyIrreducible Quadrics := quadricsCoords.irreducible

end LogRank.Switching
