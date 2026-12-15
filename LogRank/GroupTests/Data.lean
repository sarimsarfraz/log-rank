module

public import LogRank.GroupFourier.Analysis
public import LogRank.TensorTest.Gram
public import LogRank.GroupFusion.Charge

/-!
# Inputs from Fourier analysis to the finite test construction

A regular incoming pair has one target label. Every positive proposal
has a spanning feature family and its coefficient vector is carried into
the target space by the corresponding feature isometry. We charge the
irregular mass and the integrated squared norm of the conditional means.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.GroupTests

open GroupEntropy TensorTest GroupFusion

variable {G A : Type} [Group G] [Fintype G] [Fintype A]
  (P : Table G A) (p : A → ℝ)

abbrev PairSpace (a b : A) := EuclideanSpace ℂ (P.Coords a × P.Coords b)

def pairFeat (a b : A) (g : G) : PairSpace P a b := kron (P.feat a g) (P.feat b g)

structure Data where
  T : ∀ a, P.Space a
  Q : A → A → A → A → ℝ
  regular : A → A → Prop
  target : A → A → A
  W : ∀ a b, A × A → P.Space (target a b)
  unit : ∀ a, p a ≠ 0 → ‖T a‖ = 1
  swap : KeySwap P.key p Q
  support : ∀ a b, regular a b → p a ≠ 0 ∧ p b ≠ 0
  row : ∀ a b, regular a b → (∑ c, ∑ d, Q a b c d) = 1
  key : ∀ a b, regular a b → P.key a + P.key b = P.key (target a b)
  proposal : ∀ a b, regular a b → ∀ c d, Q a b c d ≠ 0 →
    Spans (pairFeat P c d) ∧
    ∃ F : PairSpace P c d →ₗᵢ[ℂ] P.Space (target a b),
      (∀ g, F (pairFeat P c d g) = P.feat (target a b) g) ∧ W a b (c, d) = F (kron (T c) (T d))

variable {P p} (D : Data P p)

def Data.mean (a b : A) : P.Space (D.target a b) :=
  ∑ e : A × A, (D.Q a b e.1 e.2 : ℂ) • D.W a b e

def Data.cost : ℝ := irregularMass p D.regular +
  ∑ a, ∑ b, p a * p b * ‖D.mean a b‖ ^ 2

end LogRank.GroupTests
