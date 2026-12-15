module

public import LogRank.ScaleGaussian.Words
public import LogRank.ScaleCommon.Main

/-!
# The common moment model on a circular complex Gaussian space
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleGaussian
open MeasureTheory Finset
open scoped Classical NNReal ComplexConjugate

open Entropy CubeJets ScaleModel
open scoped Matrix.Norms.Elementwise

variable {X L W : Type} [Fintype X] [Fintype W] {V : L → Type}
  [∀ l, Fintype (V l)] {f : ∀ l, X → V l → ℝ}
  {ν : Law X} {P : ∀ l, V l → MvPolynomial W ℝ} {d : ℕ} {δ : ℝ}

/-- The same polynomials and the same complex Gaussian vector are used for
every pair of words. The matrix G is the exact Gaussian integral represented
over the reals, which allows the real rectangular nuclear norm to be used. -/
def GaussianMatches (ν : Law X) (f : ∀ l, X → V l → ℝ)
    (P : ∀ l, V l → MvPolynomial W ℝ) (d : ℕ) (δ : ℝ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J],
    Fintype.card I ≤ d → Fintype.card J ≤ d → ∀ (a : I → L) (b : J → L),
      Integrable (wordCross P a b) (law W) ∧
      ∃ G : Matrix (∀ i, V (a i)) (∀ j, V (b j)) ℝ,
        (∫ z, wordCross P a b z ∂law W) = G.map Complex.ofReal ∧
        nuclear (ScaleCommon.observed ν f a b - G) ≤ δ

lemma gaussian_matches (h : ScaleCommon.Matches ν f P d δ) :
    GaussianMatches ν f P d δ := by
  intro I J _ _ _ _ hi hj a b
  exact ⟨word_integrable P a b,ScaleCommon.predicted P a b,word_integral P a b,
    h hi hj a b⟩

def GaussianModel (α C : ℝ) : Prop :=
  ∀ {n d : ℕ} {K H δ : ℝ}, 9 ≤ n → 2 ≤ K → 1 ≤ H → 0 < δ → δ < 1 →
    ScaleCommon.threshold C n d H δ ≤ Real.log K →
    ∀ {X L : Type} [Fintype X] [Fintype L] {V : L → Type} [∀ l, Fintype (V l)],
    (Fintype.card L:ℝ) ≤ H → (∀ l, (Fintype.card (V l):ℝ) ≤ (K^α)^n) →
    ∀ (μ : Law X) (f : ∀ l, X → V l → ℝ), (∀ l, Bdd μ (f l) 1) →
      ∃ (ν : Law X) (W : Type) (_ : Fintype W) (P : ∀ l, V l → MvPolynomial W ℝ),
        Shift μ ν (K^(1/4:ℝ)) ∧ (∀ l z, (P l z).totalDegree ≤ n-3) ∧
        GaussianMatches ν f P d δ

theorem of_common {α C : ℝ} (h : ScaleCommon.CommonModel α C) : GaussianModel α C := by
  intro n d K H δ hn hk hh hd hd' hs X L _ _ V _ hl hv μ f hf
  obtain ⟨ν,W,fw,P,hν,hp,hg⟩ := h hn hk hh hd hd' hs hl hv μ f hf
  exact ⟨ν,W,fw,P,hν,hp,gaussian_matches hg⟩

/-- The common moment model with matrix-valued Gaussian integrals. -/
theorem common_model : ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 1 ≤ C ∧ GaussianModel α C := by
  obtain ⟨α,C,ha,ha',hc,h⟩ := ScaleCommon.common_model
  exact ⟨α,C,ha,ha',hc,of_common h⟩

#print axioms word_integral
#print axioms gaussian_matches
#print axioms common_model

end LogRank.ScaleGaussian
