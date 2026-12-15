module

public import LogRank.ScaleTransfer.Bundle
public import LogRank.ScaleTransfer.Sampling

/-! A violating product yields a single real Hilbert--Schmidt functional. -/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H G J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)]
  {N : Gauge (∀ j, W j)} {C : Matrix (∀ j, W j) (H × G) ℝ}
  {s : ℕ} {p : Fin s → H → ℝ} {b : Fin s → G → ℝ}
  {R α : ℝ}

lemma dot_re (x : H → ℂ) (y : H → ℝ) :
    reVec x ⬝ᵥ y = (x ⬝ᵥ lift y).re := by
  simp [reVec,dotProduct,lift,Complex.re_sum]

lemma dot_im (x : H → ℂ) (y : H → ℝ) :
    imVec x ⬝ᵥ y = (x ⬝ᵥ lift y).im := by
  simp [imVec,dotProduct,lift,Complex.im_sum]

/-- Control by the original tests at every threshold. -/
def Dominated (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (Z : H × G → ℝ) : Prop :=
  ∀ x y r, Pass N C r x y → |response x y Z| ≤ r

lemma response_pull (C : Matrix (∀ j, W j) (H × G) ℝ)
    (x : H → ℝ) (y : G → ℝ) (v : (∀ j, W j) → ℝ) :
    response x y (Cᵀ *ᵥ v) = v ⬝ᵥ (C *ᵥ prodVec x y) := by
  rw [response,dotProduct_comm,← mv_dot]

lemma response_sum (C : Matrix (∀ j, W j) (H × G) ℝ)
    (p : Fin s → H → ℝ) (b : Fin s → G → ℝ) (v : (∀ j, W j) → ℝ) :
    ∑ l, response (p l) (b l) (Cᵀ *ᵥ v) = v ⬝ᵥ ∑ l, C *ᵥ prodVec (p l) (b l) := by
  simp only [response_pull,dotProduct_sum]

lemma Violates.functional (hR : 0 ≤ R) (hC : Bound C R)
    (h : Violates N C α p b) :
    ∃ Z, vnorm Z ≤ R ∧ Dominated N C Z ∧
      (s:ℝ)*(50*α) < |∑ l, response (p l) (b l) Z| := by
  unfold Violates Tests at h
  push Not at h
  obtain ⟨w,hw,he⟩ := h
  have hh := he.trans_le (Complex.norm_le_abs_re_add_abs_im _)
  have hs (v : (∀ j, W j) → ℝ) (hv : vnorm v ≤ cnorm (product w)) :
      vnorm (Cᵀ *ᵥ v) ≤ R :=
    (bound_tr hC hR v).trans (mul_le_of_le_one_right hR (hv.trans hw.1))
  by_cases hr : (s:ℝ)*(50*α) <
      |(product w ⬝ᵥ lift (∑ l, C *ᵥ prodVec (p l) (b l))).re|
  · refine ⟨_,hs _ (reVec_norm _),?_,?_⟩
    · intro x y r hp
      rw [response_pull,dot_re]
      exact (Complex.abs_re_le_norm _).trans (hp w hw)
    rwa [response_sum,dot_re]
  refine ⟨_,hs _ (imVec_norm _),?_,?_⟩
  · intro x y r hp
    rw [response_pull,dot_im]
    exact (Complex.abs_im_le_norm _).trans (hp w hw)
  rw [response_sum,dot_im]
  linarith only [hr,hh]

end LogRank.ScaleTransfer.Coord
