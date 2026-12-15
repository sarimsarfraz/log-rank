module

public import LogRank.ScaleJoin.Spec
public import LogRank.ScaleTransfer.RealParts
public import LogRank.ScaleTransfer.Operators

/-!
# Reindexing the rows and the output gauge of a transfer test
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleJoin
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord

variable {P Q V : Type} [Fintype P] [Fintype Q] [Fintype V] {R b : ℝ}
  {M : Gauge Q}

def pull (e : P ≃ Q) (M : Gauge Q) : Gauge P where
  J := M.J
  E := M.E
  B j := (M.B j).submatrix id e

lemma vnorm_comp (e : P ≃ Q) (v : Q → ℝ) : vnorm (v ∘ e) = vnorm v := by
  rw [← cnorm_lift,← cnorm_lift v]
  exact cnorm_comp (lift v) e

lemma cost_pull (e : P ≃ Q) (h : M.cost R b) : (pull e M).cost R b := by
  refine ⟨h.1,?_⟩
  intro (j : M.J) v
  change vnorm ((M.B j).submatrix id e *ᵥ v) ≤ R * vnorm v
  rw [submatrix_mulVec_equiv,Function.comp_id]
  exact (h.2 j _).trans_eq (by rw [vnorm_comp])

lemma adm_pull (e : P ≃ Q) {w : Q → ℝ} (h : M.adm w) : (pull e M).adm (w ∘ e) := by
  refine ⟨(vnorm_comp e w).trans_le h.1,?_⟩
  intro (j : M.J)
  change vnorm ((M.B j).submatrix id e *ᵥ (w ∘ e)) ≤ 1
  rw [submatrix_mulVec_equiv]
  simpa [Function.comp_def] using h.2 j

lemma admC_unpull (e : P ≃ Q) {w : Q → ℂ} (h : (pull e M).admC (w ∘ e)) : M.admC w := by
  refine ⟨(cnorm_comp w e).symm.trans_le h.1,?_⟩
  intro j
  have hj : cnorm (((M.B j).map Complex.ofReal).submatrix id e *ᵥ (w ∘ e)) ≤ 1 := h.2 j
  rw [submatrix_mulVec_equiv] at hj
  simpa [Function.comp_def] using hj

omit [Fintype P] [Fintype Q] in
lemma rows (e : P ≃ Q) (A : Matrix Q V ℝ) (z : V → ℝ) :
    A.submatrix e id *ᵥ z = (A *ᵥ z) ∘ e := rfl

lemma bound_rows (e : P ≃ Q) {A : Matrix Q V ℝ} (h : Bound A R) :
    Bound (A.submatrix e id) R := by
  intro z
  rw [rows,vnorm_comp]
  exact h z

lemma pair_rows (e : P ≃ Q) (A : Matrix Q V ℝ) (z : V → ℝ) (w : Q → ℝ) :
    (w ∘ e) ⬝ᵥ (A.submatrix e id *ᵥ z) = w ⬝ᵥ (A *ᵥ z) :=
  e.sum_comp (fun q => w q * (A *ᵥ z) q)

lemma overlap_rows (e : P ≃ Q) (A : Matrix Q V ℝ) (z : V → ℝ) (w : Q → ℂ) :
    overlap (w ∘ e) (A.submatrix e id *ᵥ z) = overlap w (A *ᵥ z) :=
  congrArg (fun x : ℂ => ‖x‖) (e.sum_comp (fun q => w q * ((A *ᵥ z) q : ℂ)))

end LogRank.ScaleJoin
