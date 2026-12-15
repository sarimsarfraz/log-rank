module
public import LogRank.TangentArity.Fold
public import LogRank.ScaleAlgebra.Transport

/-! Bounding the unfolded coefficient by the partial trace of the window. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


variable {I W Y V : Type} [Fintype I] [Fintype W] [Fintype Y] [Fintype V]
  {d P R t : ℝ} {J : Mat (I × W)} {T : Matrix ((I × W) × Y) V ℝ}

def aligned (T : Matrix ((I × W) × Y) V ℝ) : Matrix V (I × W × Y) ℝ :=
  Matrix.of fun v iwy => T ((iwy.1,iwy.2.1),iwy.2.2) v

omit [Fintype I] [Fintype W] [Fintype Y] in
lemma aligned_gram : (aligned T)ᵀ * aligned T =
    pull (Equiv.prodAssoc I W Y).symm (T*Tᵀ) := rfl

omit [Fintype W] [Fintype Y] in
lemma aligned_ptr :
    ptr (pull (Equiv.prodAssoc I W Y).symm (J ⊗ₖ (1:Mat Y))) = ptr J ⊗ₖ 1 := by
  ext i j
  simp only [ptr,pull,via,submatrix_apply,of_apply,kron_entry,Finset.sum_mul]
  rfl

variable [DecidableEq W]

lemma Window.dom (h : Window J t) (ht : Op T P) :
    Dom (project J T * (project J T)ᵀ) (P^2 • (J ⊗ₖ (1:Mat Y))) := by
  have hd := ht.transpose.gram_dom.compress (J ⊗ₖ (1:Mat Y))
  rw [transpose_transpose,kron_trans,h.symm,transpose_one,Matrix.mul_smul,Matrix.mul_one,
      Matrix.smul_mul,← mul_kronecker_mul,h.square,Matrix.one_mul] at hd
  rw [project,transpose_mul,kron_trans,h.symm,transpose_one]
  simpa only [Matrix.mul_assoc] using hd

lemma Window.unfolded (h : Window J t) (ht : Op T P) (hn : 0 ≤ t) :
    Dom (ptr ((aligned (project J T))ᵀ * aligned (project J T)))
      ((P^2*t) • (1:Mat (W × Y))) := by
  rw [aligned_gram]
  refine (ptr_dom (dom_pull _ (h.dom ht))).trans ?_
  have hj : J.PosSemidef := by
    simpa only [h.symm,h.square] using gram_psd J
  have hh := kron_dom (ptr_psd hj) (PosSemidef.one : (1:Mat Y).PosSemidef)
    (PosSemidef.one.smul hn) PosSemidef.one h.traced (Dom.refl _)
  rw [smul_kronecker,one_kronecker_one] at hh
  rw [pull_smul,ptr_scale,aligned_ptr,← smul_smul]
  exact hh.scale (sq_nonneg _)

lemma Window.restore (h : Window J t) (ht : Op T P) (hn : 0 ≤ t) (hd : 0 ≤ d)
    (hr : 0 ≤ R) (hg : d * (P^2*t) ≤ R^2) :
    Op (Cut.restore d (project J T)) R :=
  reflect_scaled (h.unfolded ht hn) hd hr hg

end LogRank.TangentArity.Cut
