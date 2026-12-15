module
public import LogRank.TangentSeed.Ridge

/-! The corrected trace is a fidelity and differs from the original by at most one half. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentSeed
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower ScaleNuclear CubeJets ScaleAlgebra TangentAlgebra
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W] [DecidableEq V]
  {Θ D Q C : Mat V} {X : Matrix U V ℝ}

omit [DecidableEq V] in
lemma cogram_eq {I J : Type} [Fintype I] [Fintype J] {A : Matrix V I ℝ} {B : Matrix V J ℝ}
    (h : A*Aᵀ = B*Bᵀ) (X : Matrix U V ℝ) :
    nuclear (X*A) = nuclear (X*B) := by
  have he := product_eq (show Aᵀᵀ*Aᵀ = Bᵀᵀ*Bᵀ by simpa only [transpose_transpose] using h) X
  rwa [ScaleNuclear.flip,ScaleNuclear.flip Bᵀ,transpose_transpose,transpose_transpose] at he

lemma fidelity_trace (hd : D.PosSemidef) (ht : Θ.PosSemidef) (hc : C.PosSemidef)
    (he : C * D * C = Θ) :
    nuclear (root hd * root ht) = (C * D).trace := by
  have ha : root ht * (root ht)ᵀ = (C * root hd) * (C * root hd)ᵀ := by
    rw [root_symm,root_mul,transpose_mul,root_symm,symm_of_psd hc,← Matrix.mul_assoc,
      Matrix.mul_assoc C,root_mul,he]
  have hb := psd_compress hc (root hd)
  rw [root_symm] at hb
  rw [cogram_eq ha,← Matrix.mul_assoc,ScaleNuclear.psd_eq hb,trace_mul_cycle,root_mul,
    trace_mul_comm]

lemma Ridge.fidelity (h : Ridge (Xᵀ*X) Θ D) (ht : Θ.PosSemidef) (htr : Θ.trace ≤ 4) :
    nuclear (X * root ht) ≤ nuclear (root h.pd.posSemidef * root ht) ∧
    nuclear (root h.pd.posSemidef * root ht) ≤ nuclear (X * root ht) + 1/2 := by
  let hd := h.pd.posSemidef
  have hp : (D-Xᵀ*X).PosSemidef :=
    h.gram.psd (symm_of_psd (gram_psd X)) (symm_of_psd hd)
  have hh := ps_test (root_psd hd) (root_psd (gram_psd X))
  rw [root_mul,root_mul,ScaleNuclear.psd_eq hp] at hh
  have hf : fnorm (root hd - root (gram_psd X)) ≤ 1/4 :=
    (fnorm_iff (by norm_num : (0:ℝ) ≤ 1/4)).mpr
      (hh.trans (h.price.trans (by norm_num : (1:ℝ)/16 ≤ (1/4:ℝ)^2)))
  have hx : fnorm (root ht) ≤ 2 := by
    rw [fnorm,hs2_tr,root_gram,sqrt_le_iff]
    exact ⟨by norm_num,htr.trans (by norm_num)⟩
  constructor
  · have hu := product_le (A := X) (C := root hd) (by rw [root_gram]; exact h.gram) (root ht)
    rwa [root_symm] at hu
  · have he := product_eq (C := X) (root_gram (gram_psd X)) (root ht)
    rw [root_symm] at he
    have hs := variation (root hd * root ht) (root (gram_psd X) * root ht)
    rw [← Matrix.sub_mul] at hs
    have hw := hs.trans ((schatten' (root hd - root (gram_psd X)) (root ht)).trans (mul_le_mul hf hx (fnorm_nn (root ht)) (by norm_num)))
    rw [← he,← sub_le_iff_le_add']
    exact (le_abs_self _).trans (hw.trans (by norm_num))

end LogRank.TangentSeed
