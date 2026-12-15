module

public import LogRank.ScaleAffine.Tags

/-!
# A factorization of the four left-right covariance blocks
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAffine
open MvPolynomial Finset Matrix ScaleFock Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel
open scoped Classical Matrix

open Function

variable {D V X : Type} [Fintype X] [Fintype V]

/-- The two families of affine coefficients can differ. Their cross-covariances
are the corrected high covariance, the two mixed moments and zero. -/
structure Noise (X V : Type) [Fintype X] [Fintype V] where
  μ : Law X
  r : X → V → ℝ
  w : X → V → ℝ
  Γ : Mat V
  pos : Γ.PosSemidef
  correction : (Γ - (second μ r + moment μ r w + moment μ w r)).PosSemidef

namespace Noise

abbrev Latent (X V : Type) := X ⊕ X ⊕ V

variable (N : Noise X V)

def Δ := N.Γ - (second N.μ N.r + moment N.μ N.r N.w + moment N.μ N.w N.r)
def rootΔ := root N.correction

def left : Slopes (Latent X V) V where
  F := Sum.elim (weighted N.μ N.r) (Sum.elim (weighted N.μ N.w) N.rootΔ.col)
  G := Sum.elim 0 (Sum.elim (weighted N.μ N.w) 0)

def right : Slopes (Latent X V) V where
  F := Sum.elim (weighted N.μ (N.r + N.w)) (Sum.elim (weighted N.μ N.r) N.rootΔ.col)
  G := Sum.elim (weighted N.μ N.w) (Sum.elim 0 0)

def final : Slopes V V := ⟨(root N.pos).col,0⟩

lemma delta_cross : cross N.rootΔ.col N.rootΔ.col = N.Δ := cross_root _

lemma add_moment : moment N.μ N.r (N.r + N.w) =
    second N.μ N.r + moment N.μ N.r N.w := by
  rw [← moment_self]
  ext
  simp only [moment,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec,of_apply,
    Pi.add_apply,mul_add,sum_add_distrib,Matrix.add_apply]

lemma ff : cross N.left.F N.right.F = N.Γ := by
  rw [left,right]
  dsimp only
  rw [cross_split,cross_split,N.delta_cross,cross_weighted,cross_weighted,N.add_moment,Δ]
  abel

lemma fg : cross N.left.F N.right.G = moment N.μ N.r N.w := by
  simp only [left,right,cross_split,cross_zero_right,cross_weighted,add_zero]

lemma gf : cross N.left.G N.right.F = moment N.μ N.w N.r := by
  simp only [left,right,cross_split,cross_zero_left,cross_weighted,add_zero,zero_add]

lemma gg : cross N.left.G N.right.G = 0 := by
  simp only [left,right,cross_split,cross_zero_left,cross_zero_right,add_zero]

lemma ff_swap : cross N.right.F N.left.F = N.Γ := by
  rw [← cross_transpose,N.ff,symm_of_psd N.pos]

lemma gf_swap : cross N.right.G N.left.F = moment N.μ N.w N.r := by
  rw [← cross_transpose,N.fg,moment_transpose]

lemma fg_swap : cross N.right.F N.left.G = moment N.μ N.r N.w := by
  rw [← cross_transpose,N.gf,moment_transpose]

lemma gg_swap : cross N.right.G N.left.G = 0 := by
  rw [← cross_transpose,N.gg,transpose_zero]

lemma swap (s t : Tag D V) : link N.left N.right s t = link N.right N.left s t := by
  cases s <;> cases t <;>
    simp only [link,Slopes.get,cross_zero_left,cross_zero_right,N.ff,N.fg,N.gf,N.gg,
      N.ff_swap,N.fg_swap,N.gf_swap,N.gg_swap]

lemma step_F :
    cross N.left.F N.right.F - cross N.left.G N.right.F =
      moment N.μ N.r (N.r+N.w) + N.Δ := by
  rw [N.ff,N.gf,N.add_moment,Δ]
  abel

lemma step_G :
    cross N.left.F N.right.G - cross N.left.G N.right.G =
      moment N.μ N.r N.w := by
  rw [N.fg,N.gg,sub_zero]

end Noise
end LogRank.ScaleAffine
