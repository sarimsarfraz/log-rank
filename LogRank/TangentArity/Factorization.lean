module
public import LogRank.TangentArity.ScaledColumns
public import LogRank.TangentArity.Single

/-!
# Two factorizations of the same nonzero level

The attenuating multiplier may be placed on either side. On the left
we get the weighted columns needed by the adjoint pencil. On the right
we retain the original single-coordinate marginals.
-/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

variable {X I V : Type} [Fintype X] [Fintype I] [Fintype V]
  [DecidableEq I] [DecidableEq V] {μ : Law X} (u : Signal μ I) (a : Signal μ V)
  {U : ℝ} {l : Outcome U}

lemma scalar_cancel {d h c : ℝ} (hd : 0 < d) (hh : 0 < h) :
    d * ((√h)⁻¹ * (c*h/d)) = c*√h := by
  have hs := sqrt_pos.mpr hh
  field_simp
  ring_nf
  rw [sq_sqrt hh.le]

lemma multiply_columns (L : Bin V → Mat (I × V))
    (h : ∀ j, L j * Compression.block (u.prod a).ensemble.state
      (Second.test (u.prod a).ensemble.state) j =
        limit (I:=I) l j • piece (u.prod a).ensemble.state l j) :
    let ρ := (u.prod a).ensemble.state
    level ρ l * ((1:Mat I) ⊗ₖ bucketRoot ρ.marginal) =
      (Fintype.card I:ℝ) •
        (joinCols (filteredImage u a L) * (marked u.v (normalizeAnchor a))ᵀ) := by
  intro ρ
  rw [weighted_sum,normalizeAnchor,rescale,anchored,join_product,Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  dsimp only [filteredImage]
  rw [transpose_smul,Matrix.mul_smul,Matrix.mul_assoc,filtered_cov,h,
    smul_smul,smul_smul,mul_assoc]
  congr 1
  exact (scalar_cancel (Nat.cast_pos.mpr (dimension_first ρ))
    (height_pos (dimension ρ.marginal) j)).symm

lemma swap_columns (L : Bin V → Mat (I × V)) :
    joinCols (filteredImage u a L) * (marked u.v (normalizeAnchor a))ᵀ =
      rescale (V:=V) (filteredImage u a L) * (joinCols (filtered u a))ᵀ := by
  rw [normalizeAnchor,rescale,anchored,rescale,join_product,join_product]
  refine sum_congr rfl fun j _ => ?_
  rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul]

theorem factorization (hl : l ≠ 0) :
    let ρ := (u.prod a).ensemble.state
    let A := level ρ l * ((1:Mat I) ⊗ₖ bucketRoot ρ.marginal)
    ∃ F G : Matrix (I × V) (Bin V × X) ℝ,
      Weighted μ F ∧ Dom (ptr (G*Gᵀ)) (1:Mat V) ∧
      A = (Fintype.card I:ℝ) • (F * (marked u.v (normalizeAnchor a))ᵀ) ∧
      A = (Fintype.card I:ℝ) • (joinCols (filtered u a) * Gᵀ) := by
  intro ρ A
  have hh := piece_multiplier ρ hl
  dsimp only at hh
  choose L hop hm hg using hh
  have he := multiply_columns u a L hm
  refine ⟨_,_,image_weight u a L hop,image_bound u a L hg,he,?_⟩
  have hf := congrArg Matrix.transpose he
  simp only [transpose_mul,kron_trans,transpose_one,rootTranspose,level_symm,
    ← level_comm,swap_columns,transpose_smul,transpose_transpose] at hf
  exact hf

end LogRank.TangentArity.Cut
