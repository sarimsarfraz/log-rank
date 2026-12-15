module
public import LogRank.TangentArity.BucketRoot
public import LogRank.TangentArity.Attenuation

/-! Decomposing one nonzero likelihood level over the anchor bins. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  (ρ : State (I × V)) {U : ℝ} (l : Outcome U)

def level : Mat (I × V) := exp (score l) • (meter ρ U).F l

def piece (j : Bin V) : Mat (I × V) :=
  (Second.test ρ).F j * ((Compression.decision ρ (Second.test ρ)
    (label U (Fintype.card I))).M j).F l

def limit (j : Bin V) : ℝ := exp (score l)*height j / Fintype.card I

lemma piece_sum : ∑ j, piece ρ l j = (meter ρ U).F l := rfl

lemma piece_sandwich (j : Bin V) :
    piece ρ l j * (Second.test ρ).F j = piece ρ l j :=
  (Compression.decision ρ (Second.test ρ) (label U (Fintype.card I))).sandwich j l

lemma piece_action (j : Bin V) :
    piece ρ l j * ((1:Mat I) ⊗ₖ bucketRoot ρ.marginal) =
      √(height j) • piece ρ l j := by
  conv_lhs => rw [← piece_sandwich ρ l j]
  rw [Matrix.mul_assoc,lifted_root,Matrix.mul_smul,piece_sandwich]

lemma weighted_sum :
    level ρ l * ((1:Mat I) ⊗ₖ bucketRoot ρ.marginal) =
      ∑ j, (exp (score l)*√(height j)) • piece ρ l j := by
  rw [level,← piece_sum,Matrix.smul_mul,Matrix.sum_mul,Finset.smul_sum]
  exact sum_congr rfl fun j _ => by rw [piece_action,smul_smul]

lemma level_symm : (level ρ l)ᵀ = level ρ l := by rw [level,transpose_smul,Measurement.symm]

lemma level_op : Op (level ρ l) (exp (score l)) := by
  have he := (High.project_op ((meter ρ U).symm l) ((meter ρ U).idem l)).scale (exp_pos (score l)).le
  rwa [mul_one] at he

lemma piece_symm (j : Bin V) : (piece ρ l j)ᵀ = piece ρ l j := by
  rw [piece,transpose_mul,Measurement.symm,Measurement.symm,Follow.comm]

lemma level_comm :
    level ρ l * ((1:Mat I) ⊗ₖ bucketRoot ρ.marginal) =
      ((1:Mat I) ⊗ₖ bucketRoot ρ.marginal) * level ρ l := by
  have h := congrArg Matrix.transpose (weighted_sum ρ l)
  simp only [transpose_mul,level_symm,kron_trans,transpose_one,rootTranspose,
    transpose_sum,transpose_smul,piece_symm] at h
  exact (weighted_sum ρ l).trans h.symm

variable {l}

lemma piece_multiplier (hl : l ≠ 0) (j : Bin V) :
    let R := Compression.block ρ (Second.test ρ) j
    ∃ L : Mat (I × V), Op L 1 ∧ L*R = limit (I:=I) l j • piece ρ l j ∧
      Dom (L*R*Lᵀ) R := by
  let Q := Second.test ρ
  let s := Compression.spec ρ Q j
  let f := label U (Fintype.card I) j ∘ s.v
  have hd : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr (dimension_first ρ)
  have hh := height_pos (dimension ρ.marginal) j
  have hc : 0 < limit (I:=I) l j := by unfold limit; positivity
  have h (i) (hi : f i = l) : limit (I:=I) l j ≤ s.v i := by
    have hz := (clip_pos (by
      change f i ≠ 0
      exact hi.symm ▸ hl : clip U (log ((Fintype.card I:ℝ)*s.v i/height j)) ≠ 0)).2
    change score (f i) ≤ _ at hz
    rw [hi] at hz
    have hv : 0 < s.v i := (s.nn i).lt_of_ne fun he => hl (by
      rw [← hi]
      simp [f,label,← he,clip])
    have he := (le_log_iff_exp_le (by positivity : 0 < (Fintype.card I:ℝ)*s.v i/height j)).mp hz
    rw [le_div_iff₀ hh] at he
    rw [limit,div_le_iff₀' hd]
    exact he
  obtain ⟨hop,hm,hg⟩ := attenuation hc h
  let L := attenuate s f l (limit (I:=I) l j)
  let P := Q.F j
  have hp : Op P 1 := High.project_op (Q.symm _) (Q.idem _)
  have hr : s.mat = Compression.block ρ Q j := Compression.spec_mat ρ Q j
  have he : P * s.mat * P = s.mat := by
    rw [hr,Compression.block]
    unfold P
    simp only [← Matrix.mul_assoc,Q.idem]
    rw [Matrix.mul_assoc _ (Q.F j),Q.idem]
  intro R
  refine ⟨P*L,hp.on_left hop,?_,?_⟩
  · change P * L * Compression.block ρ Q j = _
    rw [← hr,Matrix.mul_assoc,show L * s.mat = _ from hm,Matrix.mul_smul]
    rfl
  · have hu := hg.compress P
    rw [show Pᵀ = P from Q.symm j,he] at hu
    change Dom (P * L * Compression.block ρ Q j * (P*L)ᵀ) (Compression.block ρ Q j)
    rw [← hr,transpose_mul,show Pᵀ = P from Q.symm j]
    simpa only [L,Matrix.mul_assoc] using hu

end LogRank.TangentArity.Cut
