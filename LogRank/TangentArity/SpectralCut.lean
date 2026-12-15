module
public import LogRank.TangentArity.Stages
public import LogRank.ScaleModel.Trim

/-! Small singular values for the discarded part of a cut. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


variable {X V Z I W Y : Type} [Fintype X] [Fintype V] [Fintype Z] [Fintype I]
  [Fintype W] [Fintype Y] [DecidableEq I] [DecidableEq W] {μ : Law X}
  {P c b r k D M δ t : ℝ} {a : Signal μ V} {T : Matrix ((I × W) × Y) V ℝ} {L m : ℕ}

lemma block_op {A : Matrix (Z × Y) V ℝ} {v : V → ℝ} (h : vnorm (A *ᵥ v) ≤ δ) :
    Op (block A v) δ := by
  refine (Op.frob _).mono ?_
  simpa only [fnorm,block,asMat_cost,vnorm] using h

structure Window (J : Mat (I × W)) (t : ℝ) : Prop where
  op : Op J 1
  symm : Jᵀ = J
  square : J * J = J
  traced : Traced J t

lemma combine {J H : Mat (I × W)} (h : J * H = J) {v : V → ℝ}
    (hd : vnorm (project (1-H) T *ᵥ v) ≤ δ)
    (hl : Op (block (project (1-J) (project H T)) v) δ) :
    Op (block T v - block (project J T) v) (2*δ) := by
  have hs := (block_op hd).add hl
  rw [project_block,project_block,project_block,Matrix.sub_mul,Matrix.sub_mul,
    Matrix.one_mul,Matrix.one_mul,← Matrix.mul_assoc J,h] at hs
  rw [project_block,two_mul]
  convert hs using 1
  abel

theorem cut (h : LowParams V (I × W) k P c r δ M D L m)
    (hb : 0 ≤ b) (hc : 0 < c) (ht : b ≤ c*t) (hreg : Regularization L)
    (ha : Scalar μ k 1 a.v) (hT : Op T P) (hR : RowCap T r) (g : Coarse a T b δ) :
    ∃ J : Mat (I × W), Window J t ∧
      μ.prob (fun x => ¬ Op (block T (a.v x) - block (project J T) (a.v x)) (2*δ)) ≤
        2 * exp (-k*((δ^2/2)/P^2)^2) + exp (-(k^(1/8:ℝ))) := by
  let H := High.make (ptr_psd (front_psd a T)) hb
  let A := project (Kept H.Q) T
  let J := High.make (front_psd a A) hc.le
  have hp := project_op (kept_op H) hT
  have hh := project_op J.comp_op hp
  have hl := low h hreg ha hh ((hR.project (kept_op H)).project J.comp_op) J.flat
  have hd := discard_prob H g ha hT h.mark h.positive
  refine ⟨J.Q,⟨J.op,J.symm,J.square,traced H J hc ht⟩,
    (μ.prob_mono ?_).trans ((prob_union _ _ _).trans (add_le_add hd hl))⟩
  intro x hx
  refine or_iff_not_imp_left.mpr fun h₀ h₁ => hx ?_
  exact combine (high_fix H J hc) (le_of_not_gt h₀) h₁

end LogRank.TangentArity.Cut
