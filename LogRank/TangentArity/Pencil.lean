module
public import LogRank.TangentArity.Adjoint

/-! Dimension-free operator control on the free outputs of a cut. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleCuts
variable {X I W : Type} [Fintype X] [Fintype I] [Fintype W]
  {μ : Law X} {t d b R C D k : ℝ} {a : Signal μ I} {L : ℕ}

structure PencilParams (I W : Type) [Fintype I] [Fintype W] (d k t D R : ℝ)
    (L : ℕ) : Prop where
  base : 2 ≤ k
  size : 1 ≤ D
  coefficient : 4 ≤ R
  room : (2+D+1+log (2*R))^L ≤ log k
  mark : (Fintype.card I:ℝ) ≤ k^D
  both : (Fintype.card (I × W):ℝ) ≤ k^D
  outputs : (Fintype.card W:ℝ) ≤ k^D
  scale : d*t ≤ R^2
  positive : 0 ≤ d

variable [DecidableEq W] {J : Mat (I × W)}

lemma Window.coefficient (h : Window J t) (g : PencilParams I W d k t D R L) :
    Op (√d • reflect J) R := by
  apply reflect_scaled _ g.positive (by linarith only [g.coefficient]) g.scale
  rw [h.symm,h.square]
  exact h.traced

omit [DecidableEq W] in
lemma scaled_slice (A : Mat (I × W)) (v : I → ℝ) :
    ScaleModel.slice (√d • reflect A) v = (√d • ScaleModel.slice A v)ᵀ := by
  rw [transpose_smul,← reflect_slice,ScaleModel.slice,ScaleModel.slice,Matrix.smul_mul]

lemma Window.pencil (h : Window J t) (g : PencilParams I W d k t D R L)
    (hop : Operator C L) (hc : Scalar μ k 1 a.v) (hs : Spread μ a.v b)
    (hb : 0 ≤ b) (hd : d*b ≤ 2) :
    μ.prob (fun x => ¬ Op (√d • ScaleModel.slice J (a.v x))
      (2*multiplier C D 1)) ≤ exp (-(k^(1/2:ℝ))) := by
  have hl := hop g.base g.size g.coefficient (by norm_num : (0:ℝ) < 1) le_rfl
    (by norm_num : (0:ℝ) < 1) le_rfl (by simpa only [div_one] using g.room)
    g.mark g.both g.outputs μ a.v _ (h.coefficient g).bound (unit a) hc
  refine (μ.prob_mono ?_).trans hl
  intro x hx
  by_contra! hn
  apply hx
  rw [← transpose_transpose (√d • _),← scaled_slice]
  apply Op.transpose
  have hm : 0 < multiplier C D 1 := exp_pos _
  refine ⟨by positivity,fun z => ?_⟩
  rw [slice_apply,vnorm_iff (mul_nonneg (by positivity) (vnorm_nn _)),← vnorm_sq,mul_pow,
    mul_pow,vnorm_sq z]
  refine (hn z).trans ?_
  have hu := (reflect_mean h.op hs hb g.positive z).trans
    (mul_le_mul_of_nonneg_right hd (dot_nn _))
  rw [one_pow,one_mul]
  rw [mul_comm ((2:ℝ)^2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hu,dot_nn z]) (sq_nonneg _)

end LogRank.TangentArity.Cut
