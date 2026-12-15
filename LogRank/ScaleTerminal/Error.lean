module
public import LogRank.ScaleTerminal.Prune

/-! Error of the retained spectral expression at every label of the final support. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleTerminal
open ScaleModel Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleFock
open scoped Classical Matrix Kronecker


namespace Entry
variable {X : Type} [Fintype X] {B : Pool X} {F : Collection X}
  {E : Entry B F.Z} {μ : Law X} {b : Pass} {ζ : ℝ}

lemma applied (hb : B.Valid μ b) (he : E.Valid b) (i : F.L) {v : E.H → ℝ}
    (hv : vnorm v ≤ 1) {x : X} (hx : 0 < μ x) :
    vnorm (component (F := F) i *ᵥ E.apply v x) ≤ b.raw := by
  have hu : vnorm (prodVec (E.word x) v) ≤ 1 := by
    rw [vnorm_prod]
    exact (mul_le_of_le_one_right (vnorm_nn _) hv).trans (unit_word hb E x hx)
  rw [apply,mulVec_mulVec]
  exact ((output_op he i).eval hu).trans (mul_one _).le

lemma per_term (hb : B.Valid μ b) (he : E.Valid b) (i : F.L) {v : E.H → ℝ}
    (hv : vnorm v ≤ 1) {x : X} (hx : 0 < μ x) (hz : 0 ≤ ζ)
    (hh : B.Heavy μ b ζ x) (t : E.Choice b) (hc : E.Controlled μ b ζ i t x) :
    vnorm (lastMap (E.output i) v *ᵥ E.chunk μ b t x -
      (E.prune μ b i v t).eval x) ≤ b.raw*((b.p+2:ℝ)*ζ) := by
  have hr := Numeric.raw b
  rw [prune]
  split
  · rw [Piece.eval_post,← Matrix.mulVec_sub]
    exact (lastMap_op (output_op he i) hv).eval
      ((error_block F hb hx hh hz t).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ_of_le he.slots) hz))
  · rename_i ht
    rw [Piece.eval_fixed, sub_zero, lastMap_apply]
    refine (hc ht v hv).trans ?_
    rw [← mul_assoc]
    exact le_mul_of_one_le_left hz (one_le_mul_of_one_le_of_one_le hr
      (by linarith only [Nat.cast_nonneg (α := ℝ) b.p]))

lemma error (hb : B.Valid μ b) (he : E.Valid b) (i : F.L) {v : E.H → ℝ}
    (hv : vnorm v ≤ 1) {x : X} (hx : 0 < μ x) (hz : 0 ≤ ζ)
    (hh : B.Heavy μ b ζ x) (hc : ∀ t, E.Controlled μ b ζ i t x) :
    vnorm (component (F := F) i *ᵥ E.apply v x -
      (E.expansion μ b i v).eval x) ≤ b.trimError ζ := by
  have hr := Numeric.raw b
  have hs : component (F := F) i *ᵥ E.apply v x =
      ∑ t, lastMap (E.output i) v *ᵥ E.chunk μ b t x := by
    rw [← Matrix.mulVec_sum,sum_chunk,lastMap_apply,apply,mulVec_mulVec]
    rfl
  rw [hs]
  change vnorm ((∑ t, lastMap (E.output i) v *ᵥ E.chunk μ b t x) -
    ∑ t, (E.prune μ b i v t).eval x) ≤ _
  rw [← sum_sub_distrib]
  refine (vnorm_sum _ _).trans ((sum_le_sum fun t _ =>
    per_term hb he i hv hx hz hh t (hc t)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,Pass.trimError,mul_assoc b.total]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (Numeric.choices b he.slots) (by positivity)).trans
      (Numeric.cover b)) (by positivity)

end Entry
end LogRank.ScaleTerminal
