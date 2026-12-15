module

public import LogRank.ScaleAffine.Derivative

/-!
# A one-slot substitution contracts the two affine slopes
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAffine
open MvPolynomial Finset Matrix ScaleFock Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel
open scoped Classical Matrix

open Function

variable {D V W Z U I J : Type} [Fintype W] [Fintype U] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]
  (P : Formal D V W Z) (b : ℝ) (S T : Slopes U V)
  (f : I → Tag D V) (g : J → Tag D V)

lemma productMat_change (x : I → Z) (y : J → Z) (i : I) (t : Tag D V)
    (h : (f i).plain = t.plain) :
    productMat (paint P b S ∘ f) (paint P b T ∘ g) x y -
      productMat (paint P b S ∘ update f i t) (paint P b T ∘ g) x y =
      b^2 * ∑ j, ∑ u,
        productMat (paint P b S ∘ update f i (.fixed ((S.get (f i) - S.get t) u)))
          (paint P b T ∘ update g j (.fixed (T.get (g j) u))) x y := by
  simp only [productMat,of_apply,Function.comp_apply,update_prod]
  rw [← ScaleFock.inner_sub_left,← mul_prod_erase univ
    (fun k => paint P b S (f k) (x k)) (mem_univ i),← sub_mul,paint_sub P b S h]
  rw [pair_fresh P b S T]
  simp only [update_prod]

variable [Fintype Z] [Fintype V]

lemma switch_two {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (p : α → β → γ → ℝ) :
    ∑ a, ∑ b, ∑ c, p a b c = ∑ c, ∑ a, ∑ b, p a b c := by
  rw [sum_comm (s := (univ : Finset γ))]
  exact sum_congr rfl fun _ _ => sum_comm

/-- In the full scalar identity, the dependence on the latent coordinates is
through the cross-covariance of the two slots. -/
lemma pairing_change (A : Matrix (J → Z) (I → Z) ℝ) (i : I) (t : Tag D V)
    (h : (f i).plain = t.plain) :
    pairing P b S T A f g - pairing P b S T A (update f i t) g =
      b^2 * ∑ j, probe (kernel P b S T A f g i j)
        (link S T (f i) (g j) - link S T t (g j)) := by
  simp only [link,← cross_sub_left,(kernel_resolves P b S T g A f i _).cross]
  unfold kernel pairing test
  simp only [← sum_sub_distrib,← mul_sub,productMat_change P b S T f g _ _ i t h]
  simp only [Finset.mul_sum]
  rw [switch_two]
  refine sum_congr rfl fun j _ => ?_
  rw [switch_two]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    mul_left_comm _ _ _

end LogRank.ScaleAffine
