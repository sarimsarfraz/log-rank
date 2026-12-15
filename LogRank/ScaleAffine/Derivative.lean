module

public import LogRank.ScaleAffine.Tags
public import LogRank.ScaleAffine.Bilinear

/-!
# Differentiating a word one fresh Gaussian coordinate at a time
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAffine
open MvPolynomial Finset Matrix ScaleFock Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel
open scoped Classical Matrix


open Function

variable {D V W Z U I J : Type} [Fintype W] [Fintype U]
  (P : Formal D V W Z) (b : ℝ) (S T : Slopes U V)

def axis (W : Type) (u : U) : W ⊕ U → ℝ := Sum.elim (fun _ => 0) (Pi.single u 1)

lemma direction_axis (u : U) (q : MvPolynomial (W ⊕ U) ℝ) :
    direction (axis W u) q = pderiv (.inr u) q := by
  simp [ScaleFock.direction,axis,Fintype.sum_sum_type,Pi.single_apply,ite_mul,apply_ite C]

lemma direction_paint (t : Tag D V) (z : Z) (u : U) :
    direction (axis W u) (paint P b T t z) =
      C b * paint P b T (.fixed (T.get t u)) z := by
  rw [paint,direction_add,axis,direction_inr_rename_inl,zero_add,fresh,direction_scale,
    direction_sum,paint_fixed]
  simp only [direction_mul,direction_inr_rename_inl,direction_X,mul_zero,add_zero,Sum.elim_inr]
  simp [Pi.single_apply,ite_mul,apply_ite C,Formal.renameL]

variable [Fintype J] [DecidableEq J] (g : J → Tag D V) (y : J → Z)

lemma direction_word (u : U) :
    pderiv (.inr u) (∏ j, paint P b T (g j) (y j)) =
      ∑ j, C b * ∏ k, paint P b T (update g j (.fixed (T.get (g j) u)) k) (y k) := by
  rw [← direction_axis,direction_product]
  refine sum_congr rfl fun j _ => ?_
  rw [direction_paint,update_prod,mul_assoc]

lemma pair_fresh (a : U → V → ℝ) (z : Z) (p : MvPolynomial (W ⊕ U) ℝ) :
    ScaleFock.inner (fresh P a b z * p) (∏ j, paint P b T (g j) (y j)) =
      b^2 * ∑ j, ∑ u,
        ScaleFock.inner (paint P b S (.fixed (a u)) z * p)
          (∏ k, paint P b T (update g j (.fixed (T.get (g j) u)) k) (y k)) := by
  rw [fresh,mul_assoc,inner_scale_left,Finset.sum_mul,inner_sum_left,sq,mul_assoc]
  congr 1
  rw [sum_comm (s := (univ : Finset J)),Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_assoc,inner_X_mul,direction_word,inner_sum_right,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [inner_scale_right,paint_fixed]
  rfl

variable [Fintype I] [DecidableEq I] [Fintype Z]
  (A : Matrix (J → Z) (I → Z) ℝ) (f : I → Tag D V)

lemma kernel_resolves [Fintype V] (i : I) (j : J) :
    Resolves (kernel P b S T A f g i j) := by
  have h : kernel P b S T A f g i j =
      (fun x y => test A (update (paint P b S ∘ f) i (P.renameL U x))
        (update (paint P b T ∘ g) j (P.renameL U y))) := by
    funext x y
    simp only [ScaleAffine.kernel,pairing,comp_update,paint_fixed]
  rw [h]
  exact resolve_test _ _ _ _ _ _

end LogRank.ScaleAffine
