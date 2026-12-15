module
public import LogRank.ScaleModel.Family

/-! Euclidean telescoping for mixed products, including words of length zero. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleTerminal
open ScaleModel Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleFock
open scoped Classical Matrix Kronecker


variable {I J X W : Type} [Fintype I] [Fintype J] [Fintype W] [Fintype X]
  [DecidableEq I] [DecidableEq J] {U : I → Type} {V : J → Type}
  [∀ i, Fintype (U i)] [∀ j, Fintype (V j)]

omit [∀ i, Fintype (U i)] in
lemma product_replace (u : ∀ i, U i → ℝ) (i : I) (v : U i → ℝ) (a : ∀ i, U i) :
    product (Function.update u i v) a =
      v (a i) * ∏ j ∈ univ.erase i, u j (a j) := by
  unfold product
  rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
  exact congrArg (v (a i) * ·) (prod_congr rfl fun j hj =>
    by rw [Function.update_of_ne (mem_erase.mp hj).1])

lemma product_single {u : ∀ i, U i → ℝ} (hu : ∀ i, vnorm (u i) ≤ 1)
    (i : I) (v : U i → ℝ) :
    vnorm (product u - product (Function.update u i v)) ≤ vnorm (u i - v) := by
  have he : product u - product (Function.update u i v) =
      product (Function.update u i (u i - v)) := by
    funext a
    rw [Pi.sub_apply,product_replace,product_replace,Pi.sub_apply,sub_mul]
    exact congrArg (· - _) (mul_prod_erase _ _ (mem_univ i)).symm
  rw [he,product_norm,← mul_prod_erase _ _ (mem_univ i),Function.update_self]
  refine mul_le_of_le_one_right (vnorm_nn _) (prod_le_one₀ (fun _ _ => vnorm_nn _) ?_)
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]
  exact hu j

lemma product_telescoping {u v : ∀ i, U i → ℝ} (hu : ∀ i, vnorm (u i) ≤ 1)
    (hv : ∀ i, vnorm (v i) ≤ 1) :
    vnorm (product u - product v) ≤ ∑ i, vnorm (u i - v i) := by
  suffices ∀ s : Finset I, (∀ i ∉ s, u i = v i) →
      vnorm (product u - product v) ≤ ∑ i ∈ s, vnorm (u i - v i) from
    this univ (by simp)
  intro s
  induction s using Finset.induction_on generalizing u with
  | empty =>
    intro hs
    have he : u = v := funext fun i => hs i (notMem_empty _)
    simp [he]
  | @insert i s hi ih =>
    intro hs
    let w := Function.update u i (v i)
    have hw (j : I) : vnorm (w j) ≤ 1 := by
      by_cases he : j = i
      · subst j; simpa [w] using hv i
      · simpa [w,he] using hu j
    have he (j : I) (hj : j ∉ s) : w j = v j := by
      by_cases he : j = i
      · subst j; simp [w]
      · simpa [w,he] using hs j (by simp [hj,he])
    rw [sum_insert hi]
    refine (vnorm_triangle _ (product w) _).trans (add_le_add (product_single hu i _) ?_)
    refine (ih hw he).trans (le_of_eq (sum_congr rfl fun j hj => ?_))
    have hji : j ≠ i := by rintro rfl; exact hi hj
    simp [w,hji]



lemma pairing_change {A : Matrix (∀ j, V j) (∀ i, U i) ℝ} (hA : Small A)
    {u u' : ∀ i, U i → ℝ} {v v' : ∀ j, V j → ℝ}
    (hu : ∀ i, vnorm (u i) ≤ 1) (hu' : ∀ i, vnorm (u' i) ≤ 1)
    (hv : ∀ j, vnorm (v j) ≤ 1) (hv' : ∀ j, vnorm (v' j) ≤ 1) :
    |product v ⬝ᵥ A *ᵥ product u - product v' ⬝ᵥ A *ᵥ product u'| ≤
      (∑ i, vnorm (u i-u' i)) + ∑ j, vnorm (v j-v' j) := by
  have he : product v ⬝ᵥ A *ᵥ product u - product v' ⬝ᵥ A *ᵥ product u' =
      product v ⬝ᵥ A *ᵥ (product u-product u') + (product v-product v') ⬝ᵥ A *ᵥ product u' := by
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
    abel
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ((dot_bound _ _).trans ?_)
    ((dot_bound _ _).trans ?_))
  · exact (mul_le_of_le_one_left (vnorm_nn _) (product_unit hv)).trans
      ((vnorm_small hA _).trans (product_telescoping hu hu'))
  · exact (mul_le_of_le_one_right (vnorm_nn _)
      ((vnorm_small hA _).trans (product_unit hu'))).trans (product_telescoping hv hv')

lemma actual_change (μ : Law X) {A : Matrix (∀ j, V j) (∀ i, U i) ℝ} (hA : Small A)
    {u u' : ∀ i, X → U i → ℝ} {v v' : ∀ j, X → V j → ℝ}
    (hu : ∀ i, Bdd μ (u i) 1) (hu' : ∀ i, Bdd μ (u' i) 1)
    (hv : ∀ j, Bdd μ (v j) 1) (hv' : ∀ j, Bdd μ (v' j) 1)
    {ε : ℝ}
    (he : ∀ i, μ.E (fun x => vnorm (u i x-u' i x)) ≤ ε)
    (he' : ∀ j, μ.E (fun x => vnorm (v j x-v' j x)) ≤ ε) :
    |actualTest μ A u v - actualTest μ A u' v'| ≤
      (Fintype.card I + Fintype.card J : ℝ) * ε := by
  unfold actualTest
  rw [← Law.E_sub]
  refine (μ.abs_E_le _).trans ((μ.E_mono fun x hx =>
    pairing_change hA (fun i => hu i x hx) (fun i => hu' i x hx)
      (fun i => hv i x hx) (fun i => hv' i x hx)).trans ?_)
  rw [Law.E_add, Law.E_sum, Law.E_sum, add_mul]
  exact add_le_add (by simpa only [card_univ,nsmul_eq_mul] using sum_le_card_nsmul (univ : Finset I) _ _ (fun i _ => he i))
    (by simpa only [card_univ,nsmul_eq_mul] using sum_le_card_nsmul (univ : Finset J) _ _ (fun j _ => he' j))

open MvPolynomial in
lemma actual_constant (μ : Law X) (A : Matrix (∀ j, V j) (∀ i, U i) ℝ)
    (u : ∀ i, U i → ℝ) (v : ∀ j, V j → ℝ) :
    actualTest μ A (fun i _ => u i) (fun j _ => v j) =
      formalTest (W := W) A (fun i a => C (u i a)) (fun j b => C (v j b)) := by
  simp only [actualTest, formalTest, Law.E_const, ← map_prod, inner_C_C,
    dotProduct, mulVec_apply, Matrix.row_apply, product, Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end LogRank.ScaleTerminal
