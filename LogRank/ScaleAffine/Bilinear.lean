module

public import LogRank.ScaleAffine.Pair
public import LogRank.ScaleAffine.Cross

/-!
# Resolution of two linear slots against an arbitrary matrix test
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAffine
open MvPolynomial Finset Matrix ScaleFock Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel
open scoped Classical Matrix


open Function

variable {I J Z W V : Type} [Fintype I] [Fintype J] [Fintype W]
  [Fintype Z] [Fintype V] [DecidableEq I] [DecidableEq J]

lemma basis_sum {K : (V → ℝ) → ℝ} (ha : ∀ x y, K (x+y) = K x + K y)
    (hs : ∀ r : ℝ, ∀ x, K (r • x) = r * K x) (v : V → ℝ) :
    K v = ∑ i, v i * K (Pi.single i 1) := by
  let L : (V → ℝ) →ₗ[ℝ] ℝ := ⟨⟨K,ha⟩,hs⟩
  have h : ∑ i, v i • Pi.single i (1:ℝ) = v := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    K v = L (∑ i, v i • Pi.single i (1:ℝ)) := by rw [h]; rfl
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul]; rfl

lemma resolve_test (A : Matrix (J → Z) (I → Z) ℝ)
    (f : I → Z → MvPolynomial W ℝ) (g : J → Z → MvPolynomial W ℝ)
    (L : (V → ℝ) →ₗ[ℝ] (Z → MvPolynomial W ℝ)) (i : I) (j : J) :
    Resolves (fun x y => test A (update f i (L x)) (update g j (L y))) := by
  let K := fun x y => test A (update f i (L x)) (update g j (L y))
  have h₁ (x y : V → ℝ) : K x y = ∑ k, x k * K (Pi.single k 1) y := by
    apply basis_sum (K := fun z => K z y) _ _ x
    · intro u v
      unfold K
      rw [map_add,test_add_left]
    intro r u
    unfold K
    rw [map_smul,test_scale_left]
  have h₂ (x y : V → ℝ) : K x y = ∑ k, y k * K x (Pi.single k 1) := by
    apply basis_sum (K := K x) _ _ y
    · intro u v
      unfold K
      rw [map_add,test_add_right]
    intro r u
    unfold K
    rw [map_smul,test_scale_right]
  change Resolves K
  intro x y
  rw [h₁,probe]
  refine sum_congr rfl fun k _ => ?_
  rw [h₂,Finset.mul_sum]
  exact sum_congr rfl fun l _ => by rw [vecMulVec,of_apply,mul_assoc]

end LogRank.ScaleAffine
