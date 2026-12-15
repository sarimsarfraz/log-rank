module
public import LogRank.ScaleModel.BundleGauge

/-! Cut tests with an arbitrary number of high partners. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts
namespace Channel
variable {X I Z V U : Type} [Fintype X] [Fintype I] [DecidableEq I] [Fintype Z]
  [Fintype U] [Fintype V] {p : ℕ} {T : I → Channel Z p}

def realValue (T : I → Channel Z p) (u : X → ∀ i, (T i).U → ℝ)
    (g : X → ∀ i, (T i).J → ℝ) (x : X) (w : ∀ i, (T i).H → ℝ) :=
  product fun i => slice (T i).matrix (prodVec (power p (u x i)) (g x i)) *ᵥ w i

def difference (μ : Law X) (L : Matrix (I → Z) (U × V) ℝ)
    (z : X → V → ℝ) (a : X → U → ℝ) (T : I → Channel Z p)
    (u : X → ∀ i, (T i).U → ℝ) (g : X → ∀ i, (T i).J → ℝ)
    (w : X → ∀ i, (T i).H → ℝ) :=
  (μ.E fun x => realValue T u g x (w x) ⬝ᵥ (slice L (a x) *ᵥ z x)) -
    ∑ i, μ.E fun x => μ.E fun y =>
      realValue T u g y (Function.update (w y) i (w x i)) ⬝ᵥ
        (slice L (a y) *ᵥ z x)

omit [Fintype Z] [Fintype U] [Fintype V] in
lemma mixed_update (w v : ∀ i, (T i).H → ℝ) (i : I) :
    mixedWord i w v = product (Function.update v i (w i)) := by
  apply congrArg product
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [hj]

lemma flat_discrepancy (μ : Law X) (L : Matrix (I → Z) (U × V) ℝ)
    (z : X → V → ℝ) (a : X → U → ℝ)
    (u : X → ∀ i, (T i).U → ℝ) (g : X → ∀ i, (T i).J → ℝ)
    (w : X → ∀ i, (T i).H → ℝ) :
    ScaleCuts.discrepancy μ (crossing L (flat T)) z a w
      (fun x => actualSlots T (u x) (g x)) = difference μ L z a T u g w := by
  have he : (fun i j : I => Classical.propDecidable (i=j)) =
      (inferInstance : DecidableEq I) := Subsingleton.elim _ _
  have he' : (fun i j : Index I p => Classical.propDecidable (i=j)) =
      (inferInstance : DecidableEq (Index I p)) := Subsingleton.elim _ _
  unfold ScaleCuts.discrepancy
  rw [he,he']
  simp only [mixed_update (T := T),crossing_apply,mv_dot (flat T)ᵀ,transpose_transpose,flat_apply,
    difference,realValue]

omit [Fintype Z] in
lemma opC_sum {H J : Type} [Fintype H]
    (A : Matrix Z H ℝ) (s : Finset J) (v : J → H → ℂ) :
    opC A (∑ j ∈ s, v j) = ∑ j ∈ s, opC A (v j) :=
  Matrix.mulVec_sum _ _ _

lemma flat_witness (μ : Law X) (L : Matrix (I → Z) (U × V) ℝ)
    (z : X → V → ℝ) (a : U → ℝ)
    (w : X → ∀ i, (T i).H → ℂ)
    {t : X → ∀ a, Slot T a → ℂ} {u : X → ∀ i, (T i).Low → ℂ}
    (he : ∀ x, opC (bundle T) (product (t x)) = product (u x)) :
    witness μ (crossing L (flat T)) z a w t =
      cE μ (fun x => lift (z x) ⬝ᵥ opC (slice L a)ᵀ
        (delta T (cmean μ (fun x => product (u x))) (fun i => cmean μ (fun x => w x i))
          (u x) (w x))) := by
  have eqI : (fun i j : I => Classical.propDecidable (i=j)) =
      (inferInstance : DecidableEq I) := Subsingleton.elim _ _
  have eqJ : (fun i j : Index I p => Classical.propDecidable (i=j)) =
      (inferInstance : DecidableEq (Index I p)) := Subsingleton.elim _ _
  have hm : opC (bundle T) (cmean μ (fun x => product (t x))) =
      cmean μ (fun x => product (u x)) := by
    simp only [← he,opC,cmean_map]
  unfold witness
  rw [eqI,eqJ]
  simp only [cE]
  refine sum_congr rfl fun x _ => ?_
  congr 1
  rw [show (fun y => ((crossing L (flat T) *ᵥ prodVec (z x) a) y : ℂ)) =
    lift (crossing L (flat T) *ᵥ prodVec (z x) a) from rfl,crossing_dotC,← delta_eq]
  simp only [opC_sub,opC_sum,flat_applyC,he,hm]

end Channel
end LogRank.ScaleModel
