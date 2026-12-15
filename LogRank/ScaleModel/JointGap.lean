module
public import LogRank.ScaleModel.Twin

/-! The separated-sample expression is linear at every output position. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleTransfer
variable {X Z H J : Type} [Fintype X] [Fintype Z] [Fintype H] [Fintype J] [DecidableEq J]
  {μ : Law X} {K : X → Matrix (J → Z) H ℝ} {f : J → TwinField X Z}
  {z r : X → H → ℝ} {x y : X} {B R M : ℝ}

def offSample (j : J) (x y : X) := Function.update (fun _ => x) j y

def sampleWord (f : J → TwinField X Z) (x : X) (v : J → X) :=
  product (fun j => f j x (v j))

def jointGap (μ : Law X) (K : X → Matrix (J → Z) H ℝ) (z : X → H → ℝ)
    (f : J → TwinField X Z) : ℝ :=
  (μ.E fun x => sampleWord f x (fun _ => x) ⬝ᵥ K x *ᵥ z x) -
    ∑ j, μ.E fun y => μ.E fun x =>
      sampleWord f x (offSample j x y) ⬝ᵥ K x *ᵥ z y

omit [Fintype X] [Fintype Z] in
lemma sample_update (f : J → TwinField X Z) (x : X) (v : J → X) (j : J)
    (g : TwinField X Z) (t : J → Z) :
    sampleWord (Function.update f j g) x v t =
      (∏ k : Rest j, f k.val x (v k.val) (t k.val)) * g x (v j) (t j) := by
  rw [sampleWord,product,← split_prod j]
  simp only [Function.update_self]
  congr 1
  exact Fintype.prod_congr _ _ fun k => by rw [Function.update_of_ne k.property]

omit [Fintype X] [Fintype Z] in
lemma sample_linear (f : J → TwinField X Z) (j : J) (g h : TwinField X Z) (c : ℝ)
    (x : X) (v : J → X) :
    sampleWord (Function.update f j (g+c • h)) x v =
      sampleWord (Function.update f j g) x v + c • sampleWord (Function.update f j h) x v := by
  funext t
  simp only [sample_update,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,mul_left_comm c]

lemma gap_linear (μ : Law X) (K : X → Matrix (J → Z) H ℝ) (z : X → H → ℝ)
    (f : J → TwinField X Z) (j : J) (g h : TwinField X Z) (c : ℝ) :
    jointGap μ K z (Function.update f j (g+c • h)) =
      jointGap μ K z (Function.update f j g) + c * jointGap μ K z (Function.update f j h) := by
  simp only [jointGap,sample_linear,add_dotProduct,smul_dotProduct,smul_eq_mul,Law.E_add,
    Law.E_mul_left,sum_add_distrib,← Finset.mul_sum]
  ring

lemma gap_sub (μ : Law X) (K : X → Matrix (J → Z) H ℝ) (z r : X → H → ℝ)
    (f : J → TwinField X Z) :
    jointGap μ K r f - jointGap μ K z f = jointGap μ K (r-z) f := by
  simp only [jointGap,Pi.sub_apply,Matrix.mulVec_sub,dotProduct_sub,Law.E_sub,
    Finset.sum_sub_distrib]
  ring

end LogRank.ScaleModel
