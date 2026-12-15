module
public import LogRank.TangentArray.Forward

/-! Product defects under a linear reparametrization of the whole array. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArray
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock TangentSpan TangentQuantum ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W] [Fintype I]
    [Fintype J] {μ ν : Law X} {f : X → V → ℝ} {g : X → W → ℝ} {r s c : ℝ}
    {A : Matrix (X × U) X ℝ} {n j : ℕ}

def both (v : V → ℝ) (r : U × V → ℝ) (i : U × V × V) :=
  r (i.1,i.2.1)*v i.2.2 + v i.2.1*r (i.1,i.2.2)

omit [Fintype V] [Fintype U] in
lemma both_row (v : V → ℝ) (r : U × V → ℝ) (u : U) :
    (fun i => both v r (u,i)) = prodVec (fun j => r (u,j)) v + prodVec v (fun j => r (u,j)) := rfl

omit [Fintype V] [Fintype U] in
lemma both_sub (v : V → ℝ) (r t : U × V → ℝ) : both v (r-t) = both v r - both v t := by
  funext i
  simp only [both,Pi.sub_apply,sub_mul,mul_sub]
  abel

lemma both_norm (v : V → ℝ) (r : U × V → ℝ) :
    vnorm (both v r) ≤ 2 * vnorm v * vnorm r := by
  have hn := vnorm_nn v
  have ht := vnorm_nn r
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,norm_fibres,norm_fibres r,mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [both_row,← mul_pow]
  apply pow_le_pow_left₀ (vnorm_nn _)
  refine (vnorm_add _ _).trans_eq ?_
  rw [vnorm_prod,vnorm_prod]
  ring

omit [Fintype W] in
lemma both_map (M : Matrix W V ℝ) (a : ℝ) (v : V → ℝ) (r : U × V → ℝ) :
    both (a • (M *ᵥ v)) (a • (onMark U M *ᵥ r)) =
      a^2 • (onMark U (M ⊗ₖ M) *ᵥ both v r) := by
  funext ⟨u,i⟩
  refine congrFun (show (fun i => both (a • (M *ᵥ v)) (a • (onMark U M *ᵥ r)) (u,i)) =
    a^2 • (fun i => (onMark U (M ⊗ₖ M) *ᵥ both v r) (u,i)) from ?_) i
  have he : (fun j => (a • (onMark U M *ᵥ r)) (u,j)) =
      a • (M *ᵥ fun j => r (u,j)) := by
    funext j
    simp only [Pi.smul_apply,mark_apply]
  rw [both_row,he,mark_row,both_row,mulVec_add,kron_prodVec,kron_prodVec,
    prodVec_scale,prodVec_scale,sq,smul_add]

omit [Fintype U] [Fintype V] in
lemma defect (A : Matrix (X × U) X ℝ) (f : X → V → ℝ) (x : X) :
    leibniz A f f x = action A (fun t => prodVec (f t) (f t)) x - both (f x) (action A f x) := by
  funext i
  simp only [leibniz,Pi.sub_apply,both,sub_add_eq_sub_sub]

omit [Fintype W] in
lemma Supported.product (h : Supported μ A) {M : Matrix W V ℝ}
    (he : ∀ t, 0 < μ t → g t = r • (M *ᵥ f t)) {x : X} (hx : 0 < μ x) :
    leibniz A g g x = r^2 • (onMark U (M ⊗ₖ M) *ᵥ leibniz A f f x) := by
  have hp (t : X) (ht : 0 < μ t) :
      prodVec (g t) (g t) = r^2 • ((M ⊗ₖ M) *ᵥ prodVec (f t) (f t)) := by
    rw [he t ht,prodVec_scale,kron_prodVec,sq]
  rw [defect,defect,h.image hp x,h.image he x,he x hx,both_map,mulVec_sub,smul_sub]

end LogRank.TangentArray
