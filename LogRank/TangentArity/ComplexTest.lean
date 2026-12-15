module
public import LogRank.TangentArity.Failure
public import LogRank.ScaleTransfer.RealParts
public import LogRank.ScaleModel.ComplexTensor

/-! Extending the real alternative to a complex product test of the same field. -/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


open Prune ScaleTransfer.Coord

variable {X I : Type} [Fintype X] [Fintype I] {μ : Law X} {u : Signal μ I}
  {k q K D e R δ : ℝ} {b p m₀ A B t : ℕ}
  {W : Fin t → Type} [∀ i, Fintype (W i)]
  {G : Matrix (∀ i, W i) I ℝ}

def axisPart (v : I → ℂ) (b : Bool) := if b then Coord.reVec v else Coord.imVec v

def unitPhase (b : Bool) : ℂ := if b then 1 else Complex.I

lemma unitPhase_norm (b : Bool) : ‖unitPhase b‖ = 1 := by cases b <;> simp [unitPhase]

lemma axisPart_norm (v : I → ℂ) (b : Bool) : vnorm (axisPart v b) ≤ cnorm v := by
  cases b
  · exact Coord.imVec_norm v
  exact Coord.reVec_norm v

omit [Fintype I] in
lemma axisPart_sum (v : I → ℂ) : ∑ b, unitPhase b • lift (axisPart v b) = v := by
  rw [Fintype.sum_bool]
  change (1:ℂ) • lift (Coord.reVec v) + Complex.I • lift (Coord.imVec v) = _
  rw [one_smul,Coord.lift_parts]

omit [∀ i, Fintype (W i)] in
lemma product_expand (v : ∀ i, W i → ℂ) :
    product v = ∑ z : Fin t → Bool, (∏ i, unitPhase (z i)) •
      lift (product (fun i => axisPart (v i) (z i))) := by
  ext w
  simp only [product,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,lift,Complex.ofReal_prod,
    ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i z => unitPhase z * (axisPart (v i) z (w i):ℂ))]
  refine prod_congr rfl fun i _ => ?_
  exact (congrFun (axisPart_sum (v i)) _).symm

lemma Restricted.complex {x : X} (h : Restricted u G δ R x)
    (v : ∀ i, W i → ℂ) (hv : ∀ i, cnorm (v i) ≤ 1)
    (he : ∀ i b, quad (front u (face G i)) (axisPart (v i) b) ≤ 100*δ^2) :
    ‖lift (G *ᵥ u.v x) ⬝ᵥ product v‖ ≤ 2^t*R := by
  rw [product_expand,dotProduct_sum]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b:=∑ _z : Fin t → Bool, R) (sum_le_sum fun z _ => ?_) ?_
  · rw [dotProduct_smul,smul_eq_mul,norm_mul,norm_prod]
    simp only [unitPhase_norm,prod_const_one,one_mul,dot_lift,Complex.norm_real,Real.norm_eq_abs]
    exact h _ (fun i => (axisPart_norm (v i) (z i)).trans (hv i)) (fun i => he i _)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat]

end LogRank.TangentArity.Cut
