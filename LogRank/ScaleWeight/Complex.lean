module
public import LogRank.ScaleWeight.Subtraction
public import LogRank.ScaleTransfer.Tensor

/-! A fixed complex complement costs at most twice the real slice estimate. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleWeight
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleAlgebra ScaleTransfer ScaleSigns ScaleSlice
open SongZhang.Bridge

variable {X I J V U W Z : Type} [Fintype X] [Fintype I] [Fintype J]
  [Fintype V] [Fintype U] [Fintype W] [Fintype Z]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → W → ℝ} {z : X → Z → ℝ}
  {C : Matrix (W × Z) (V × U) ℝ} {M : Matrix I J ℝ}
  {a K D B R c b p T κ σ : ℝ} {n L : ℕ}

open ScaleTransfer.Coord
variable {y : U → ℝ} {f : X → W → ℂ} {g : X → Z → ℂ} {t : Z → ℂ}
  {N : Gauge U} {Q P ε : ℝ}

def evalPair (C : Matrix (W × Z) (V × U) ℝ) (x : V → ℝ) (y : U → ℝ)
    (w : W → ℂ) (t : Z → ℂ) := pair w t ⬝ᵥ lift (C *ᵥ prodVec x y)

lemma eval_sub (C D : Matrix (W × Z) (V × U) ℝ) (x : V → ℝ) (y : U → ℝ)
    (w : W → ℂ) (t : Z → ℂ) :
    evalPair (C-D) x y w t = evalPair C x y w t - evalPair D x y w t := by
  have hl (z z' : W × Z → ℝ) : lift (z-z') = lift z - lift z' := by
    funext i
    simp [lift]
  rw [evalPair,sub_mulVec,hl,dotProduct_sub]
  rfl

lemma eval_restrict (C : Matrix (W × Z) (V × U) ℝ) (x : V → ℝ)
    (y : U → ℝ) (w : W → ℂ) (t : Z → ℝ) :
    evalPair C x y w (lift t) = w ⬝ᵥ lift (restrict C y t *ᵥ x) := by
  simp only [evalPair,dotProduct,pair,lift,Fintype.sum_prod_type,contract_act,Complex.ofReal_sum,
    Complex.ofReal_mul,Finset.mul_sum,mul_assoc]

lemma eval_bound (C : Matrix (W × Z) (V × U) ℝ) (x : V → ℝ)
    (y : U → ℝ) {w : W → ℂ} (hw : cnorm w ≤ 1) (t : Z → ℝ) :
    ‖evalPair C x y w (lift t)‖ ≤ vnorm (restrict C y t *ᵥ x) := by
  rw [eval_restrict]
  refine (cs _ _).trans ?_
  rw [cnorm_lift]
  exact mul_le_of_le_one_left (vnorm_nn _) hw

lemma eval_parts (C : Matrix (W × Z) (V × U) ℝ) (x : V → ℝ)
    (y : U → ℝ) (w : W → ℂ) (t : Z → ℂ) :
    evalPair C x y w t = evalPair C x y w (lift fun i => (t i).re) +
      Complex.I * evalPair C x y w (lift fun i => (t i).im) := by
  simp only [evalPair,dotProduct,pair,lift,Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← Complex.re_add_im (t i.2)]
  ring

theorem Controls.complex (h : Controls μ v K b κ N C)
    (hν : Change μ ν (K^(b/2))) (hy : N.adm y)
    (hf : ∀ x, 0 < ν x → cnorm (f x) ≤ 1) (ht : cnorm t ≤ 1) :
    ν.E (fun x => ‖evalPair C (v x) y (f x) t‖) ≤ 18*κ := by
  have hr := h ν hν y hy _ ((ScaleCuts.part_bounds t).1.trans ht)
  have hi := h ν hν y hy _ ((ScaleCuts.part_bounds t).2.trans ht)
  rw [show 18*κ = 9*κ + 9*κ by ring]
  apply le_trans _ (add_le_add hr hi)
  rw [← Law.E_add]
  refine ν.E_mono fun x hx => ?_
  rw [eval_parts]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,one_mul]
  exact add_le_add (eval_bound _ _ _ (hf x hx) _) (eval_bound _ _ _ (hf x hx) _)

end LogRank.ScaleWeight
