module
public import LogRank.ScaleWeight.Complex

/-! Cost of freezing a varying complex output against a sum of product maps. -/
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

def Replaces (ν : Law X) (g : X → Z → ℂ) (t : Z → ℂ) (ε : ℝ) : Prop :=
  ∀ r : Z → ℝ, vnorm r ≤ 1 → ν.E (fun x => ‖(g x - t) ⬝ᵥ lift r‖) ≤ ε

lemma Replaces.cost (h : Replaces ν g t ε) (r : Z → ℝ) :
    ν.E (fun x => ‖(g x - t) ⬝ᵥ lift r‖) ≤ vnorm r * ε := by
  obtain ⟨s,hs,hr⟩ := unit_direction r
  have he : lift r = (vnorm r : ℂ) • lift s := by
    conv_lhs => rw [hr]
    funext i
    simp [lift]
  simp only [he,dotProduct_smul,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (vnorm_nn _),Law.E_mul_left]
  exact mul_le_mul_of_nonneg_left (h _ hs) (vnorm_nn _)

lemma eval_product (A : Matrix W V ℝ) (H : Matrix Z U ℝ) (x : V → ℝ) (y : U → ℝ)
    (f : W → ℂ) (g : Z → ℂ) :
    evalPair (A ⊗ₖ H) x y f g = (f ⬝ᵥ lift (A *ᵥ x)) * (g ⬝ᵥ lift (H *ᵥ y)) := by
  rw [evalPair,kron_prodVec,← dot_pair]
  congr 1
  funext i
  simp [lift,prodVec,pair]

lemma replace_one {A : Matrix W V ℝ} {H : Matrix Z U ℝ} (ha : Op A R) (hh : Op H R)
    (hv : Bdd ν v 1) (hy : vnorm y ≤ 1) (hf : ∀ x, 0 < ν x → cnorm (f x) ≤ 1)
    (h : Replaces ν g t ε) (he : 0 ≤ ε) :
    ν.E (fun x => ‖evalPair (A ⊗ₖ H) (v x) y (f x) (g x) -
      evalPair (A ⊗ₖ H) (v x) y (f x) t‖) ≤ R^2 * ε := by
  have ht : vnorm (H *ᵥ y) ≤ R := by simpa using hh.eval hy
  rw [sq,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((h.cost _).trans (mul_le_mul_of_nonneg_right ht he)) ha.nn)
  rw [← Law.E_mul_left]
  refine ν.E_mono fun x hx => ?_
  rw [eval_product,eval_product,← mul_sub,← sub_dotProduct,norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  apply (cs _ _).trans
  rw [cnorm_lift]
  apply (mul_le_of_le_one_left (vnorm_nn _) (hf x hx)).trans
  simpa using ha.eval (hv x hx)

lemma eval_sum (C : I → Matrix (W × Z) (V × U) ℝ) (x : V → ℝ) (y : U → ℝ)
    (f : W → ℂ) (g : Z → ℂ) :
    evalPair (∑ i, C i) x y f g = ∑ i, evalPair (C i) x y f g := by
  have he (z : I → W × Z → ℝ) : lift (∑ i, z i) = ∑ i, lift (z i) := by
    funext i
    simp [lift]
  rw [evalPair,sum_mulVec,he,dotProduct_sum]
  rfl

lemma replace_sum {d : Factors W Z V U} (hd : d.Cost R)
    (hv : Bdd ν v 1) (hy : vnorm y ≤ 1) (hf : ∀ x, 0 < ν x → cnorm (f x) ≤ 1)
    (h : Replaces ν g t ε) (he : 0 ≤ ε) :
    ν.E (fun x => ‖evalPair d.matrix (v x) y (f x) (g x) -
      evalPair d.matrix (v x) y (f x) t‖) ≤ R^4 * ε := by
  simp only [Factors.matrix,eval_sum,← sum_sub_distrib]
  apply (ν.E_mono fun x _ => norm_sum_le _ _).trans
  rw [Law.E_sum_finset]
  apply (sum_le_sum fun i _ => replace_one (hd.2.1 i) (hd.2.2 i) hv hy hf h he).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hd.1 (by positivity : 0 ≤ R^2*ε)).trans_eq (by ring)

end LogRank.ScaleWeight
