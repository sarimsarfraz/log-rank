module
public import LogRank.TangentArity.Safety

/-! A designated low slot controls both real parts of a complex group test. -/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


open Prune ScaleTransfer.Coord

variable {A I B X : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype B] [Fintype X] {μ : Law X} {u : Signal μ I} {t : ℕ}
  {S : Finset A} {F : Matrix (A → I) I ℝ}
  {g : Words I S → Fin t → I × B} {y : Words I Sᶜ → ℝ}
  {i : Fin t} {j : A}
  {δ : ℝ}

omit [Fintype I] [DecidableEq I] [Fintype B] in
lemma axis_pair (z : I → ℂ) (w : B → ℂ) (b : Bool) :
    axisPart (pair z w) b = prodVec (reVec z) (axisPart w b) +
      prodVec (imVec z) (if b then -imVec w else reVec w) := by
  cases b <;> ext i <;>
    simp [axisPart,reVec,imVec,pair,prodVec,Complex.mul_im,Complex.mul_re,sub_eq_add_neg]

lemma vnorm_add_sq {V : Type} [Fintype V] (v w : V → ℝ) :
    vnorm (v+w)^2 ≤ 2*(vnorm v^2+vnorm w^2) := by
  refine (pow_le_pow_left₀ (vnorm_nn _) (vnorm_add v w) 2).trans ?_
  nlinarith only [sq_nonneg (vnorm v - vnorm w)]

lemma Safe.estimate (h : Safe S g i j) (hg : Function.Injective g)
    (u₀ : I) (hy : vnorm y ≤ 1) {z : I → ℂ} {w : B → ℂ}
    (hw : cnorm w ≤ 1) (x : I → ℝ) (b : Bool) :
    vnorm (test (face (extract F S g y) i) x (axisPart (pair z w) b))^2 ≤
      2*(vnorm (test (face F j) x (reVec z))^2 + vnorm (test (face F j) x (imVec z))^2) := by
  have hw' : vnorm (if b then -imVec w else reVec w) ≤ 1 := by
    split
    · rw [vnorm_neg]
      exact (imVec_norm _).trans hw
    exact (reVec_norm _).trans hw
  have hr := h.bound hg u₀ hy F x (reVec z) ((axisPart_norm w b).trans hw)
  have hi := h.bound hg u₀ hy F x (imVec z) hw'
  rw [axis_pair,test,mulVec_add]
  exact (vnorm_add_sq _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (pow_le_pow_left₀ (vnorm_nn _) hr 2) (pow_le_pow_left₀ (vnorm_nn _) hi 2))
    (by norm_num))

def Diffuse (u : Signal μ I) (F : Matrix (A → I) I ℝ) (δ : ℝ) (z : I → ℂ) : Prop :=
  cnorm z ≤ 1 ∧ ∀ j b, quad (front u (face F j)) (axisPart z b) ≤ δ^2

lemma Safe.mean (h : Safe S g i j) (hg : Function.Injective g)
    (u₀ : I) (hy : vnorm y ≤ 1) {z : I → ℂ} {w : B → ℂ}
    (hz : Diffuse u F δ z) (hw : cnorm w ≤ 1) (b : Bool) :
    quad (front u (face (extract F S g y) i)) (axisPart (pair z w) b) ≤ 4*δ^2 := by
  have hr := hz.2 j true
  have hi := hz.2 j false
  simp only [axisPart,ite_true,Bool.false_eq_true,ite_false,front_quad] at hr hi
  rw [front_quad]
  refine (μ.E_mono (fun x _ => h.estimate (F:=F) (z:=z) hg u₀ hy hw (u.v x) b)).trans ?_
  rw [Law.E_mul_left,Law.E_add]
  unfold test
  linarith only [hr,hi]

end LogRank.TangentArity.Cut
