module
public import LogRank.TangentOptimize.Stationary

/-! Weighted pairings and linear operations on marked fields. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


def pair (μ : Law X) (f g : X → V → ℝ) := μ.E (fun x => f x ⬝ᵥ g x)

lemma pair_cs (μ : Law X) (f g : X → V → ℝ) :
    |pair μ f g| ≤ rms μ f * rms μ g := rms_cs _ _ _

lemma pair_sub (μ : Law X) (f g h : X → V → ℝ) :
    pair μ f (g-h) = pair μ f g - pair μ f h := by
  simp only [pair,Pi.sub_apply,dotProduct_sub,Law.E_sub]

lemma pair_sub_left (μ : Law X) (f g h : X → V → ℝ) :
    pair μ (f-g) h = pair μ f h - pair μ g h := by
  simp only [pair,Pi.sub_apply,sub_dotProduct,Law.E_sub]

lemma pair_add (μ : Law X) (f g h : X → V → ℝ) :
    pair μ f (g+h) = pair μ f g + pair μ f h := by
  simp only [pair,Pi.add_apply,dotProduct_add,Law.E_add]

lemma pair_smul (μ : Law X) (f g : X → V → ℝ) (c : ℝ) :
    pair μ f (c • g) = c * pair μ f g := by
  simp only [pair,Pi.smul_apply,dotProduct_smul,smul_eq_mul,Law.E_mul_left]

lemma pair_bound {μ : Law X} {f g : X → V → ℝ} {a b : ℝ}
    (hh : rms μ f ≤ a) (hg : rms μ g ≤ b) : |pair μ f g| ≤ a*b :=
  (pair_cs _ _ _).trans (mul_le_mul hh hg (rms_nn _ _) ((rms_nn _ _).trans hh))

lemma pair_move (μ : Law X) (f : X → U × Y → ℝ) (g : X → U × V → ℝ)
    (A : X → Matrix Y V ℝ) :
    pair μ f (move A g) = pair μ (move (fun x => (A x)ᵀ) f) g := by
  simp only [pair,move_apply,mv_dot,marked,kron_trans,transpose_one]

lemma pair_adjoint (μ : Law X) (f : X → U × V → ℝ) (g : X → U × Y → ℝ)
    (A : X → Matrix Y V ℝ) :
    pair μ f (move (fun x => (A x)ᵀ) g) = pair μ (move A f) g := by
  rw [pair_move]
  simp only [transpose_transpose]

lemma rms_move {A : X → Matrix Y V ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hA : ∀ x, 0 < μ x → Op (A x) a) (g : X → U × V → ℝ) :
    rms μ (move A g) ≤ a * rms μ g := by
  refine rms_comp ha fun x hx => ?_
  rw [move_apply]
  exact (marked_op _ (hA _ hx)).apply _

omit [Fintype X] [Fintype Y] [Fintype U] in
lemma move_comp (A : X → Matrix Y V ℝ) (B : X → Matrix V Z ℝ) (g : X → U × Z → ℝ) :
    move (fun x => A x * B x) g = move A (move B g) := by
  ext x i
  exact congrFun (congrFun (lift_move (A x) B g).symm x) i

omit [Fintype X] [Fintype Y] [Fintype U] in
lemma move_sub (A : X → Matrix Y V ℝ) (g h : X → U × V → ℝ) :
    move A (g-h) = move A g - move A h := by
  ext x i
  simp [move,liftField,mul_sub,Finset.sum_sub_distrib]

omit [Fintype X] [Fintype Y] [Fintype U] in
lemma move_plus (A B : X → Matrix Y V ℝ) (g : X → U × V → ℝ) :
    move (A+B) g = move A g + move B g := by
  ext x i
  simp [move,liftField,add_mul,Finset.sum_add_distrib]

omit [Fintype X] [Fintype Y] [Fintype U] in
lemma move_smul (A : X → Matrix Y V ℝ) (g : X → U × V → ℝ) (c : ℝ) :
    move (c • A) g = c • move A g := by
  ext x i
  simp [move,liftField,mul_assoc,Finset.mul_sum]

end LogRank.TangentOptimize
