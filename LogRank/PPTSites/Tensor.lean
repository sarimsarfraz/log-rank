module
public import LogRank.PPTSites.Compact

/-! The product formulas define genuine positive matrices of trace one. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C D I J K L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]


namespace Sites

variable {X : Type} {B S R U : X → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (B j)] [∀ j, Fintype (S j)]
    [∀ j, DecidableEq (S j)] [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]
    [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)]

def matrixProduct (S : X → Type) [∀ j, Fintype (S j)] (P : Mat A) (Q : ∀ j, Mat (B j)) :
    Mat (System A B S) :=
  Matrix.of fun x y => P x.1 y.1 * ∏ j, ∏ i, Q j (x.2 j i) (y.2 j i)

lemma system_sum (f : A → ℂ) (g : ∀ j, S j → B j → ℂ) :
    (∑ x : System A B S, f x.1 * ∏ j, ∏ i, g j i (x.2 j i)) =
    (∑ a, f a) * ∏ j, ∏ i, ∑ b, g j i b := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.prod_sum,← Finset.mul_sum,← Finset.sum_mul]

lemma matrixProduct_mul (P P' : Mat A) (Q Q' : ∀ j, Mat (B j)) :
    matrixProduct S P Q * matrixProduct S P' Q' =
    matrixProduct S (P*P') (fun j => Q j * Q' j) := by
  ext x y
  simp only [matrixProduct,Matrix.mul_apply,of_apply]
  rw [← system_sum (f := fun a => P x.1 a * P' a y.1)
    (g := fun j i b => Q j (x.2 j i) b * Q' j b (y.2 j i))]
  refine sum_congr rfl fun z _ => ?_
  simp only [prod_mul_distrib]
  ring

omit [Fintype A] [∀ j, Fintype (B j)] [DecidableEq X] [∀ j, DecidableEq (S j)] in
lemma matrixProduct_adj (P : Mat A) (Q : ∀ j, Mat (B j)) :
    (matrixProduct S P Q)ᴴ = matrixProduct S Pᴴ (fun j => (Q j)ᴴ) := by
  ext x y
  simp only [matrixProduct,Matrix.conjTranspose_apply,of_apply,Complex.star_def,map_mul,map_prod]

lemma power_psd (α : State A) (β : ∀ j, State (B j)) : (power S α β).PosSemidef := by
  have he := posSemidef_self_mul_conjTranspose (matrixProduct S α.factor (fun j => (β j).factor))
  simp only [matrixProduct_adj,matrixProduct_mul,State.factor_right] at he
  exact he

lemma power_trace (α : State A) (β : ∀ j, State (B j)) : (power S α β).trace = 1 := by
  have he := system_sum (S := S) (B := B) (fun a => α.A a a) (fun j _ b => (β j).A b b)
  have hb (j : X) : ∑ b, (β j).A b b = 1 := (β j).tr
  rw [show ∑ a, α.A a a = 1 from α.tr] at he
  simpa only [power,trace,diag_apply,of_apply,hb,prod_const_one,mul_one] using he

def productState (S : X → Type) [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)] (α : State A)
    (β : ∀ j, State (B j)) : State (System A B S) := ⟨power S α β,power_psd α β,power_trace α β⟩

lemma separable_density : convexHull ℝ (powers A B S) ⊆ densities (System A B S) := by
  refine convexHull_min ?_ (densities_convex _)
  rintro _ ⟨⟨α,β⟩,rfl⟩
  exact (productState S α β).mem

end Sites
end LogRank.PPT
