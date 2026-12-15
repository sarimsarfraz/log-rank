module

public import LogRank.SongZhang.Least
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Product-index tensor algebra for the derivative test
-/

@[expose] public section
noncomputable section
namespace LogRank.CubeJets
open SongZhang SongZhang.Gram PowersEntropy Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {V W E F I J : Type}

/-- Tensor squares use product indices, with the fourth power grouped in pairs. -/
abbrev Two (E : Type) := E × E
abbrev Four (E : Type) := Two (Two E)

def prodVec (x : V → ℝ) (y : W → ℝ) : V × W → ℝ :=
  fun i => x i.1 * y i.2

/-- Output tensor with a fixed vector in its first coordinate. -/
def inject (s : V → ℝ) (H : Matrix W I ℝ) : Matrix (V × W) I ℝ :=
  Matrix.of fun p i => s p.1 * H p.2 i

/-- The symmetric projection, specified by its action on every column. -/
def sym (A : Matrix (Two V) I ℝ) : Matrix (Two V) I ℝ :=
  Matrix.of fun p i => (A p i + A p.swap i)/2

lemma kron_trans (A : Matrix V I ℝ) (B : Matrix W J ℝ) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := rfl

lemma kron_entry (A : Matrix V I ℝ) (B : Matrix W J ℝ) (p : V × W) (q : I × J) :
    (A ⊗ₖ B) p q = A p.1 q.1 * B p.2 q.2 := rfl

lemma sym_sym (A : Matrix (Two V) I ℝ) : sym (sym A) = sym A := by
  ext ⟨i,j⟩ k
  simp only [sym,of_apply,Prod.swap_prod_mk]
  ring

lemma sym_add (A B : Matrix (Two V) I ℝ) : sym (A + B) = sym A + sym B := by
  ext i j
  simp only [sym,of_apply,Matrix.add_apply]
  ring

lemma sym_sub (A B : Matrix (Two V) I ℝ) : sym (A - B) = sym A - sym B := by
  ext i j
  simp only [sym,of_apply,Matrix.sub_apply]
  ring

section
variable [Fintype V] [Fintype W]

lemma prod_dot (x x' : V → ℝ) (y y' : W → ℝ) :
    prodVec x y ⬝ᵥ prodVec x' y' = (x ⬝ᵥ x') * (y ⬝ᵥ y') := by
  simp only [dotProduct,prodVec,Fintype.sum_prod_type,sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma prod_vecMul (x : V → ℝ) (y : W → ℝ) (A : Matrix V I ℝ) (B : Matrix W J ℝ) :
    prodVec x y ᵥ* (A ⊗ₖ B) = prodVec (x ᵥ* A) (y ᵥ* B) := by
  funext p
  exact prod_dot x (A.col p.1) y (B.col p.2)

lemma kron_cost [Fintype I] [Fintype J] (A : Matrix V I ℝ) (B : Matrix W J ℝ) :
    hs2 (A ⊗ₖ B) = hs2 A * hs2 B := by
  rw [hs2_tr,kron_trans,← mul_kronecker_mul,trace_kronecker,← hs2_tr,← hs2_tr]

lemma inject_cost [Fintype I] (s : V → ℝ) (H : Matrix W I ℝ) :
    hs2 (inject s H) = (s ⬝ᵥ s) * hs2 H := by
  simp only [hs2,inject,of_apply,Fintype.sum_prod_type,dot_sq,mul_pow,sum_mul]
  simp only [mul_sum]

omit [Fintype W] in
lemma sym_mul (A : Matrix (Two I) V ℝ) (B : Matrix V J ℝ) : sym (A * B) = sym A * B := by
  ext i j
  simp only [sym,of_apply,Matrix.mul_apply,← sum_add_distrib,Finset.sum_div]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype V] [Fintype W] in
lemma inject_mul [Fintype I] (x : V → ℝ) (A : Matrix W I ℝ) (B : Matrix I J ℝ) :
    inject x (A * B) = inject x A * B := by
  ext i j
  simp only [inject,of_apply,Matrix.mul_apply,mul_sum,mul_assoc]

end

end LogRank.CubeJets
