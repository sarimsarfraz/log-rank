module

public import LogRank.ScaleTransfer.Placed

/-! Bounds for a pair tensor acting on one coordinate of a larger tensor. -/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G U I : Type} [Fintype H] [Fintype G] [Fintype U] [Fintype I]
  {T : H × G → ℂ} {b : ℝ}

/-- Bilinear operator bound, tested on every pair of vectors. -/
def BilBound (T : H × G → ℂ) (b : ℝ) : Prop :=
  ∀ x y, ‖pair x y ⬝ᵥ T‖ ≤ b * cnorm x * cnorm y

def row (T : H × G → ℂ) (i : H) (a : G) := T (i,a)

def act (T : H × G → ℂ) (u : G → ℂ) : H → ℂ := fun i => u ⬝ᵥ row T i

lemma dot_rows (T U : H × G → ℂ) :
    T ⬝ᵥ U = ∑ i, row T i ⬝ᵥ row U i := Fintype.sum_prod_type _

lemma pair_act (x : H → ℂ) (y : G → ℂ) (T : H × G → ℂ) :
    pair x y ⬝ᵥ T = x ⬝ᵥ act T y := by
  simp only [pair,act,row,dotProduct,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

lemma BilBound.act_le (h : BilBound T b) (hb : 0 ≤ b) (u : G → ℂ) :
    cnorm (act T u) ≤ b * cnorm u := by
  refine cnorm_dual_bound fun v hv => ?_
  rw [dotProduct_comm, ← pair_act]
  exact (h v u).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hb hv) (cnorm_nn _))

lemma BilBound.conjugate (h : BilBound T b) : BilBound (star T) b := by
  intro x y
  have hc := h (star x) (star y)
  rwa [← star_pair,star_dotProduct,norm_star,cnorm_star,cnorm_star,dotProduct_comm] at hc

lemma cnorm_rows (T : H × G → ℂ) :
    cnorm T ^ 2 = ∑ i, cnorm (row T i)^2 := by
  simp only [cnorm_sq,row,Fintype.sum_prod_type]

lemma cnorm_cols (T : H × G → ℂ) :
    cnorm T ^ 2 = ∑ j, cnorm (fun i => T (i,j)) ^ 2 := by
  simp only [cnorm_sq,Fintype.sum_prod_type]
  rw [sum_comm]

lemma BilBound.tensor (h : BilBound T b) (hb : 0 ≤ b) (Z : G × U → ℂ) :
    cnorm (fun a : H × U => act T (fun j => Z (j,a.2)) a.1)^2 ≤ b^2 * cnorm Z^2 := by
  rw [cnorm_cols, cnorm_cols Z, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  change cnorm (act T (fun j => Z (j,i)))^2 ≤ (b * cnorm (fun j => Z (j,i)))^2
  exact pow_le_pow_left₀ (cnorm_nn _) (h.act_le hb (fun j => Z (j,i))) 2

lemma BilBound.contract_power (h : BilBound T b) (hb : 0 ≤ b)
    (v : I → G → ℂ) (c : I → ℂ) (n : ℕ) :
    (∑ a, cnorm (copies v (fun i => c i * (v i ⬝ᵥ row T a)) n)^2) ≤
      b^2 * cnorm (copies v c (n+1))^2 := by
  let Z := mix c fun i => pair (v i) (pw n (v i))
  have he := h.tensor hb Z
  rw [cnorm_rows] at he
  rw [copies_succ]
  refine le_trans (le_of_eq ?_) he
  refine sum_congr rfl fun a _ => congrArg (fun w => cnorm w ^ 2) ?_
  funext u
  simp only [copies,Z,mix,pair,row,act,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,dotProduct,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end LogRank.ScaleTransfer.Coord
