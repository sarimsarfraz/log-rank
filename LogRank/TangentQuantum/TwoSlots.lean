module
public import LogRank.TangentQuantum.Naming

/-! Two slots perpendicular to the program vector lose the square root of a binomial coefficient. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


lemma schur_two {A B : Mat X} (ha : A.PosSemidef) (hb : B.PosSemidef) (m : ℕ) :
    Dom (((m+2).choose 2 : ℝ) • (pwr B 2 ⊙ pwr A m)) (pwr (B+A) (m+2)) := by
  let T := fun j : ℕ => ((m+2).choose j : ℝ) • (pwr B j ⊙ pwr A (m+2-j))
  have he : pwr (B+A) (m+2) = ∑ j ∈ range (m+2+1), T j := by
    ext i k
    simp only [pwr_apply,Matrix.add_apply,add_pow,T, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul,hadamard_apply]
    exact sum_congr rfl fun _ _ => by ring
  intro v
  rw [he,quad_sum]
  exact single_le_sum (f := fun j => PowersEntropy.quad (T j) v) (fun j _ =>
    quad_nonneg ((pair_psd (pwr_psd hb j) (pwr_psd ha _)).smul (Nat.cast_nonneg _)) _)
    (show 2 ∈ range (m+2+1) by simp)

lemma copies_dot (p : Signal μ P) (m : ℕ) (x y : X) :
    (p.copies m).v x ⬝ᵥ (p.copies m).v y = (p.v x ⬝ᵥ p.v y)^m := by
  change (tensorVec fun _ : Fin m => p.v x) ⬝ᵥ (tensorVec fun _ : Fin m => p.v y) = _
  simp only [tensorVec_dot,prod_const,card_univ,Fintype.card_fin]

def perp (p : Signal μ P) (x y : X) : P → ℝ :=
  p.v y - (p.v x ⬝ᵥ p.v y) • p.v x

lemma split_gram (p : Signal μ P) {x : X} (hx : 0 < μ x) :
    gram (perp p x) + projector (fun y => p.v x ⬝ᵥ p.v y) = gram p.v := by
  ext i j
  simp only [Matrix.add_apply,gram_apply,projector,vecMulVec_apply,perp,sub_dotProduct,
    dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,p.unit x hx]
  rw [dotProduct_comm (p.v i) (p.v x)]
  ring

def secondSlot (p : Signal μ P) (m : ℕ) (x y : X) : P × P → ℝ :=
  ((p.copies m).v x ⬝ᵥ (p.copies m).v y) • prodVec (perp p x y) (perp p x y)

lemma two_slots (p : Signal μ P) (m : ℕ) {x : X} (hx : 0 < μ x) :
    Dom (((m+2).choose 2 : ℝ) • gram (secondSlot p m x))
      (gram (extra p (p.copies m)).v) := by
  let a := fun y => p.v x ⬝ᵥ p.v y
  have h := schur_two (posSemidef_projector a) (psd_gram (perp p x)) m
  have h₁ : gram (secondSlot p m x) = pwr (gram (perp p x)) 2 ⊙ pwr (projector a) m := by
    ext i j
    simp only [gram_apply,secondSlot,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      prod_dot,copies_dot,hadamard_apply,pwr_apply,projector,vecMulVec_apply,a,mul_pow]
    ring
  have h₂ : gram (extra p (p.copies m)).v = pwr (gram p.v) (m+2) := by
    ext i j
    change prodVec (prodVec (p.v i) (p.v i)) ((p.copies m).v i) ⬝ᵥ
      prodVec (prodVec (p.v j) (p.v j)) ((p.copies m).v j) = _
    rw [prod_dot,prod_dot,copies_dot,pwr_apply,gram_apply,pow_add]
    ring
  rw [h₁,h₂,← split_gram p hx]
  exact h

lemma choose_bound (m : ℕ) : (m:ℝ)^2 ≤ 2*((m+2).choose 2 : ℝ) := by
  have h : m^2 ≤ 2*((m+2).choose 2) := by
    rw [Nat.choose_two_right]
    have he : (m+2) * (m+2-1) = m^2 + 3*m + 2 := by rw [show m+2-1 = m+1 by omega]; ring
    rw [he]
    omega
  exact_mod_cast h

lemma slot_bound (p : Signal μ P) {m : ℕ} (hm : 1 ≤ m) {x : X} (hx : 0 < μ x)
    (v : X → ℝ) : vnorm (∑ y, v y • secondSlot p m x y) ≤
      2/(m : ℝ) * vnorm (∑ y, v y • (extra p (p.copies m)).v y) := by
  let a := ∑ y, v y • secondSlot p m x y
  let b := ∑ y, v y • (extra p (p.copies m)).v y
  have hh := two_slots p m hx v
  rw [quad_smul,quad_gram_vec,quad_gram_vec,← vnorm_sq,← vnorm_sq] at hh
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  change vnorm a ≤ 2 / (m:ℝ) * vnorm b
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (vnorm_nn _))
  rw [mul_pow,mul_pow]
  change ((m+2).choose 2 : ℝ) * vnorm a ^ 2 ≤ vnorm b ^ 2 at hh
  nlinarith only [mul_le_mul_of_nonneg_right (choose_bound m) (sq_nonneg (vnorm a)),hh,
    sq_nonneg (vnorm b)]

end LogRank.TangentQuantum
