module
public import LogRank.PPTPacking.Moment

/-!
# A dimension-free separation from a bounded centered fourth moment
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Packing
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {I X Y : Type} [Fintype I] [Fintype Y] {κ : ℝ}
  {μ : Law Y} {u : X → I → ℝ} {v : Y → I → ℝ} {f : X → Y → Bool}

lemma Op.quadratic {K : Mat I} (hk : Op K κ) (hp : 0 ≤ κ) (w : I → ℂ) :
    (w ⬝ᵥ K *ᵥ w).re ≤ κ * ∑ i, ‖w i‖^2 := by
  refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ?_)
  apply le_of_sq_le_sq _ (by positivity)
  unfold dotProduct
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left (hk w) (by positivity : 0 ≤ ∑ i, ‖w i‖^2)).trans_eq
    (by ring)

lemma square_norm (a : I → ℝ) : ∑ p, ‖square a p‖^2 = (∑ i, a i^2)^2 := by
  rw [Fintype.sum_prod_type,pow_two,Finset.sum_mul]
  simp only [square,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Finset.mul_sum]

lemma fourth_value (μ : Law Y) (v : Y → I → ℝ) (a : I → ℝ) :
    square a ⬝ᵥ fourth μ v *ᵥ square a =
      ↑(μ.E fun y => (∑ i, a i * v y i)^4) := by
  simp only [dotProduct,fourth_action,square,← Complex.ofReal_mul,← Complex.ofReal_sum,
    Complex.ofReal_inj,Law.E,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [show (∑ i, a i * v y i)^4 =
      ((∑ i, a i * v y i) * ∑ i, a i * v y i) * (∑ i, a i * v y i)^2 by ring,
    Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.sum_mul,Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma centered_value (R : Mat (I × I)) (a : I → ℝ) :
    square a ⬝ᵥ centered R *ᵥ square a = square a ⬝ᵥ R *ᵥ square a - ↑((∑ i, a i^2)^2) := by
  have ht : centered R = R - vecMulVec (omega I) (omega I) := rfl
  have he : omega I ⬝ᵥ square a = ↑(∑ i, a i ^ 2) := by
    simp only [dotProduct,Fintype.sum_prod_type,omega,square,ite_mul,one_mul,zero_mul,
      sum_ite_eq,mem_univ,ite_true,Complex.ofReal_sum,← Complex.ofReal_mul,sq]
  rw [ht,sub_mulVec,dotProduct_sub,vecMulVec_mulVec,dotProduct_smul,
    dotProduct_comm (square a) (omega I),he,Complex.ofReal_pow,sq (↑(∑ i, a i ^ 2) : ℂ)]
  rfl

lemma kurtosis (hb : Op (centered (fourth μ v)) κ) (hp : 0 ≤ κ) (a : I → ℝ) :
    μ.E (fun y => (∑ i, a i * v y i)^4) ≤ (κ+1) * (∑ i, a i^2)^2 := by
  have he := hb.quadratic hp (square a)
  rw [square_norm,centered_value,fourth_value,Complex.sub_re,Complex.ofReal_re,
    Complex.ofReal_re] at he
  linarith only [he]

lemma energy_floor (hi : Isotropic μ v) (hb : Op (centered (fourth μ v)) κ)
    (hp : 0 ≤ κ) (a : I → ℝ) (he : ∀ y, (∑ i, a i * v y i)^4 = 4 * (∑ i, a i * v y i)^2)
    (hne : ∃ y, ∑ i, a i * v y i ≠ 0) : 4/(κ+1) ≤ ∑ i, a i^2 := by
  have ha : 0 < ∑ i, a i ^ 2 := by
    obtain ⟨y,hy⟩ := hne
    obtain ⟨i,_,h⟩ := exists_ne_zero_of_sum_ne_zero hy
    exact lt_of_lt_of_le (sq_pos_of_ne_zero (left_ne_zero_of_mul h))
      (single_le_sum (f:=fun j => a j^2) (fun _ _ => sq_nonneg _) (mem_univ i))
  have h := kurtosis hb hp a
  simp only [he,Law.E_mul_left,hi.energy] at h
  rw [div_le_iff₀ (by positivity : 0 < κ+1)]
  apply le_of_mul_le_mul_right _ ha
  nlinarith only [h]

end LogRank.PPT.Packing
