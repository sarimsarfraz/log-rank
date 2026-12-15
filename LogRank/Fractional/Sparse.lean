module
public import LogRank.Fractional.Sparse.Transfer
public import LogRank.TwoThirds

/-!
# Sparse popular products over finite solvable groups

With r the sign rank on the restricted domains, the cost is at most
exp(C(δ) log(2r)^(2/3)). The two-term estimate keeps the dependence
on the popularity parameter inside the last exponent more precise.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional
open Real Finset Sparse
open scoped Classical

lemma sparse_cost_fixed {δ : ℝ} {r : ℕ} (hd : 0 < δ) (hu : δ ≤ 1) (hr : 1 ≤ r) :
    sparseCost r δ (10^17) (2/3) ≤
      exp (10^21 * scale δ * log (2*(r:ℝ)) ^ (2/3:ℝ)) := by
  let m := log (2*(r:ℝ))
  let v := m^(2/3:ℝ)
  let a := scale δ
  have hm : 1/2 ≤ m := by simpa [Size.L,m] using Size.half hr le_rfl
  have hm' : 0 < m := by linarith only [hm]
  have hv : 1/2 ≤ v := by
    rcases le_total m 1 with h|h
    · refine hm.trans ?_
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge hm' h
        (by norm_num : (2/3:ℝ) ≤ 1)
    exact (by norm_num : (1:ℝ)/2 ≤ 1).trans (one_le_rpow h (by norm_num))
  have hv' : 0 < v := by linarith only [hv]
  have ha : 1/2 ≤ a := (scale_components hd hu).1
  have ha' : 0 < a := scale_pos hd hu
  have hav : 1/4 ≤ a*v := by
    linarith only [mul_le_mul ha hv (by norm_num) ha'.le]
  have hlog : log m ≤ 2*v := by
    have he := log_le_sub_one_of_pos hv'
    rw [show v = m^(2/3:ℝ) by rfl,log_rpow hm'] at he
    unfold v at *
    linarith only [he,hv]
  have hfirst : exp (10^6*a)*m ≤ exp (3*10^20*a*v) := by
    refine (log_le_iff_le_exp (by positivity)).mp ?_
    rw [log_mul (by positivity) hm'.ne',log_exp]
    linarith only [hlog,mul_le_mul_of_nonneg_left hv ha'.le,
      mul_le_mul_of_nonneg_right ha hv'.le,hav]
  have hl : 1/2 ≤ log (2/δ) := by
    simpa [Size.L,div_eq_mul_inv] using Size.half (r := 1) le_rfl ((one_le_inv₀ hd).mpr hu)
  have he : log (2*(r:ℝ)/δ) = m + log δ⁻¹ := by
    rw [div_eq_mul_inv,log_mul (by positivity) (by positivity)]
  have hi : log δ⁻¹ ≤ log (2/δ) := log_le_log (by positivity)
    (by rw [div_eq_mul_inv]; exact le_mul_of_one_le_left (by positivity) (by norm_num))
  have hbound : 500 * (δ⁻¹)^4 * log (2*(r:ℝ)/δ) ≤ 2000*a*m := by
    rw [he]
    have h₁ := mul_le_mul_of_nonneg_right hl hm'.le
    have h₂ := mul_le_mul_of_nonneg_left hm (by linarith only [hl] : 0 ≤ log (2/δ))
    have h₃ : 500*(m+log δ⁻¹) ≤ 2000*log (2/δ)*m := by linarith only [hi,h₁,h₂]
    unfold a scale
    linarith only [mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (δ⁻¹)^4)]
  have hp : 0 ≤ log (2*(r:ℝ)/δ) := by
    rw [he]
    exact add_nonneg hm'.le (log_nonneg ((one_le_inv₀ hd).mpr hu))
  have hsecond : exp (10^17 * (500 * (δ⁻¹)^4 * log (2*(r:ℝ)/δ)) ^ (2/3:ℝ)) ≤
      exp (3*10^20*a*v) := by
    rw [exp_le_exp]
    have h₁ := rpow_le_rpow (by positivity) hbound (by norm_num : (0:ℝ) ≤ 2/3)
    rw [mul_rpow (by positivity) hm'.le] at h₁
    have h₂ := rpow_le_self_of_one_le (by linarith only [ha] : 1 ≤ 2000*a)
      (by norm_num : (2/3:ℝ) ≤ 1)
    change _ ≤ (2000*a)^(2/3:ℝ)*v at h₁
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hv'.le,hav]
  refine (add_le_add hfirst hsecond).trans ?_
  rw [← two_mul]
  change 2 * exp (3*10^20*a*v) ≤ exp (10^21*a*v)
  refine (log_le_iff_le_exp (by positivity)).mp ?_
  rw [log_mul (by norm_num) (by positivity),log_exp]
  linarith only [hav,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

variable {G : Type} [Group G] [Fintype G] [Group.IsSolvable G]
variable {A B : Finset G} {δ : ℝ}

theorem sparse_two_thirds (f : G → Bool) (ha : A.Nonempty) (hb : B.Nonempty) (hd : 0 < δ)
    (hp : ∀ a ∈ A, ∀ b ∈ B, δ * (max A.card B.card:ℕ) ≤ ((representations A B (a*b)).card:ℝ)) :
    ∃ n : ℕ, Protocol (fun x : A => fun y : B => f (x.val*y.val)) n ∧
      (n:ℝ) ≤ sparseCost (rankOn (productMatrix f) A B) δ (10^17) (2/3) := by
  refine sparse_transfer ?_ (by positivity) (by positivity) f ha hb hd hp
  intro L _ _ ι hi
  let : Group.IsSolvable L := Group.isSolvable_of_isSolvable_injective hi
  exact solvable_two_thirds L

theorem sparse_popular (f : G → Bool) (ha : A.Nonempty) (hb : B.Nonempty) (hd : 0 < δ)
    (hp : ∀ a ∈ A, ∀ b ∈ B, δ * (max A.card B.card:ℕ) ≤ ((representations A B (a*b)).card:ℝ)) :
    ∃ n : ℕ, Protocol (fun x : A => fun y : B => f (x.val*y.val)) n ∧
      (n:ℝ) ≤ exp (10^21 * ((δ⁻¹)^4 * log (2/δ)) *
        log (2*(rankOn (productMatrix f) A B:ℝ)) ^ (2/3:ℝ)) := by
  obtain ⟨n,h,hc⟩ := sparse_two_thirds f ha hb hd hp
  exact ⟨n,h,hc.trans (sparse_cost_fixed hd (popular_sparse ha hb hd hp).one
    (sign_rank_pos f ha hb))⟩

end LogRank.Fractional
