module
public import LogRank.ShortMoves.Products

/-! A finite exponential tilt from products of signed-coordinate observations. -/
@[expose] public section
noncomputable section
namespace LogRank.ShortMoves
open Finset
open scoped Classical Pointwise


open Matrix Entropy Real
namespace Factors

lemma power_upper {x : ℝ} {n : ℕ} (hn : 0 < (n:ℝ)) (hx : -(n:ℝ) ≤ x) :
    (1+x/n)^n ≤ exp x := by
  have hh : 0 ≤ 1+x/n := by rw [← neg_le_iff_add_nonneg,← neg_div,div_le_iff₀ hn];linarith
  have he : 1+x/n ≤ exp (x/n) := by rw [add_comm];exact add_one_le_exp _
  refine (pow_le_pow_left₀ hh he _).trans_eq ?_
  rw [← exp_nat_mul,mul_div_cancel₀ _ hn.ne']

lemma power_lower {x : ℝ} {n : ℕ} (hn : 0 < (n:ℝ)) (hx : -(n:ℝ) < x)
    (hs : x^2-x ≤ n) : exp (x-1) ≤ (1+x/n)^n := by
  have hp : 0 < 1+x/n := by rw [← neg_lt_iff_pos_add,← neg_div,div_lt_iff₀ hn];linarith
  have he := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at he
  have hh := mul_le_mul_of_nonneg_right he hp.le
  rw [sub_mul,inv_mul_cancel₀ hp.ne',one_mul] at hh
  rw [← Real.le_log_iff_exp_le (pow_pos hp n),Real.log_pow]
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ x := by field_simp; linarith
    _ = (n:ℝ)*(x/n) := (mul_div_cancel₀ _ hn.ne').symm
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hn.le

variable {ι : Type} [Fintype ι] {G t : ℝ}

/-- Real inner products in a ball have a finite positive product kernel.
The two mixed moments control the cost of truncation. -/
theorem moments [Nonempty ι] (ht : 0 ≤ t) (hg : 0 ≤ G) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω) (W : (ι → ℝ) → Ω → ℝ),
      (∀ x, x ⬝ᵥ x ≤ G → ∀ z, 0 ≤ W x z) ∧
      ∀ x y, x ⬝ᵥ x ≤ G → y ⬝ᵥ y ≤ G →
        (exp (t*(x ⬝ᵥ y)-1) ≤ μ.E (fun z => W x z * W y z)) ∧
        (μ.E (fun z => W x z * W y z) ≤ exp (t*(x ⬝ᵥ y))) ∧
        μ.E (fun z => W x z ^ 2 * W y z) ≤ exp (3*t*G) := by
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := by unfold d;positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (d*t*G + (t*G)^2 + 5*t*G)
  have htG : 0 ≤ t*G := by positivity
  have hdt : 0 ≤ d*t*G := by positivity
  have hn' : 0 < (n:ℝ) := by linarith [sq_nonneg (t*G)]
  let c := √(d*t/n)
  have hc : c^2 = d*t/n := Real.sq_sqrt (by positivity)
  have hsmall : c^2*G ≤ 1 := by
    rw [hc,div_mul_eq_mul_div,div_le_iff₀ hn']
    linarith [sq_nonneg (t*G)]
  have he (b : ℝ) : c^2 / Fintype.card ι * b = t*b / n := by
    rw [hc]
    change d*t/n/d * b = _
    field_simp
  refine ⟨Fin n → ι × Bool, inferInstance, (dice ι).samples (Fin n), weight n c,
    fun x hx z => prod_nonneg fun _ _ => draw_nn hx hsmall _,?_⟩
  intro x y hx hy
  rw [weight_pair,weight_triple,he,he]
  obtain ⟨hxy,hyx⟩ := abs_le.mp (dot_bound hg hx hy)
  have hv : -(t*G) ≤ t*(x ⬝ᵥ y) := by
    rw [← mul_neg];exact mul_le_mul_of_nonneg_left hxy ht
  have hv' := mul_le_mul_of_nonneg_left hyx ht
  have hs := sq_le_sq' hv hv'
  have hi : -(n:ℝ) < t*(x ⬝ᵥ y) := by linarith [sq_nonneg (t*G)]
  refine ⟨power_lower hn' hi (by linarith),power_upper hn' hi.le,?_⟩
  have hxx : 0 ≤ x ⬝ᵥ x := sum_nonneg fun _ _ => mul_self_nonneg _
  have h1 : -(n:ℝ) ≤ t*(x ⬝ᵥ x + 2*(x ⬝ᵥ y)) := by
    linarith [mul_nonneg ht hxx,sq_nonneg (t*G)]
  exact (power_upper hn' h1).trans
    (exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hx ht]))

end Factors
end LogRank.ShortMoves
