module

public import LogRank.ScaleTransfer.Variation

/-!
# The supporting direction of a peak in a translated ball

The first variation pins down the radial displacement exactly. Evaluating
the second variation on a quadratic curve inside the ball then bounds the
complex Hessian on all tangent directions.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Filter Topology

variable {H I : Type} [Fintype H] [Fintype I]
  {v : I → H → ℂ} {c : I → ℂ} {n : ℕ} {y o x h d : H → ℂ} {r : ℝ}

structure Peak (v : I → H → ℂ) (c : I → ℂ) (n : ℕ)
    (y o : H → ℂ) (r : ℝ) : Prop where
  radius : 0 < r
  mem : cnorm (y-o) ≤ r
  unit : form v c n y = 1
  max : ∀ z, cnorm (z-o) ≤ r → (form v c n z).re ≤ 1

lemma segment_bound {z : H → ℂ} (hy : cnorm (y-o) ≤ r) (hz : cnorm (z-o) ≤ r)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    cnorm (curve y (z-y) 0 t - o) ≤ r := by
  have he : curve y (z-y) 0 t - o =
      ((1-t:ℝ):ℂ) • (y-o) + (t:ℂ) • (z-o) := by
    unfold curve
    push_cast
    module
  rw [he]
  refine (cnorm_add _ _).trans ?_
  rw [cnorm_real_smul,cnorm_real_smul,abs_of_nonneg ht,abs_of_nonneg (sub_nonneg.mpr hu)]
  linarith only [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hz ht]

lemma Peak.slope_pos (p : Peak v c n y o r) : 0 < cnorm (slope v c n y) := by
  refine (cnorm_nn _).lt_of_ne (Ne.symm fun he => ?_)
  have ht := (slope_y v c n y).trans p.unit
  rw [cnorm_eq_zero.mp he,zero_dotProduct] at ht
  exact zero_ne_one ht

lemma Peak.support (p : Peak v c n y o r) :
    r * cnorm (slope v c n y) ≤ (slope v c n y ⬝ᵥ (y-o)).re := by
  let x := slope v c n y
  let z := o + (r:ℂ) • unitDual x
  have hz : cnorm (z-o) ≤ r := by
    unfold z
    rw [add_sub_cancel_left,cnorm_real_smul,abs_of_pos p.radius,dual_one p.slope_pos,mul_one]
  have hi : (x ⬝ᵥ (z-y)).re ≤ 0 := by
    apply first_variation v c n y (z-y) 0
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with t ht
    rw [p.unit,Complex.one_re]
    exact p.max _ (segment_bound p.mem hz ht.1.le ht.2.le)
  unfold z at hi
  rw [dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul,dual_pair,
    ← Complex.ofReal_mul,Complex.sub_re,Complex.add_re,Complex.ofReal_re] at hi
  change r * cnorm x ≤ (x ⬝ᵥ (y-o)).re
  rw [dotProduct_sub,Complex.sub_re]
  linarith only [hi]

lemma equality_radial (h : 0 < cnorm x) (hr : 0 < r)
    (hd : cnorm d ≤ r) (hs : r * cnorm x ≤ (x ⬝ᵥ d).re) :
    d = ((r/cnorm x:ℝ):ℂ) • star x := by
  let u := r/cnorm x
  have hu : 0 < u := div_pos hr h
  have he : u * cnorm x = r := div_mul_cancel₀ r h.ne'
  suffices h₀ : cnorm (d - (u:ℂ) • star x)^2 ≤ 0 by
    exact sub_eq_zero.mp (cnorm_eq_zero.mp (sq_eq_zero_iff.mp
      (h₀.antisymm (sq_nonneg _))))
  rw [cnorm_sub_sq,cnorm_real_smul,cnorm_star,abs_of_pos hu,he,
    star_smul,star_star,dotProduct_smul,smul_eq_mul,
    Complex.star_def,Complex.conj_ofReal,Complex.re_ofReal_mul,dotProduct_comm d]
  have ht := mul_le_mul_of_nonneg_left hs hu.le
  rw [mul_left_comm,he] at ht
  linarith only [ht,pow_le_pow_left₀ (cnorm_nn _) hd 2]

lemma Peak.radial (p : Peak v c n y o r) :
    y-o = ((r/cnorm (slope v c n y):ℝ):ℂ) • star (slope v c n y) :=
  equality_radial p.slope_pos p.radius p.mem p.support

lemma Peak.tangent (p : Peak v c n y o r) (ht : slope v c n y ⬝ᵥ h = 0) :
    h ⬝ᵥ star (y-o) = 0 := by
  rw [p.radial,star_smul,star_star,dotProduct_smul,dotProduct_comm h,ht,smul_zero]

def radialCorrection (d : H → ℂ) (r : ℝ) := ((-(r^2)⁻¹:ℝ):ℂ) • d

lemma tangent_curve (hr : 0 < r) (hd : cnorm (y-o) ≤ r)
    (htan : h ⬝ᵥ star (y-o) = 0) (hh : cnorm h ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ r) :
    cnorm (curve y h (radialCorrection (y-o) r) t - o) ≤ r := by
  have he : curve y h (radialCorrection (y-o) r) t - o =
      (t:ℂ) • h + ((1-t^2*(r^2)⁻¹:ℝ):ℂ) • (y-o) := by
    unfold curve radialCorrection
    push_cast
    module
  rw [he]
  refine le_of_sq_le_sq ?_ hr.le
  rw [cnorm_add_sq,cnorm_real_smul,cnorm_real_smul,mul_pow,mul_pow,sq_abs,sq_abs,
    star_smul,smul_dotProduct,dotProduct_smul,htan,smul_zero,smul_zero,Complex.zero_re]
  have ha := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cnorm_nn _) hd 2)
    (sq_nonneg (1-t^2*(r^2)⁻¹))
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cnorm_nn _) hh 2) (sq_nonneg t)
  have hc : t^2 + (1-t^2*(r^2)⁻¹)^2 * r^2 ≤ r^2 := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hu 2) (sq_nonneg t)]
  linarith only [ha,hb,hc]

lemma Peak.quadratic (p : Peak v c n y o r) (hx : cnorm (slope v c n y) ≤ 1)
    (ht : slope v c n y ⬝ᵥ h = 0) (hh : cnorm h ≤ 1) :
    (n+1 : ℝ) * ‖pair h h ⬝ᵥ bend v c n y‖ ≤ 2/r := by
  obtain ⟨a,ha,he⟩ := sq_phase (pair h h ⬝ᵥ bend v c n y)
  let x := slope v c n y
  let g := radialCorrection (y-o) r
  have hs : x ⬝ᵥ (a • h) = 0 := by rw [dotProduct_smul,show x ⬝ᵥ h = 0 from ht,smul_zero]
  have hd := second_variation v c n y (a • h) g hs (by
    filter_upwards [Ioo_mem_nhdsGT p.radius] with t ht
    rw [p.unit,Complex.one_re]
    apply p.max
    exact tangent_curve p.radius p.mem (p.tangent hs)
      (by rw [cnorm_smul,ha,one_mul];exact hh) ht.1.le ht.2.le)
  have hpair : pair (a • h) (a • h) = (a^2) • pair h h := by
    funext i
    simp only [pair, Pi.smul_apply,smul_eq_mul]
    ring
  rw [hpair,smul_dotProduct,smul_eq_mul,he,Complex.ofReal_re] at hd
  have hr := p.radius
  have hg : cnorm g ≤ r⁻¹ := by
    unfold g radialCorrection
    rw [cnorm_real_smul,
      abs_neg,abs_of_nonneg (by positivity : 0 ≤ (r^2)⁻¹)]
    refine (mul_le_mul_of_nonneg_left p.mem (by positivity : 0 ≤ (r^2)⁻¹)).trans_eq ?_
    field_simp
  have hu := (Complex.abs_re_le_norm _).trans ((cs x g).trans
    (mul_le_mul hx hg (cnorm_nn _) zero_le_one))
  change _ ≤ -2 * (x ⬝ᵥ g).re at hd
  rw [div_eq_mul_inv]
  linarith only [hd,(abs_le.mp hu).1]

end LogRank.ScaleTransfer.Coord
