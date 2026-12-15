module
public import LogRank.Solvable.Bias.Orbit

/-!
# A matrix coefficient identity for a vector orbit

Coefficient orthogonality gives the average Gram matrix of the orbit
maps g ↦ ρ(gx)v. For real coefficients this expresses the squared norm
of a sum of Fourier features as an average of squared norms over x.
-/

@[expose] public section
noncomputable section
namespace LogRank.Solvable
open GroupEntropy GroupEntropy.Table Nilpotent Finset Matrix
open scoped InnerProductSpace ComplexConjugate Matrix Classical

variable {G A : Type} [Group G] [Fintype A] [Fintype G]
  (P : Table G A) (a : A) {v : Fin (P.dim a) → ℂ}

lemma covariance (hv : ‖WithLp.toLp 2 v‖ = 1) (i j : Fin (P.dim a)) :
    ∑ x, act (P.rep a) x v i * conj (act (P.rep a) x v j) =
      if i = j then (Fintype.card G : ℂ) / P.dim a else 0 := by
  have h : ∑ l, v l * conj (v l) = 1 := by
    have hh := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 v)
    rw [EuclideanSpace.inner_toLp_toLp, hv] at hh
    simpa only [dotProduct, Pi.star_apply, Complex.star_def, RCLike.ofReal_one, one_pow] using hh
  have he (x : G) : conj (act (P.rep a) x v j) =
      ∑ l, conj ((P.rep a).mat x j l) * conj (v l) := by
    simp only [act_eq, mulVec, dotProduct, map_sum, map_mul]
  simp_rw [he, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, matrix_coefficient P a v]
  split_ifs with hij
  · simp_rw [mul_assoc, ← mul_sum, h, mul_one]
  simp

lemma trace_point (hv : ‖WithLp.toLp 2 v‖ = 1) (g : G) :
    ∑ x, ⟪point (P.rep a) v x, point (P.rep a) v (g*x)⟫_ℂ =
      (Fintype.card G : ℂ) * P.theta a g := by
  have he (x : G) (i : Fin (P.dim a)) : act (P.rep a) (g*x) v i =
      ∑ j, (P.rep a).mat g i j * act (P.rep a) x v j := by rw [act_mul]; rfl
  simp only [point, EuclideanSpace.inner_toLp_toLp, dotProduct, Pi.star_apply, Complex.star_def,
    he, sum_mul, mul_assoc]
  rw [sum_comm]
  have hs (i : Fin (P.dim a)) :
      (∑ x, ∑ j, (P.rep a).mat g i j * (act (P.rep a) x v j * conj (act (P.rep a) x v i))) =
      (P.rep a).mat g i i * ((Fintype.card G : ℂ) / P.dim a) := by
    rw [sum_comm]
    simp_rw [← mul_sum, covariance P a hv]
    simp
  simp_rw [hs, ← sum_mul]
  rw [theta, chi, URep.chi, trace]
  simp only [diag_apply]
  ring

lemma gram_point (hv : ‖WithLp.toLp 2 v‖ = 1) (g h : G) :
    ∑ x, ⟪point (P.rep a) v (h*x), point (P.rep a) v (g*x)⟫_ℂ =
      (Fintype.card G : ℂ) * ⟪P.feat a g, P.feat a h⟫_ℂ := by
  simp_rw [point_inner, trace_point P a hv, feat_inner, theta, chi]
  rw [URep.chi_mul_comm]

theorem frame_energy (hv : ‖WithLp.toLp 2 v‖ = 1) (t : G → ℝ) :
    ∑ x, ‖∑ g, (t g : ℂ) • point (P.rep a) v (g*x)‖ ^ 2 =
      (Fintype.card G : ℝ) * ‖∑ g, (t g : ℂ) • P.feat a g‖ ^ 2 := by
  have hi {I : Type} [Fintype I] (u : EuclideanSpace ℂ I) :
      (‖u‖ : ℂ)^2 = ⟪u,u⟫_ℂ := (inner_self_eq_norm_sq_to_K u).symm
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow,
    hi]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  simp_rw [← mul_sum, gram_point P a hv]
  ring

end LogRank.Solvable
