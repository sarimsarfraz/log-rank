module
public import LogRank.DyadicNoise.Stationarity

/-! The averaged exponential defect is controlled at every translation. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

variable {p w : Law G} {N T : ℕ} {ε : ℝ}

lemma exp_tangent (u v : ℝ) : exp u * (v-u+1) ≤ exp v := by
  apply (mul_le_mul_of_nonneg_left (add_one_le_exp (v-u)) (exp_pos u).le).trans_eq
  rw [← exp_add, add_sub_cancel]

lemma phi_tangent (u v : ℝ) : phi u + (exp u - 1) * (v-u) ≤ phi v := by
  unfold phi
  linarith [exp_tangent u v]

omit [AddCommGroup G] in
lemma exp_E (w : Law G) (f : G → ℝ) : exp (w.E f) ≤ w.E (fun a => exp (f a)) := by
  have h := w.E_mono (f := fun a => exp (w.E f) * (f a - w.E f + 1))
    (g := fun a => exp (f a)) fun a _ => exp_tangent _ _
  simpa only [E_mul_left, E_add, E_sub, E_const, sub_self, zero_add, mul_one] using h

lemma phi_le_decay (hw : ∀ x, 0 < w x) (a b : G) :
    phi (D w (a+b) - D w a - D w b) ≤ decay w a b := by
  rw [← E_log_ratio hw, decay, phi]
  simp only [phi, E_sub, E_const]
  exact sub_le_sub (sub_le_sub (exp_E w _) le_rfl) le_rfl

lemma phi_average (hn : 1 ≤ N) (f : ℕ → ℝ) :
    phi ((∑ i ∈ range N, f i) / N) ≤ (∑ i ∈ range N, phi (f i)) / N := by
  let x := (∑ i ∈ range N, f i) / (N : ℝ)
  have h := sum_le_sum (s := range N) (fun i _ => phi_tangent x (f i))
  have hx : (∑ i ∈ range N, f i) = N * x := (mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)).symm
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_sub_distrib,
    sum_const, card_range, nsmul_eq_mul, hx, sub_self, mul_zero, add_zero] at h
  exact (le_div_iff₀' (by positivity)).mpr h

lemma phi_square (x : ℝ) : (exp (x/2) - 1)^2 ≤ phi x := by
  have hh : exp (x/2) * exp (x/2) = exp x := by rw [← exp_add, add_halves]
  unfold phi
  nlinarith [add_one_le_exp (x/2)]

lemma k_le_diss (hw : ∀ x, 0 < w x) (hn : 1 ≤ N) (a b : G) :
    (k w N a b - 1)^2 ≤ diss w N a b := by
  apply (phi_square _).trans
  rw [price, price, price, ← sub_div, ← sub_div, ← sum_sub_distrib, ← sum_sub_distrib]
  apply (phi_average hn _).trans
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
  exact (phi_le_decay (dyadic_pos hw i) a b).trans
    (le_mul_of_one_le_left (decay_nonneg _ _ _) (one_le_pow₀ (by norm_num)))

lemma Minimum.diss_bound (h : Minimum p w N T ε) (ht : 1 ≤ T) (he : 0 ≤ ε) (b : G) :
    (tilt p w N).E (fun a => diss w N a b) ≤ ε * topTime N * D w b := by
  rw [E_diss, h.stationary ht b, walk_walk]
  have h₁ := D_walk_le h.pos (topTime_pos N) b
  have h₂ := D_walk_le h.pos (Nat.mul_pos ht (topTime_pos N)) b
  calc
    _ ≤ ε * (topTime N : ℝ) / 2 * (D w b + D w b) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)
    _ = _ := by ring

/-- Property 2 holds for every b in the group, including those outside the support. -/
theorem Minimum.pointwise (h : Minimum p w N T ε) (hn : 1 ≤ N) (ht : 1 ≤ T)
    (he : 0 ≤ ε) (b : G) :
    (tilt p w N).E (fun a => (k w N a b - 1)^2) ≤ ε * topTime N * D w b :=
  ((tilt p w N).E_mono fun a _ => k_le_diss h.pos hn a b).trans (h.diss_bound ht he b)

end LogRank.Dyadic
