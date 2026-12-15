module
public import LogRank.TangentArity.Adapted
public import LogRank.TangentArity.JetBound

/-! Applying the likelihood estimate to random homogeneous polynomials. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {A I Ω Y : Type} [Fintype A] [Fintype I] [Fintype Ω] [Fintype Y]
  [DecidableEq A] [DecidableEq I] {N L m d : ℕ} {s : Site Ω} {V : ℝ}

def scale (m N : ℕ) : ℝ := 8 * N * m

lemma scale_one (hm : 0 < m) (hN : 0 < N) : 1 ≤ scale m N := by
  have hu : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hv : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  unfold scale
  nlinarith

def direction (f : (A → I) → ℂ) := unitDual (star f)

omit [DecidableEq I] in
lemma direction_le (f : (A → I) → ℂ) : cnorm (direction f) ≤ 1 := dual_le _

omit [DecidableEq I] in
lemma split_poly (f : (A → I) → ℂ) (x : I → ℂ) :
    ‖poly f x‖ = cnorm f * ‖poly (direction f) x‖ := by
  rcases (cnorm_nn f).eq_or_lt with h|h
  · rw [← h,zero_mul]
    rw [cnorm_eq_zero.mp h.symm]
    simp [poly]
  change ‖f ⬝ᵥ word x‖ = _ * ‖direction f ⬝ᵥ word x‖
  rw [direction,unitDual,cnorm_star,star_star,smul_dotProduct,smul_eq_mul,norm_mul,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,mul_inv_cancel_left₀ h.ne']

theorem test_upper (hc : Circular s d) (hL : 0 < L) (hN : 0 < N)
    (hn : 2*N*m ≤ d) (ha : 0 < Fintype.card A) (hm : Fintype.card A ≤ m)
    (q : Law Y) (v : (Grid I L → Ω) → Law Y) (hq : ∀ y, 0 < q y)
    (hv : ∀ x, cost (v x) q ≤ exp N)
    (f : Y → (A → I) → ℂ) (hf : ∀ y, cnorm (f y) ≤ 1) :
    ((draws s I L).joint v).E (fun z => ‖poly (f z.2) (gaussian s z.1)‖^2) ≤
      (scale m N ^ Fintype.card A)^2 := by
  have hu := adapted (draws s I L) q v hq
    (fun x y => ‖poly (f y) (gaussian s x)‖^2) (fun _ _ => sq_nonneg _) hv
    (fun y => upper _ (hf y) hc ((Nat.mul_le_mul_left (2*N) hm).trans hn) hL)
  have hh := le_of_pow_le_pow_left₀ (by positivity : 2*N ≠ 0)
    (by positivity) (hu.trans (adapted_factorial ha hm))
  refine hh.trans ?_
  exact le_self_pow₀ (one_le_pow₀ (scale_one (ha.trans_le hm) hN)) (by decide)

theorem test (hc : Circular s d) (hL : 0 < L) (hN : 0 < N)
    (hn : 2*N*m ≤ d) (ha : 0 < Fintype.card A) (hm : Fintype.card A ≤ m)
    (q : Law Y) (v : (Grid I L → Ω) → Law Y) (hq : ∀ y, 0 < q y)
    (hv : ∀ x, cost (v x) q ≤ exp N)
    (f : Y → (A → I) → ℂ) (hV : 0 ≤ V) (hf : ∀ x, (v x).E (fun y => cnorm (f y)^2) ≤ V^2) :
    ((draws s I L).joint v).E (fun z => ‖poly (f z.2) (gaussian s z.1)‖) ≤
      V * scale m N ^ Fintype.card A := by
  have hv' : 0 ≤ scale m N := (zero_le_one.trans (scale_one (ha.trans_le hm) hN))
  apply le_of_sq_le_sq _ (by positivity)
  simp_rw [split_poly (f _)]
  rw [mul_pow]
  let p := (draws s I L).joint v
  refine (cauchy p (fun z => cnorm (f z.2))
    (fun z => ‖poly (direction (f z.2)) (gaussian s z.1)‖)).trans ?_
  have ht := test_upper hc hL hN hn ha hm q v hq hv (fun y => direction (f y))
    (fun y => direction_le (f y))
  exact mul_le_mul (by rw [E_joint]; exact E_le_of_forall_le _ fun x _ => hf x)
    ht (p.E_nonneg fun _ => sq_nonneg _) (sq_nonneg _)

end LogRank.TangentArity.Transport

