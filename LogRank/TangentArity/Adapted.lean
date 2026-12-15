module
public import LogRank.TangentArity.Independence

/-!
# High moments with a test chosen after the observation

The auxiliary law may depend on the observation. Its squared likelihood
cost is measured against a common reference law. Under the latter, the
test and the observation are independent.
-/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {Ω Y : Type} [Fintype Ω] [Fintype Y] {t : ℝ} {N j m : ℕ}

lemma cauchy (p : Law Ω) (f g : Ω → ℝ) :
    (p.E (fun x => f x * g x))^2 ≤ p.E (fun x => (f x)^2) * p.E (fun x => (g x)^2) := by
  unfold E
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => mul_nonneg (p.nn _) (sq_nonneg _))
    (fun x _ => mul_nonneg (p.nn _) (sq_nonneg _)) (fun x _ => ?_)
  exact le_of_eq (by ring)

lemma from_cost (p q : Law Y) (hq : ∀ y, 0 < q y) (f : Y → ℝ) :
    (p.E f)^2 ≤ cost p q * q.E (fun x => f x ^ 2) := by
  unfold E cost
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun y _ => div_nonneg (sq_nonneg _) (q.nn _))
    (fun y _ => mul_nonneg (q.nn _) (sq_nonneg _)) (fun y _ => ?_)
  have h := hq y
  field_simp
  exact le_rfl

lemma pow_mean (p : Law Ω) (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) (N : ℕ) :
    p.E f ^ N ≤ p.E (fun x => f x ^ N) :=
  (convexOn_pow N).map_sum_le (fun x _ => p.nn x) p.total (fun i _ => hf i)

theorem adapted (p : Law Ω) (q : Law Y) (v : Ω → Law Y) (hq : ∀ y, 0 < q y)
    (f : Ω → Y → ℝ) (hf : ∀ x y, 0 ≤ f x y)
    (hv : ∀ x, cost (v x) q ≤ exp N)
    (hb : ∀ y, p.E (fun x => f x y ^ (2*N)) ≤ t) :
    (p.joint v).E (fun z => f z.1 z.2) ^ (2*N) ≤ exp N * t := by
  rw [mul_comm 2 N,pow_mul]
  have hw := pow_mean (p.joint v) (fun z => f z.1 z.2) (fun _ => hf _ _) N
  refine (pow_le_pow_left₀ (pow_nonneg ((p.joint v).E_nonneg (fun z => hf z.1 z.2)) N) hw 2).trans ?_
  rw [E_joint]
  refine (p.sq_E_le _).trans ?_
  have hg (x) : ((v x).E (fun y => f x y ^ N))^2 ≤
      exp N * q.E (fun y => f x y ^ (2*N)) := by
    simp_rw [mul_comm 2 N,pow_mul]
    exact (from_cost _ _ hq _).trans (mul_le_mul_of_nonneg_right (hv x)
      (q.E_nonneg fun _ => sq_nonneg _))
  refine (p.E_mono fun x _ => hg x).trans ?_
  rw [E_mul_left,E_comm]
  exact mul_le_mul_of_nonneg_left (q.E_le_of_forall_le fun y _ => hb y) (exp_pos _).le

lemma exp_one_four : exp 1 ≤ 4 := by
  rw [show (1:ℝ) = 1/2+1/2 by norm_num,exp_add]
  have hh : exp (1/2) ≤ 2 := (exp_bound_div_one_sub_of_interval
    (by norm_num) (by norm_num)).trans (by norm_num)
  exact (mul_le_mul hh hh (exp_pos _).le (by norm_num)).trans (by norm_num)

lemma adapted_factorial (hj : 0 < j) (hm : j ≤ m) :
    exp N * ((2*N*j).factorial:ℝ) ≤ ((8*(N:ℝ)*m)^j)^(2*N) := by
  have he : exp N ≤ (4:ℝ)^(2*N*j) := by
    rw [← mul_one (N:ℝ),exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_one_four _).trans
      (pow_le_pow_right₀ (by norm_num) (by nlinarith only [hj]))
  have hf : ((2*N*j).factorial:ℝ) ≤ (2*(N:ℝ)*m)^(2*N*j) := by
    refine (Nat.cast_le.mpr (Nat.factorial_le_pow _)).trans ?_
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.mul_le_mul_left (2*N) hm) _
  refine (mul_le_mul he hf (Nat.cast_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [← mul_pow,show 4*(2*(N:ℝ)*m) = 8*N*m by ring,pow_right_comm,← pow_mul]

end LogRank.TangentArity.Transport

