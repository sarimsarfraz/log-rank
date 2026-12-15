module

public import LogRank.MonoidTest.Average
public import LogRank.TensorTest.Signs

/-!
# Uniform independent Rademacher families

Only finite probability spaces are used. Replacing one whole slot by
a fresh uniform slot preserves the law. The second and fourth moments
for one slot follow from the Hilbert space sign calculation.
-/
@[expose] public section
noncomputable section
namespace LogRank.MonoidTest
open GroupEntropy Entropy Entropy.Law Finset
open scoped Classical ComplexConjugate InnerProductSpace Matrix

open Parent (repl repl_at repl_away repl_twice)
open TensorTest (signedSum)

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [Nonempty T]

theorem avg_refresh (i : I) (F : (I → T) → ℂ) :
    avg (fun ω : I → T => avg fun b : T => F (repl i b ω)) = avg F := by
  let e : Equiv.Perm ((I → T) × T) := Function.Involutive.toPerm
    (fun w => (repl i w.2 w.1,w.1 i)) (by rintro ⟨ω,b⟩; simp)
  have he := avg_equiv e (fun w => F (repl i w.2 w.1)) (fun w => F w.1) (fun _ => rfl)
  simpa only [avg_prod,avg_const] using he

theorem E_refresh (i : I) (F : (I → T) → ℝ) :
    (uniform (I → T)).E (fun ω => (uniform T).E fun b => F (repl i b ω)) =
      (uniform (I → T)).E F := by
  apply Complex.ofReal_injective
  simpa only [avg_real] using avg_refresh i (fun ω => (F ω : ℂ))

theorem avg_independent (J : Finset I) (F : I → T → ℂ) :
    avg (fun ω : I → T => ∏ i ∈ J, F i (ω i)) = ∏ i ∈ J, avg (F i) := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    rw [← avg_refresh i (fun ω => ∏ j ∈ insert i J, F j (ω j))]
    have he (ω : I → T) (b : T) :
        ∏ j ∈ insert i J, F j (repl i b ω j) = F i b * ∏ j ∈ J, F j (ω j) := by
      rw [prod_insert hi,repl_at]
      congr 1
      exact prod_congr rfl fun j hj => by rw [repl_away (show j ≠ i from fun h => hi (h ▸ hj))]
    simp only [he,avg_mul_right,avg_mul_left,ih,prod_insert hi]

def sgn (b : Bool) : ℂ := (TensorTest.sign b:ℂ)

@[simp] theorem conj_sgn (b : Bool) : conj (sgn b) = sgn b := Complex.conj_ofReal _

@[simp] theorem sgn_sq (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

theorem sgn_avg : avg sgn = 0 := by simp [avg,sgn]

theorem sgn_cov (i j : I) :
    avg (fun ω : I → Bool => sgn (ω i) * sgn (ω j)) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp
  rw [ite_eq_right h,← avg_refresh i (fun ω : I → Bool => sgn (ω i) * sgn (ω j))]
  simp only [repl_at,repl_away (Ne.symm h),avg_mul_right,sgn_avg,zero_mul,avg_zero]

theorem uniform_fair : (uniform (I → Bool)).mass = iid TensorTest.fair := by
  funext ω
  simp [uniform,iid,TensorTest.fair]

theorem sign_moments (v : I → ℂ) :
    (uniform (I → Bool)).E (fun ω => ‖∑ t, sgn (ω t) * v t‖ ^ 2) =
      ∑ t, ‖v t‖ ^ 2 ∧
    (uniform (I → Bool)).E (fun ω => ‖∑ t, sgn (ω t) * v t‖ ^ 4) ≤
      3 * (∑ t, ‖v t‖ ^ 2) ^ 2 := by
  simp only [E,uniform_fair]
  simpa only [Parent.avg,signedSum,Complex.real_smul,sgn] using
    TensorTest.sign_moments v univ

section Fourth
omit [DecidableEq I]
variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

theorem fourth_sum {c : ℝ} (hc : 0 ≤ c) (v : I → Ω → ℂ)
    (hv : ∀ i, (uniform Ω).E (fun ω => ‖v i ω‖^4) ≤ c * energy (v i)^2) :
    (uniform Ω).E (fun ω => (∑ i, ‖v i ω‖^2)^2) ≤ c * (∑ i, energy (v i))^2 := by
  have he (i : I) : Real.sqrt ((uniform Ω).E (fun ω => (‖v i ω‖^2)^2)) ≤
      Real.sqrt c * energy (v i) := by
    simp only [← pow_mul,show 2*2 = 4 by rfl]
    refine (Real.sqrt_le_sqrt (hv i)).trans_eq ?_
    rw [Real.sqrt_mul hc,Real.sqrt_sq (energy_nonneg _)]
  simp only [sq (∑ _ : I, _),sum_mul,mul_sum,E_sum]
  refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
  refine (E_mul_le (fun ω => ‖v i ω‖^2) (fun ω => ‖v j ω‖^2)).trans ?_
  refine (mul_le_mul (he i) (he j) (Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (energy_nonneg _))).trans_eq ?_
  rw [mul_mul_mul_comm,← sq,Real.sq_sqrt hc]

theorem interpolate (v : Ω → ℂ) (n : ℕ)
    (hv : (uniform Ω).E (fun ω => ‖v ω‖^4) ≤ 4^n * energy v^2) :
    (1/2:ℝ)^n * size v ≤ (uniform Ω).E fun ω => ‖v ω‖ := by
  let p := uniform Ω
  let B := p.E fun ω => ‖v ω‖
  let D := p.E fun ω => ‖v ω‖^3
  have hb : 0 ≤ B := p.E_nonneg fun ω => norm_nonneg _
  have he : energy v ^ 2 ≤ B * D := by
    have h := E_mul_sq_le (fun ω => Real.sqrt ‖v ω‖)
      (fun ω => Real.sqrt ‖v ω‖ * ‖v ω‖)
    simp only [← mul_assoc,← sq (Real.sqrt _),mul_pow,Real.sq_sqrt (norm_nonneg _)] at h
    simpa only [energy,B,D,p,sq,← mul_assoc,pow_succ,pow_zero,one_mul] using h
  have hd : D^2 ≤ energy v * (p.E fun ω => ‖v ω‖^4) := by
    have h := E_mul_sq_le (fun ω => ‖v ω‖) (fun ω => ‖v ω‖^2)
    simpa only [energy,D,p,← pow_succ',← pow_mul,show 2*2=4 by rfl,show 2+1=3 by rfl] using h
  have ha := energy_nonneg v
  have hbound : energy v ≤ B^2 * 4^n := by
    rcases ha.eq_or_lt with hz | hz
    · rw [← hz]; positivity
    apply le_of_mul_le_mul_left _ (pow_pos hz 3)
    calc
      _ = (energy v^2)^2 := by ring
      _ ≤ (B * D)^2 := pow_le_pow_left₀ (sq_nonneg _) he _
      _ = B^2 * D^2 := by rw [mul_pow]
      _ ≤ B^2 * (energy v * (4^n * energy v^2)) :=
        mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left hv ha)) (sq_nonneg _)
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^n by positivity)
  rw [← mul_assoc,← mul_pow,show (2:ℝ)*(1/2) = 1 by norm_num,one_pow,one_mul]
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) hb)
  rw [size_sq,mul_pow,← pow_mul,mul_comm n,pow_mul,show (2:ℝ)^2 = 4 by norm_num,mul_comm]
  exact hbound

end Fourth

abbrev Noise (I G : Type) := I → G → Bool

variable {G : Type} [Fintype G] [DecidableEq G]

/-- Add a fresh block of signs to a family with a fourth-moment bound. -/
theorem sign_step (i : I) (u : Noise I G → ℂ) (v : G → Noise I G → ℂ)
    (hu : ∀ ω b, u (repl i b ω) = ∑ g, sgn (b g) * v g ω)
    (n : ℕ) (hv : ∀ g, (uniform (Noise I G)).E (fun ω => ‖v g ω‖^4) ≤ 4^n * energy (v g)^2) :
    (uniform (Noise I G)).E (fun ω => ‖u ω‖^4) ≤ 4^(n+1) * energy u ^2 := by
  have he : energy u = ∑ g, energy (v g) := by
    rw [energy,← E_refresh i (fun ω => ‖u ω‖^2)]
    simp only [hu]
    refine Eq.trans ?_ ((uniform (Noise I G)).E_sum (fun g ω => ‖v g ω‖^2))
    exact E_congr _ fun ω _ => (sign_moments fun g => v g ω).1
  rw [← E_refresh i (fun ω => ‖u ω‖^4),he]
  simp only [hu]
  refine (E_mono _ fun ω _ => (sign_moments fun g => v g ω).2).trans ?_
  rw [E_mul_left]
  refine (mul_le_mul_of_nonneg_left (fourth_sum (by positivity) v hv) (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  rw [pow_succ' (4:ℝ) n,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (3:ℝ) ≤ 4)
    (by positivity)) (sq_nonneg _)

end LogRank.MonoidTest
