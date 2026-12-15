module
public import LogRank.Balance.Gradient

/-!
# The finite variational problem

Transfer a real amount t from b to a, keeping total mass fixed.
The derivative of the potential is the difference of the two scores.
-/
@[expose] public section
noncomputable section
namespace LogRank.Balance
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {M : Type} [Fintype M] [AddCommMonoid M]

def direction (a b x : M) : ℝ :=
  (if x = a then 1 else 0) - (if x = b then 1 else 0)

def line (μ : Law M) (a b : M) (t : ℝ) (x : M) := μ x + t * direction a b x

omit [AddCommMonoid M] in
theorem difference (a b : M) (f : M → ℝ) :
    ∑ x, direction a b x * f x = f a - f b := by
  simp [direction,sub_mul,sum_sub_distrib,ite_mul]

omit [AddCommMonoid M] in
@[simp] theorem line_zero (μ : Law M) (a b : M) : line μ a b 0 = μ := by
  ext x
  simp [line]

omit [AddCommMonoid M] in
theorem line_support {μ : Law M} {a b : M} (ha : 0 < μ a) (hb : 0 < μ b)
    (t : ℝ) (x : M) (hx : μ x = 0) : line μ a b t x = 0 := by
  have hxa : x ≠ a := by rintro rfl; linarith
  have hxb : x ≠ b := by rintro rfl; linarith
  simp [line,direction,hxa,hxb,hx]

omit [AddCommMonoid M] in
theorem deriv_line (μ : Law M) (a b x : M) :
    HasDerivAt (fun t => line μ a b t x) (direction a b x) 0 := by
  simpa [line] using ((hasDerivAt_id' (0:ℝ)).mul_const (direction a b x)).const_add (μ x)

def bias (p : Law M) (u : M → ℝ) : ℝ :=
  ∑ x, (negMulLog (u x) + u x * (2*log (p x)))

omit [AddCommMonoid M] in
theorem deriv_bias (p : Law M) {μ : Law M} {a b : M} (ha : 0 < μ a) (hb : 0 < μ b) :
    HasDerivAt (fun t => bias p (line μ a b t))
      ((2*log (p a) - log (μ a)) - (2*log (p b) - log (μ b))) 0 := by
  have ht := HasDerivAt.fun_sum (u := (univ : Finset M)) fun x _ =>
    (deriv_summand (deriv_line μ a b x) (fun hx t =>
      line_support ha hb t x (by simpa only [line_zero] using hx))).add
        ((deriv_line μ a b x).mul_const (2*log (p x)))
  convert ht using 1
  · rfl
  simp only [line_zero,sum_add_distrib]
  rw [difference,show (∑ x, (-log (μ x) - 1) * direction a b x) =
      (-log (μ a)-1) - (-log (μ b)-1) by
    simpa only [mul_comm] using difference a b (fun x => -log (μ x)-1)]
  ring

def half (p : Law M) (u : M → ℝ) (x : M) : ℝ := (p x + u x)/2

def term (p : Law M) (u : M → ℝ) (i : ℕ) : ℝ :=
  2 * entropy (half p u) (i+1) / ((i:ℝ)+1)

def potential (p : Law M) (N : ℕ) (u : M → ℝ) : ℝ :=
  bias p u + avg N (term p u)

theorem continuous_potential (p : Law M) (N : ℕ) : Continuous (potential p N) := by
  have hb : Continuous (bias p) := by unfold bias; fun_prop
  have h : Continuous (half p) := by unfold half; fun_prop
  have ht (i : ℕ) : Continuous (fun u => term p u i) :=
    (continuous_const.mul ((continuous_entropy (i+1)).comp h)).div_const _
  exact hb.add ((continuous_finsetSum (range N) (fun i _ => ht i)).div_const _)

def score (p μ : Law M) (N : ℕ) (x : M) :=
  2*log (p x) - log (μ x) + field (blend p μ) N x

theorem deriv_term (p : Law M) {μ : Law M} {a b : M}
    (ha : 0 < μ a) (hb : 0 < μ b) (i : ℕ) :
    HasDerivAt (fun t => term p (line μ a b t) i)
      (((MonoidHeat.walk (blend p μ) i).E fun q =>
        -log (MonoidHeat.walk (blend p μ) (i+1) (a+q))) -
       ((MonoidHeat.walk (blend p μ) i).E fun q =>
        -log (MonoidHeat.walk (blend p μ) (i+1) (b+q)))) 0 := by
  let u t := half p (line μ a b t)
  have he : u 0 = blend p μ := by simp only [u,line_zero]; rfl
  have hs (t x) (hx : blend p μ x = 0) : u t x = 0 := by
    rw [blend_apply] at hx
    simp only [u,half,line_support ha hb t x (by linarith [p.nn x,μ.nn x])]
    linarith [p.nn x,μ.nn x]
  have h (x) : HasDerivAt (fun t => u t x) (direction a b x / 2) 0 :=
    ((deriv_line μ a b x).const_add (p x)).div_const _
  have hh := ((deriv_entropy (blend p μ) _ he h hs i).const_mul 2).div_const ((i:ℝ)+1)
  convert hh using 1
  · rfl
  simp only [E_sub,E_const,div_mul_eq_mul_div,← sum_div,difference]
  field_simp
  ring

theorem deriv_potential (p : Law M) (N : ℕ) {μ : Law M} {a b : M}
    (ha : 0 < μ a) (hb : 0 < μ b) :
    HasDerivAt (fun t => potential p N (line μ a b t))
      (score p μ N a - score p μ N b) 0 := by
  have ht := (HasDerivAt.fun_sum (u := range N) fun i _ => deriv_term p ha hb i).div_const (N:ℝ)
  convert (deriv_bias p ha hb).add ht using 1
  · rfl
  simp only [score,field,avg,sum_sub_distrib]
  ring

end LogRank.Balance
