module

public import LogRank.SwapSpec
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Rearranging a pair on a common sum fiber

Two elementary consequences of small convolution norm:
* Orthogonality bounds every input atom.
* Most fibers admit a resampling supported on separated phase products.

The kernel is substochastic. Its rows sum to one on good fibers and
vanish on bad fibers. This makes both the mass lost and the pointwise
domination of the output explicit.
-/

@[expose] public section
noncomputable section

namespace LogRank

open Finset
open scoped Classical ComplexConjugate

variable {A : Type} [Fintype A] [AddCommGroup A]

namespace Swap

private def evaluate (a : A → ℂ) (χ : AddChar A ℂ) : ℂ := ∑ x, a x * χ x

private theorem evaluate_sq (a : A → ℂ) (χ : AddChar A ℂ) :
    (evaluate a χ)^2 = ∑ h, convSq a h * χ h := by
  rw [evaluate,sq,sum_mul]
  simp only [convSq,sum_mul,mul_sum]
  rw [sum_comm (s := (univ : Finset A)) (t := (univ : Finset A))
    (f := fun h x => a x * a (h-x) * χ h)]
  refine sum_congr rfl fun x _ => ?_
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => ?_
  rw [show (Equiv.addLeft x) y = x+y from rfl,add_sub_cancel_left,AddChar.map_add_eq_mul]
  ring

private theorem evaluate_norm_sum (a : A → ℂ) :
    ∑ χ : AddChar A ℂ, ‖evaluate a χ‖^2 =
      Fintype.card A * ∑ x, ‖a x‖^2 := by
  have e (χ : AddChar A ℂ) : evaluate a χ * conj (evaluate a χ) =
      ∑ x, ∑ y, (a x * conj (a y)) * χ (x-y) := by
    rw [evaluate,map_sum,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [map_mul,AddChar.map_sub_eq_div,div_eq_mul_inv,AddChar.inv_apply_eq_conj]
    ring
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj',e]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum,AddChar.sum_apply_eq_ite,sub_eq_zero]
  simp [mul_comm]

end Swap

/-- The squared ℓ₂ norm is at most the ℓ₁ norm of the convolution square. -/
theorem energy_le_convSq (a : A → ℂ) : ∑ s, ‖a s‖^2 ≤ ∑ h, ‖convSq a h‖ := by
  have hc : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hc
  rw [← Swap.evaluate_norm_sum]
  calc
    _ ≤ ∑ _ : AddChar A ℂ, ∑ h, ‖convSq a h‖ := by
      refine sum_le_sum fun χ _ => ?_
      rw [← norm_pow,Swap.evaluate_sq]
      refine (norm_sum_le _ _).trans_eq ?_
      simp [AddChar.norm_apply]
    _ = _ := by simp [AddChar.card_eq]

namespace Swap

private def phase (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)

private theorem phase_unit (z : ℂ) : ‖phase z‖ = 1 := by
  by_cases hz : z = 0
  · simp [phase,hz]
  simp [phase,hz]

private theorem phase_recover (z : ℂ) : (‖z‖ : ℂ) * phase z = z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [phase,ite_eq_right hz]
  exact mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hz)

private theorem proj_bound {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    1 ≤ 2 * (u * conj v).re + (if 1 ≤ ‖u-v‖ then 3 else 0) := by
  by_cases h : 1 ≤ ‖u-v‖
  · have he := (abs_le.mp (Complex.abs_re_le_norm (u * conj v))).1
    rw [norm_mul,Complex.norm_conj,hu,hv] at he
    rw [ite_eq_left h]
    linarith
  have he := pow_le_pow_left₀ (norm_nonneg (u-v)) (le_of_not_ge h) 2
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq,hu,hv] at he
  rw [ite_eq_right h]
  linarith

variable (a : A → ℂ)

private def wt (h x : A) : ℝ := ‖a x‖ * ‖a (h-x)‖

omit [Fintype A] in
private theorem wt_nn (h x : A) : 0 ≤ wt a h x := by unfold wt; positivity

private def mass (h : A) : ℝ := ∑ x, wt a h x

private theorem mass_nn (h : A) : 0 ≤ mass a h := sum_nonneg fun _ _ => wt_nn a h _

private def prodPhase (h x : A) : ℂ := phase (a x) * phase (a (h-x))

omit [Fintype A] in
private theorem prodPhase_unit (h x : A) : ‖prodPhase a h x‖ = 1 := by
  simp [prodPhase,phase_unit]

omit [Fintype A] in
private theorem prodPhase_recover (h x : A) :
    (wt a h x : ℂ) * prodPhase a h x = a x * a (h-x) := by
  rw [wt,Complex.ofReal_mul,prodPhase,mul_mul_mul_comm,phase_recover,phase_recover]

private def separated (h : A) (u : ℂ) (x : A) : ℝ :=
  if 1 ≤ ‖u-prodPhase a h x‖ then wt a h x else 0

omit [Fintype A] in
private theorem sep_nn (h : A) (u : ℂ) (x : A) : 0 ≤ separated a h u x := by
  unfold separated
  split
  · exact wt_nn _ _ _
  exact le_rfl

omit [Fintype A] in
private theorem sep_le (h : A) (u : ℂ) (x : A) : separated a h u x ≤ wt a h x := by
  unfold separated
  split
  · exact le_rfl
  exact wt_nn _ _ _

omit [Fintype A] in
private theorem wt_bound (h : A) {u : ℂ} (hu : ‖u‖ = 1) (x : A) :
    wt a h x ≤ 2 * (u * conj (a x * a (h-x))).re + 3 * separated a h u x := by
  have he : (u * conj (a x * a (h-x))).re =
      wt a h x * (u * conj (prodPhase a h x)).re := by
    rw [← prodPhase_recover a h x,map_mul,Complex.conj_ofReal,
      mul_left_comm,Complex.re_ofReal_mul]
  have hp := mul_le_mul_of_nonneg_left (proj_bound hu (prodPhase_unit a h x)) (wt_nn a h x)
  rw [he,separated]
  split <;> rename_i hh
  · rw [ite_eq_left hh] at hp
    linarith
  · rw [ite_eq_right hh] at hp
    linarith

private theorem fiber_bound (h : A) {u : ℂ} (hu : ‖u‖ = 1) :
    mass a h ≤ 2 * ‖convSq a h‖ + 3 * ∑ x, separated a h u x := by
  have hp := sum_le_sum (s := univ) fun x _ => wt_bound a h hu x
  rw [sum_add_distrib,← mul_sum,← mul_sum,← Complex.re_sum,← mul_sum,← map_sum] at hp
  have hr := Complex.re_le_norm (u * conj (convSq a h))
  rw [norm_mul,hu,one_mul,Complex.norm_conj] at hr
  exact hp.trans (add_le_add_left (mul_le_mul_of_nonneg_left hr (by norm_num)) _)

private def good (h : A) : Prop := 4 * ‖convSq a h‖ < mass a h

private theorem good_pos {h : A} (hg : good a h) : 0 < mass a h :=
  lt_of_le_of_lt (by positivity : (0:ℝ) ≤ 4 * ‖convSq a h‖) hg

private theorem separated_mass {h : A} (hg : good a h) {u : ℂ} (hu : ‖u‖ = 1) :
    mass a h ≤ 6 * ∑ x, separated a h u x := by
  unfold good at hg
  linarith [fiber_bound a h hu]

private theorem separated_pos {h : A} (hg : good a h) {u : ℂ} (hu : ‖u‖ = 1) :
    0 < ∑ x, separated a h u x := by
  linarith [good_pos a hg,separated_mass a hg hu]

/-- On a good fiber, resample conditioned on phase separation. -/
private def row (h : A) (u : ℂ) (x : A) : ℝ :=
  if good a h then separated a h u x / ∑ s, separated a h u s else 0

private theorem row_nn (h : A) (u : ℂ) (x : A) : 0 ≤ row a h u x := by
  unfold row
  split
  · exact div_nonneg (sep_nn a h u x) (sum_nonneg fun _ _ => sep_nn a h u _)
  exact le_rfl

private theorem row_total (h : A) {u : ℂ} (hu : ‖u‖ = 1) :
    ∑ x, row a h u x = if good a h then 1 else 0 := by
  by_cases hg : good a h
  · simp only [row,ite_eq_left hg,← sum_div,div_self (separated_pos a hg hu).ne']
  simp [row,hg]

private theorem row_bound (h : A) {u : ℂ} (hu : ‖u‖ = 1) (x : A) :
    row a h u x ≤ (6 * wt a h x) / mass a h := by
  by_cases hg : good a h
  · rw [row,ite_eq_left hg,div_le_div_iff₀ (separated_pos a hg hu) (good_pos a hg)]
    calc
      _ ≤ wt a h x * (6 * ∑ s, separated a h u s) :=
        mul_le_mul (sep_le a h u x) (separated_mass a hg hu) (mass_nn a h) (wt_nn a h x)
      _ = _ := by ring
  rw [row,ite_eq_right hg]
  exact div_nonneg (mul_nonneg (by norm_num) (wt_nn a h x)) (mass_nn a h)

private def kernel (s t x y : A) : ℝ :=
  if s+t = x+y then row a (s+t) (phase (a s) * phase (a t)) x else 0

private theorem kernel_nn (s t x y : A) : 0 ≤ kernel a s t x y := by
  unfold kernel
  split
  · exact row_nn _ _ _ _
  exact le_rfl

private theorem kernel_total (s t : A) :
    ∑ x, ∑ y, kernel a s t x y = if good a (s+t) then 1 else 0 := by
  have hu : ‖phase (a s) * phase (a t)‖ = 1 := by simp [phase_unit]
  rw [← row_total a (s+t) hu]
  refine sum_congr rfl fun x _ => ?_
  simp only [kernel,eq_comm (a := s+t),← eq_sub_iff_add_eq']
  simp

private theorem kernel_support (s t x y : A) (hk : kernel a s t x y ≠ 0) :
    s+t = x+y ∧ 1 ≤ ‖phase (a s) * phase (a t) - phase (a x) * phase (a y)‖ := by
  have he : s+t = x+y := by
    by_contra h
    simp [kernel,h] at hk
  refine ⟨he,?_⟩
  by_contra h
  simp [kernel,he,row,separated,prodPhase,h] at hk

private theorem kernel_miss :
    (∑ s, ∑ t, ‖a s‖ * ‖a t‖ * (1 - ∑ x, ∑ y, kernel a s t x y)) ≤
    4 * ∑ h, ‖convSq a h‖ := by
  simp_rw [kernel_total]
  calc
    _ = ∑ h, mass a h * (1 - if good a h then 1 else 0) := by
      simp only [mass,sum_mul]
      rw [sum_comm (f := fun h s => wt a h s * (1 - if good a h then 1 else 0))]
      refine sum_congr rfl fun s _ => Fintype.sum_equiv (Equiv.addLeft s) _ _ fun t => ?_
      rw [show (Equiv.addLeft s) t = s+t from rfl,wt,add_sub_cancel_left]
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun h _ => ?_
      by_cases hg : good a h
      · rw [ite_eq_left hg,sub_self,mul_zero]
        positivity
      rw [ite_eq_right hg,sub_zero,mul_one]
      exact le_of_not_gt hg

private theorem kernel_output (x y : A) :
    (∑ s, ∑ t, ‖a s‖ * ‖a t‖ * kernel a s t x y) ≤ 6 * ‖a x‖ * ‖a y‖ := by
  calc
    _ = ∑ s, wt a (x+y) s * row a (x+y) (prodPhase a (x+y) s) x := by
      refine sum_congr rfl fun s _ => ?_
      simp only [kernel,mul_ite,mul_zero,← eq_sub_iff_add_eq']
      simp [wt,prodPhase]
    _ ≤ ∑ s, wt a (x+y) s * (6 * wt a (x+y) x / mass a (x+y)) :=
      sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (row_bound a _ (prodPhase_unit a _ _) _) (wt_nn a _ _)
    _ = mass a (x+y) * (6 * wt a (x+y) x / mass a (x+y)) := by rw [← sum_mul]; rfl
    _ ≤ 6 * wt a (x+y) x := by
      rcases (mass_nn a (x+y)).eq_or_lt with hm|hm
      · rw [← hm,zero_mul]
        exact mul_nonneg (by norm_num) (wt_nn a _ _)
      exact (mul_div_cancel₀ _ hm.ne').le
    _ = _ := by rw [wt,add_sub_cancel_left,mul_assoc]

end Swap

/-- A separated rearrangement with loss bounded by four times the convolution norm. -/
theorem swap_theorem : SwapTheorem := by
  intro A _ _ a δ _ hδ
  refine ⟨fun s => ?_,fun s => Swap.phase (a s),Swap.kernel a,fun s => Swap.phase_unit _,
    Swap.kernel_nn a,?_,?_,Swap.kernel_output a,Swap.kernel_support a⟩
  · exact (single_le_sum (f := fun s => ‖a s‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ s)).trans ((energy_le_convSq a).trans hδ)
  · intro s t
    rw [Swap.kernel_total]
    split <;> norm_num
  exact (Swap.kernel_miss a).trans (mul_le_mul_of_nonneg_left hδ (by norm_num))

end LogRank
