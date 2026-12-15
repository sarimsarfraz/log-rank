module
public import LogRank.TangentShift.Mean

/-! Concentration after a Lipschitz operation on two observables, recentered at the new mean. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentShift
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleTransfer ScaleAlgebra ScaleNuclear CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V U : Type} [Fintype X] [Fintype V] [Fintype U] {μ ν : Law X}
  {K a σ : ℝ} {v : X → V → ℝ}

variable {g f h : X → ℝ} {L r t : ℝ}

def Differences (ν : Law X) (g h f : X → ℝ) (L : ℝ) : Prop :=
  ∀ x y, 0 < ν x → 0 < ν y → |f x - f y| ≤ L * (|g x - g y| + |h x - h y|)

lemma centered (hL : 0 < L) (hd : Differences ν g h f L) (μ : Law X)
    (x : X) (hx : 0 < ν x) :
    dev ν f x ≤ L * (dev μ g x + dev μ h x + (ν.E (dev μ g) + ν.E (dev μ h))) := by
  have he : dev ν f x = |ν.E (fun y => f x - f y)| := by rw [Law.E_sub,Law.E_const]; rfl
  rw [he,← Law.E_add,← ν.E_const (dev μ g x + dev μ h x),← Law.E_add,← Law.E_mul_left]
  refine (ν.abs_E_le _).trans (ν.E_mono fun y hy => ?_)
  refine (hd x y hx hy).trans (mul_le_mul_of_nonneg_left ?_ hL.le)
  have ht (u : X → ℝ) : |u x-u y| ≤ dev μ u x + dev μ u y := by
    unfold dev
    rw [abs_sub_comm (u y)]
    exact abs_sub_le _ _ _
  linarith only [ht g,ht h]

lemma large_deviation {A B : ℝ} (ha : 0 < A) (ht : 0 < t)
    (hc : 10^4 * L^2 * B ≤ A) (hb : 1/2 ≤ B*t^2) :
    L * (8/√A + 8/√A) ≤ t/2 := by
  rw [← add_div,← mul_div_assoc,div_le_iff₀ (sqrt_pos_of_pos ha)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (t/2),sq_sqrt ha.le]
  nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg t),
    mul_le_mul_of_nonneg_left hb (sq_nonneg L),sq_nonneg L]

lemma two_deviations {A B : ℝ} (hl : 0 < L)
    (hc : 10^4 * L^2 * B ≤ A) (hb : 1/2 ≤ B*t^2) :
    exp 1 * (2 * exp (-A * (t/(4*L))^2)) + exp 1 * (2 * exp (-A * (t/(4*L))^2)) ≤
      2 * exp (-B * t^2) := by
  have hh : exp 1 * exp 1 * exp (-A * (t/(4*L))^2) ≤ exp (-B * t^2) := by
    rw [← exp_add,← exp_add,exp_le_exp,div_pow,← mul_div_assoc,
      ← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg t),
      mul_le_mul_of_nonneg_left hb (sq_nonneg L),sq_nonneg L]
  have h₁ : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  linarith only [hh,mul_le_mul_of_nonneg_right h₁
    (mul_nonneg (exp_pos 1).le (exp_pos (-A * (t/(4*L))^2)).le)]

theorem recenter (hk : 0 < K) (hL : 0 < L) (hl : 10^4 * L^2 * K^r ≤ K^a)
    (hg : Tails μ K a g) (hh : Tails μ K a h) (hn : Change μ ν 1)
    (hd : Differences ν g h f L) : Tails ν K r f := by
  intro t ht
  rcases le_total (K^r * t^2) (1/2) with hs|hs
  · refine (ν.prob_le_one _).trans ?_
    rw [neg_mul,exp_neg,← div_eq_mul_inv,one_le_div (exp_pos _),
      ← le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)]
    exact hs.trans TangentStates.two_log.1
  let q := t/(4*L)
  have hq : 0 < q := by unfold q; positivity
  have he : ν.prob (fun x => t < |f x - ν.E f|) ≤
      ν.prob (fun x => q < dev μ g x ∨ q < dev μ h x) := by
    apply Stretched.prob_mono_on
    intro x hx hx'
    by_contra! hf
    have hc := centered hL hd μ x hx
    have h₀ := large_deviation (by positivity) ht hl hs
    have h₁ := mul_le_mul_of_nonneg_left
      (add_le_add (mean_dev hk hg hn) (mean_dev hk hh hn)) hL.le
    have h₂ := mul_le_mul_of_nonneg_left (add_le_add hf.1 hf.2) hL.le
    have h₃ : (4*L)*q = t := mul_div_cancel₀ _ (by positivity)
    change t < dev ν f x at hx'
    linarith only [hc,h₀,h₁,h₂,h₃,hx']
  exact he.trans ((Stretched.prob_or ν _ _).trans
    ((add_le_add (dev_tail hg hn hq) (dev_tail hh hn hq)).trans (two_deviations hL hl hs)))

end LogRank.TangentShift
