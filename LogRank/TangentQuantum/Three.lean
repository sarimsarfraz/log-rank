module
public import LogRank.TangentQuantum.Rms
public import LogRank.ScaleModel.Regular
public import LogRank.ScaleCuts.Fixed

/-! Concentration of an observable controlled by three scalar deviations. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {K e : ℝ}

def dev (μ : Law X) (f : X → ℝ) (x : X) : ℝ := |f x - μ.E f|

lemma dev_small (hk : 2 ≤ K) (he : 0 < e) (hs : 25000/e ≤ log K)
    {f : X → ℝ} (ht : Tails μ K e f) (hb : ∀ x, 0 < μ x → |f x| ≤ 4) :
    μ.E (dev μ f) ≤ 2 / K^(e/4) := by
  have ht' := ht.stable_abs hb hk he le_rfl
    ((div_le_div_of_nonneg_right (by norm_num : (192:ℝ) ≤ 25000) he.le).trans hs)
    (shift_zero μ (by rw [sub_self, Real.rpow_zero]; norm_num))
  refine ht'.trans ?_
  rw [div_eq_mul_inv 2, ← Real.rpow_neg (by linarith : 0 ≤ K)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by norm_num)

lemma three_tails (hk : 2 ≤ K) (he : 0 < e) (hs : 25000/e ≤ log K)
    {f g a b : X → ℝ} {c : ℝ}
    (hg : Tails μ K e g) (ha : Tails μ K e a) (hb : Tails μ K e b)
    (hg' : ∀ x, 0 < μ x → |g x| ≤ 4)
    (ha' : ∀ x, 0 < μ x → |a x| ≤ 4)
    (hb' : ∀ x, 0 < μ x → |b x| ≤ 4)
    (hc : ∀ x, 0 < μ x → |f x - c| ≤ 4*(dev μ g x + dev μ a x + dev μ b x)) :
    Tails μ K (e/4) f := by
  let k := K^(e/4)
  have hk0 : 0 < K := by linarith
  have hk1 : 5000 ≤ k := by
    unfold k
    rw [Real.rpow_def_of_pos hk0]
    exact le_trans (by linarith [(div_le_iff₀ he).mp hs]) (Real.add_one_le_exp _)
  have hk2 : 0 < k := by linarith
  have hk4 : K^e = k^4 := by
    unfold k
    rw [← Real.rpow_mul_natCast hk0.le]
    congr 1
    push_cast
    ring
  have hm : |μ.E f - c| ≤ 24 / k := by
    rw [← μ.E_const c, ← Law.E_sub]
    refine ((μ.abs_E_le _).trans (μ.E_mono hc)).trans ?_
    rw [Law.E_mul_left, Law.E_add, Law.E_add]
    have h₁ := dev_small hk he hs hg hg'
    have h₂ := dev_small hk he hs ha ha'
    have h₃ := dev_small hk he hs hb hb'
    unfold k
    rw [div_eq_mul_inv 2] at h₁ h₂ h₃
    rw [div_eq_mul_inv 24]
    linarith only [h₁,h₂,h₃]
  intro t ht
  change _ ≤ 2 * exp (-k*t^2)
  rcases le_total (k * t^2) (1/2) with hsmall | hbig
  · refine (μ.prob_le_one _).trans ?_
    rw [neg_mul, exp_neg, ← div_eq_mul_inv, one_le_div (exp_pos _),
      ← le_log_iff_exp_le (by norm_num : (0:ℝ)<2)]
    refine hsmall.trans ?_
    convert one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2) using 1
    norm_num
  have hh : |μ.E f - c| ≤ t/2 := by
    refine hm.trans ((div_le_iff₀ hk2).mpr ?_)
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hbig hk2.le, hk1]
  let A := fun (u : X → ℝ) (x : X) => t/24 < dev μ u x
  have hu : μ.prob (fun x => t < |f x - μ.E f|) ≤
      μ.prob (fun x => A g x ∨ A a x ∨ A b x) := by
    apply prob_mono_on
    intro x hx hx'
    by_contra! h
    unfold A at h
    push Not at h
    have h' := abs_sub_le (f x) c (μ.E f)
    rw [abs_sub_comm c] at h'
    linarith only [h.1,h.2.1,h.2.2,hx',hh,h',hc x hx]
  refine hu.trans ((prob_union _ _ _).trans
    ((add_le_add (hg _ (by positivity : 0 < t/24)) ((prob_union _ _ _).trans
      (add_le_add (ha _ (by positivity : 0 < t/24)) (hb _ (by positivity : 0 < t/24))))).trans ?_))
  rw [hk4]
  have heq : 3 * exp (-(k^4) * (t/24)^2) ≤ exp (-k*t^2) := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (show (3:ℝ) ≤ exp 2 from by linarith only [Real.add_one_le_exp 2])
      (exp_pos _).le) ?_
    rw [← exp_add, Real.exp_le_exp]
    have hh' : 3000 * k ≤ k^4 := by
      rw [show 4 = 3 + 1 from rfl, pow_succ]
      exact mul_le_mul_of_nonneg_right
        (by nlinarith only [hk1, pow_le_pow_left₀ (by norm_num) hk1 3]) hk2.le
    nlinarith only [mul_le_mul_of_nonneg_right hh' (sq_nonneg t), hbig]
  linarith only [heq]

end LogRank.TangentQuantum
