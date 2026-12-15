module
public import LogRank.ScaleNumbers.Checks

/-! Counting the tests after tensoring the lists, including empty index sets. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleNumbers
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts

variable {K D B U V L P S R W M C ξ θ δ ε N r t z d e c b a u v x y : ℝ} {p q m n : ℕ}
variable {s : Stage} {H : ℝ}

namespace Reserves
variable (h : Reserves s H)
include h

lemma many (hr : s.α ≤ r) : 1000000*H ≤ s.K^r := by
  rw [rpow_def_of_pos s.hk0]
  linarith only [h.enough hr,add_one_le_exp (log s.K*r)]

lemma cap_list : 5*(s.K^s.a)^2 ≤ s.K^(10*s.a) := by
  have hd : 5 ≤ s.K^s.a := by linarith only [h.many (alpha_gauge s),h.large]
  calc
    5*(s.K^s.a)^2 ≤ s.K^s.a*(s.K^s.a)^2 := mul_le_mul_of_nonneg_right hd (sq_nonneg _)
    _ = s.K^(s.a+s.a+s.a) := by
      rw [rpow_add s.hk0,rpow_add s.hk0]; ring
    _ ≤ _ := rpow_le_rpow_of_exponent_le s.hk' (by linarith only [s.ha0])

lemma list (hp : (p:ℝ) ≤ H) : log (2+2^p*exp (s.K^s.a)) ≤ s.K^(10*s.a) := by
  let E := s.K^s.a
  have he : 1000000*H ≤ E := h.many (alpha_gauge s)
  have h₁ : 1 ≤ E := by linarith only [he,h.large]
  have h₂ : Major (2^p*exp E) (2*E) :=
    ((Major.two.pow p).mul (Major.exp_self E)).mono (by linarith only [hp,h.large,he])
  have hh := (Major.two.mono (show 1 ≤ 2*E by linarith)).add_same h₂
  exact (hh.log_le (by positivity)).trans (le_trans
    (by nlinarith only [h₁] : 2*E+1 ≤ 5*E^2) h.cap_list)

lemma lists (hp : (p:ℝ) ≤ H) (hm : (m:ℝ) ≤ H) :
    log (2+((2^p+1)*exp (s.K^s.a)+1)^m) ≤ s.K^(10*s.a) := by
  let E := s.K^s.a
  have he : 1000000*H ≤ E := h.many (alpha_gauge s)
  have h₁ : 1 ≤ E := by linarith only [he,h.large]
  have h₂ : Major (2^p+1) E := by
    have hh := (Major.two.pow p).add_same (Major.one.mono (by positivity))
    exact hh.mono (by linarith only [hp,he,h.large])
  have h₃ := (h₂.mul (Major.exp_self E)).add_same (Major.one.mono (by linarith))
  have h₄ : Major ((((2:ℝ)^p+1)*exp E+1)^m) (3*E^2) := by
    refine (h₃.pow m).mono ?_
    have h₅ : (m:ℝ) ≤ E := by linarith only [he,hm,h.large]
    nlinarith only [h₁,h₅,mul_le_mul_of_nonneg_right h₅ (show 0 ≤ E+E+1 by linarith)]
  have hh := (Major.two.mono (show 1 ≤ 3*E^2 by nlinarith)).add_same h₄
  exact (hh.log_le (by positivity)).trans ((show 3*E^2+1 ≤ 5*E^2 by nlinarith).trans h.cap_list)

end Reserves

end LogRank.ScaleNumbers
