module
public import LogRank.TangentStates.Dyadic
public import LogRank.TangentStates.Log

/-! A logarithmic Hilbert–Schmidt bound for large auxiliary programs. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

lemma square_exp {u : ℝ} (hu : 0 ≤ u) : u^2 ≤ 4 * exp u := by
  have hh := Real.add_one_le_exp (u/2)
  have he : exp u = (exp (u/2))^2 := by rw [sq,← exp_add]; congr 1; ring
  rw [he]
  nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ u/2) (by linarith : u/2 ≤ exp (u/2)) 2]

lemma square_point {A b : ℝ} (ha : 1 ≤ A) (hb : 1 ≤ b) (y : ℝ) :
    (y/A)^2 ≤ 8*(log b)^2 + 8/b^2 * exp (y/A) + 4*exp (-y) := by
  have ha' : 0 < A := by linarith
  have hb' : 0 < b := by linarith
  rcases le_total y 0 with hn|hn
  · have hh : -(y/A) ≤ -y := by rw [← neg_div]; exact div_le_self (by linarith) ha
    have ht := pow_le_pow_left₀ (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hn ha'.le)) hh 2
    rw [neg_sq] at ht
    exact (ht.trans (square_exp (neg_nonneg.mpr hn))).trans (le_add_of_nonneg_left (by positivity))
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  rcases le_total (y/A) (2*log b) with hx|hx
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    nlinarith only [pow_le_pow_left₀ (by positivity) hx 2,sq_nonneg (log b)]
  have hh := square_exp (sub_nonneg.mpr hx)
  rw [exp_sub,two_mul,exp_add,exp_log hb',← sq] at hh
  rw [div_mul_eq_mul_div,mul_div_assoc]
  nlinarith only [hh,sq_nonneg (y/A - 4 * log b)]

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}
 {a : Signal μ ι} {b : Signal μ κ} {D k : ℝ} {m : ℕ}

theorem Input.second (h : Input a b D k m) :
    (spectralLaw (a.prod b).ensemble.state (a.independent b).ensemble.state).E
      (fun p => score (a.prod b).ensemble.state (a.independent b).ensemble.state p ^ 2) ≤
      (10 * exponent D * log (2*(m:ℝ)))^2 := by
  let Y := score (a.prod b).ensemble.state (a.independent b).ensemble.state
  let P := (spectralLaw (a.prod b).ensemble.state (a.independent b).ensemble.state)
  let B := 2*(m:ℝ)
  have hb : 1 ≤ B := by unfold B; linarith [show (1:ℝ) ≤ m from Nat.one_le_cast.mpr h.copies]
  have hb' := zero_lt_one.trans_le hb
  have ha : 1 ≤ exponent D := by linarith [exponent_big h.dim]
  have hh := P.E_mono (f := fun p => (Y p/exponent D)^2)
    (fun p _ => square_point ha hb (Y p))
  simp only [div_pow,div_eq_inv_mul _ (exponent D ^ 2),Law.E_add,Law.E_const,Law.E_mul_left] at hh
  have h₁ : 8 / B^2 * P.E (fun p => exp (Y p / exponent D)) ≤ 16 := by
    apply (mul_le_mul_of_nonneg_left h.fractional (by positivity : 0 ≤ 8/B^2)).trans
    change 8/B^2 * (2*B^2) ≤ 16
    field_simp
    norm_num
  have h₂ : P.E (fun p => exp (-Y p)) ≤ 1 := score_reverse (a.ac b)
  have h₃ : 1/2 ≤ log B := deg_log h.copies
  have ht : (exponent D ^ 2)⁻¹ * P.E (fun p => Y p ^ 2) ≤ 100*(log B)^2 := by
    nlinarith only [hh,h₁,h₂,h₃]
  rw [inv_mul_eq_div,div_le_iff₀ (by have := zero_lt_one.trans_le ha; positivity)] at ht
  exact ht.trans_eq (by unfold B; ring)

theorem Input.logarithmic (h : Input a b D k m) :
    let R := (a.prod b).ensemble.state
    let Z := (a.independent b).ensemble.state
    0 ≤ R.rel Z ∧ R.rel Z ≤ √(hs2 ((R.logM-Z.logM) * root R.psd)) ∧
      √(hs2 ((R.logM-Z.logM) * root R.psd)) ≤ 10 * exponent D * log (2*(m:ℝ)) := by
  intro R Z
  refine ⟨R.rel_nonneg Z (a.ac b),rel_le _ _,sqrt_le_iff.mpr ⟨?_,?_⟩⟩
  · exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [exponent_big h.dim]))
      (by linarith [deg_log h.copies])
  · rw [← score_square]
    exact h.second

end LogRank.TangentStates
