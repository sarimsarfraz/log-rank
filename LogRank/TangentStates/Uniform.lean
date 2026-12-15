module
public import LogRank.TangentStates.Effect
public import LogRank.TangentStates.Fractional

/-! Testing at every accuracy, with no upper threshold on the likelihood ratio. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

lemma scale_cost {u L : ℝ} (hu : 2 ≤ u) (hl : u^3 ≤ L) :
    L/(1/u) * (1/L^2) ≤ (1/2)/u := by
  have hp : 0 < u := by linarith
  have hl' : 0 < L := lt_of_lt_of_le (by positivity) hl
  rw [show L/(1/u) * (1/L^2) = u/L by field_simp]
  rw [div_le_div_iff₀ hl' hp]
  nlinarith only [hl,mul_le_mul_of_nonneg_right hu (sq_nonneg u)]

lemma scale_tail {u : ℝ} (hu : 2 ≤ u) :
    4 * exp (-100 * log u) ≤ (1/2) / u := by
  have hp : 0 < u := by linarith
  have he : exp (-100 * log u) ≤ 1/u^4 := by
    rw [one_div,← exp_log (by positivity : 0 < u^4),← exp_neg,exp_le_exp,log_pow]
    norm_num
    linarith [log_nonneg (by linarith : 1 ≤ u)]
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  have ht : (8:ℝ) ≤ u^3 :=
    (by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) hu _)
  field_simp
  linarith

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}
 {a : Signal μ ι} {b : Signal μ κ} {D k : ℝ} {m : ℕ}

theorem Input.uniform (h : Input a b D k m) {u : ℝ} (hu : 2*(m:ℝ) ≤ u)
    {J : Mat (ι × κ)} (hj : Contractive J)
    (ht : (J * (a.independent b).ensemble.state.A).trace ≤ 1 / u^(4*exponent D)) :
    (J * (a.prod b).ensemble.state.A).trace ≤ 2 / u := by
  let R := (a.prod b).ensemble.state
  let Z := (a.independent b).ensemble.state
  let L := u^(2*exponent D)
  have hu' : 2 ≤ u := by linarith [show (1:ℝ) ≤ m from Nat.one_le_cast.mpr h.copies]
  have hp : 0 < u := by linarith
  have ha := exponent_big h.dim
  have hl : u^3 ≤ L := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
  have hl' : 0 < L := lt_of_lt_of_le (by positivity) hl
  have hh : tail R Z L ≤ (1/2)/u := by
    have hm := h.copies
    have ht' : 2 * exponent D * log (2*(m:ℝ)) ≤ 2 * exponent D * log u :=
      mul_le_mul_of_nonneg_left (log_le_log (by positivity) hu) (by linarith)
    have hh := h.positive_tail ht'
    rw [score_tail (a.ac b),show -50 * (2 * exponent D * log u / exponent D) =
      -100 * log u by have hh : 0 < exponent D := by linarith
                      field_simp
                      ring] at hh
    rw [show L = exp (2 * exponent D * log u) by unfold L; rw [rpow_def_of_pos hp,mul_comm]]
    exact hh.trans (scale_tail hu')
  have hc : (J * Z.A).trace ≤ 1/L^2 := by
    unfold L
    rw [← Real.rpow_mul_natCast hp.le,Nat.cast_ofNat,show 2*exponent D*2=4*exponent D by ring]
    exact ht
  refine (effect_tail R Z hj hl'.le (by positivity : 0 < 1/u)).trans ?_
  have hg := (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ L/(1/u))).trans
    (scale_cost hu' hl)
  calc
    _ ≤ (1/2)/u + 1/u + (1/2)/u := add_le_add (add_le_add hh le_rfl) hg
    _ = _ := by ring

end LogRank.TangentStates
