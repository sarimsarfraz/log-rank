module
public import LogRank.TangentStates.Uniform
public import LogRank.ScaleTransfer.Spec

/-! Changing the base to the scalar concentration rate. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}
 {a : Signal μ ι} {b : Signal μ κ} {D k : ℝ} {m : ℕ}

theorem Input.rare (h : Input a b D k m) {δ : ℝ} (hp : 0 < δ) (hd : δ ≤ 1)
    {J : Mat (ι × κ)} (hj : Contractive J)
    (ht : (J * (a.independent b).ensemble.state.A).trace ≤
      1 / (2*(m:ℝ)/δ)^(4*exponent D)) :
    (J * (a.prod b).ensemble.state.A).trace ≤ δ := by
  have hm : (1:ℝ) ≤ m := Nat.one_le_cast.mpr h.copies
  refine (h.uniform (le_div_self (by positivity) hp hd) hj ht).trans ?_
  rw [div_le_iff₀ (by positivity),mul_div_cancel₀ _ hp.ne']
  linarith

variable {K D₀ e : ℝ}

omit [DecidableEq κ] in
theorem Input.of_scalar (a : Signal μ ι) (b : Signal μ κ) (hk : 2 ≤ K)
    (hd : 1 ≤ D₀) (he : 0 < e) (he' : e ≤ 1) (hm : 1 ≤ m)
    (hl : exponent (D₀/e) ≤ e*log K)
    (hι : (Fintype.card ι : ℝ) ≤ K^D₀) (hκ : (Fintype.card κ : ℝ) ≤ K^(D₀*m))
    (hc : ScaleTransfer.Scalar μ K e a.v) :
    Input a b (D₀/e) (K^e) m := by
  have hp : 0 < K := by linarith
  have hd' : 1 ≤ D₀/e := (le_div_iff₀ he).mpr (by linarith)
  have h₁ : exponent (D₀/e) ≤ log (K^e) := by rw [log_rpow hp]; exact hl
  refine ⟨hd',?_,hm,h₁,?_,?_,?_⟩
  · exact (log_le_log_iff (by norm_num) (by positivity)).mp
      (two_log.2.trans ((by linarith [exponent_big hd'] : 1 ≤ exponent (D₀/e)).trans h₁))
  · rwa [← rpow_mul hp.le,mul_div_cancel₀ _ he.ne']
  · rwa [← rpow_mul hp.le,← mul_assoc,mul_div_cancel₀ _ he.ne']
  · intro F hf t ht
    have hh := hc F (effect_norm hf) t ht
    rw [neg_one_mul]
    refine le_trans ?_ hh
    exact μ.prob_mono fun x hx => lt_of_lt_of_le (by
      change μ.E (fun x => quad F (a.v x)) + t < quad F (a.v x) at hx
      exact lt_sub_iff_add_lt'.mpr hx) (le_abs_self _)

end LogRank.TangentStates
