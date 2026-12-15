module
public import LogRank.TangentStates.Upper

/-! A finite dyadic summation of likelihood tails, uniform over the auxiliary register. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

section
variable {X : Type} [Fintype X] {μ : Law X} {g : X → ℝ} {B : ℝ}

lemma cap_step (μ : Law X) (g : X → ℝ) (r : ℝ) :
    μ.E (fun x => min (g x) (2*r)) ≤
      μ.E (fun x => min (g x) r) + r * μ.prob (fun x => r < g x) := by
  rw [Law.prob_E,← Law.E_mul_left,← Law.E_add]
  apply μ.E_mono
  intro x _
  split
  · next hx =>
    rw [min_eq_right hx.le,mul_one,← two_mul]
    exact min_le_right _ _
  · next hx =>
    rw [mul_zero,add_zero,min_eq_left (le_of_not_gt hx)]
    exact min_le_left _ _

lemma capped (hb : 4 ≤ B) (ht : ∀ r, B ≤ r → μ.prob (fun x => r < g x) ≤ 4/r^2) (n : ℕ) :
    μ.E (fun x => min (g x) (2^n * B)) ≤ 2*B - 8/(2^n * B) := by
  have hp : 0 < B := by linarith
  induction n with
  | zero =>
    rw [pow_zero,one_mul]
    refine (μ.E_le_of_forall_le (b := B) (fun _ _ => min_le_right _ _)).trans ?_
    rw [le_sub_comm,div_le_iff₀ hp]
    nlinarith
  | succ n ih =>
    let r := (2:ℝ)^n * B
    have hr : B ≤ r := le_mul_of_one_le_left hp.le (one_le_pow₀ (by norm_num))
    have hp' := hp.trans_le hr
    rw [pow_succ',mul_assoc]
    refine (cap_step μ g r).trans ((add_le_add ih
      (mul_le_mul_of_nonneg_left (ht _ hr) hp'.le)).trans ?_)
    change 2*B - 8/r + r*(4/r^2) ≤ 2*B - 8/(2*r)
    exact le_of_eq (by field_simp; ring)

theorem dyadic (hb : 4 ≤ B) (ht : ∀ r, B ≤ r → μ.prob (fun x => r < g x) ≤ 4/r^2) :
    μ.E g ≤ 2*B := by
  obtain ⟨x,_⟩ := μ.exists_pos
  obtain ⟨y,_,h⟩ := Finset.exists_max_image univ g ⟨x,mem_univ _⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (g y) (by norm_num : (1:ℝ) < 2)
  have he : μ.E g = μ.E (fun x => min (g x) (2^n * B)) := by
    exact μ.E_congr fun i _ => (min_eq_left ((h i (mem_univ i)).trans
      (hn.le.trans (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ B))))).symm
  rw [he]
  have hp : 0 < B := by linarith
  exact (capped hb ht n).trans (sub_le_self _ (by positivity))

end

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}
 {a : Signal μ ι} {b : Signal μ κ} {D k : ℝ} {m : ℕ}

lemma degree_sq (hm : 1 ≤ m) : 4 ≤ (2*(m:ℝ))^2 := by
  nlinarith only [show (1:ℝ) ≤ m from Nat.one_le_cast.mpr hm]

theorem Input.fractional (h : Input a b D k m) :
    (spectralLaw (a.prod b).ensemble.state (a.independent b).ensemble.state).E
      (fun p => exp (score (a.prod b).ensemble.state (a.independent b).ensemble.state p / exponent D)) ≤
      2 * (2*(m:ℝ))^2 := by
  apply dyadic (degree_sq h.copies)
  intro r hr
  have hp : 0 < r := by linarith [degree_sq h.copies]
  have hd : 0 < exponent D := by linarith [exponent_big h.dim]
  have hm := h.copies
  have ht : 2 * exponent D * log (2*(m:ℝ)) ≤ log r * exponent D := by
    have hh := log_le_log (by positivity) hr
    rw [log_pow,Nat.cast_ofNat] at hh
    linarith only [mul_le_mul_of_nonneg_right hh hd.le]
  simp_rw [← log_lt_iff_lt_exp hp,lt_div_iff₀ hd]
  refine (h.positive_tail ht).trans ?_
  rw [mul_div_cancel_right₀ _ hd.ne',div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have he : (r^2)⁻¹ = exp (-(2*log r)) := by
    rw [exp_neg,two_mul,exp_add,exp_log hp,sq]
  rw [he,exp_le_exp]
  linarith [log_nonneg (by linarith [degree_sq h.copies] : 1 ≤ r)]

end LogRank.TangentStates
