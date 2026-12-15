module

public import LogRank.ScaleBundle.Gauge
public import LogRank.ScaleBundle.Map

/-!
# Pairing padded tuples against a scaled product witness
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace Bundle

variable {H G I J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {s : ℕ}
  {N : Gauge (∀ j, W j)} {Y : Gauge G} {C : Matrix (∀ j, W j) (H × G) ℝ}
  {β : I → G → ℝ} {w : ∀ j, W j → ℝ} {p : Fin s → H → ℝ} {y : Fin s → G → ℝ}
  {F α Q R L h t b : ℝ}

def evalPair (C : Matrix (∀ j, W j) (H × G) ℝ) (w : ∀ j, W j → ℝ)
    (x : H → ℝ) (z : G → ℝ) : ℝ := product w ⬝ᵥ (C *ᵥ prodVec x z)

lemma eval_scale (C : Matrix (∀ j, W j) (H × G) ℝ) (w : ∀ j, W j → ℝ)
    (x : H → ℝ) (z : G → ℝ) (a b : ℝ) :
    evalPair C w (a • x) (b • z) = a*b*evalPair C w x z := by
  rw [evalPair,evalPair,prodVec_scale,mulVec_smul,dotProduct_smul,smul_eq_mul]

lemma collect_target (hq : 0 < Q) (h : ℝ)
    (x : Space s H → ℝ) (z : Space s G → ℝ) :
    prodVec x z ⬝ᵥ target (collect s C Q) w (Q/h) =
      (∑ l, evalPair C w (part x l) (part z l))/h := by
  rw [target_dot,collect_mul,smul_dotProduct,smul_eq_mul,dotProduct_comm _ (product w),
    dotProduct_sum]
  unfold evalPair
  rw [← mul_assoc,show Q/h*Q⁻¹ = h⁻¹ by field_simp,inv_mul_eq_div]

lemma pad_target (hq : 0 < Q) (h : ℝ) (p : Fin s → H → ℝ) (y : Fin s → G → ℝ) :
    prodVec (pad p) (pad y) ⬝ᵥ target (collect s C Q) w (Q/h) =
      ((∑ l, evalPair C w (p l) (y l))/(s:ℝ))/h := by
  rw [collect_target hq]
  simp only [part_pad,eval_scale,interval_sq,← Finset.sum_div,inv_mul_eq_div]

lemma exchange_target (C : Matrix (∀ j, W j) (H × G) ℝ) (w : ∀ j, W j → ℝ)
    (r : ℝ) (x : H → ℝ) (z : G → ℝ) :
    prodVec z x ⬝ᵥ target (exchange C) w r = prodVec x z ⬝ᵥ target C w r := by
  rw [target_dot,target_dot,exchange_mul]

lemma pad_score (hq : 0 < Q) (hh : 0 < h)
    (hc : 2*h/3 ≤ (∑ l, product w ⬝ᵥ (C *ᵥ prodVec (p l) (y l))) / (s:ℝ)) :
    2/3 ≤ prodVec (pad p) (pad y) ⬝ᵥ target (collect s C Q) w (Q/h) := by
  rw [pad_target hq,le_div_iff₀ hh]
  unfold evalPair
  linarith only [hc]

lemma pass_scaled {r : ℝ} {z : (∀ j, W j) → ℝ} (hr : 0 ≤ r)
    (ht : Tests N (lift z) t) : Tests N (lift (r • z)) (r*t) := by
  rw [lift_smul]
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] using ht.scale (r:ℂ)

lemma pass_pad (hq : 0 < Q) (hs : 0 < (s:ℝ)) (hm : 100*α ≤ Q*b)
    (ha : ¬Pass N (collect s C Q) b (pad p) (pad y)) : Violates N C α p y := by
  intro htest
  apply ha
  rw [Pass,collect_pad]
  refine (pass_scaled (by positivity) htest).mono ?_
  rw [mul_assoc,inv_mul_cancel_left₀ hs.ne',inv_mul_le_iff₀ hq]
  exact hm

end Bundle
end LogRank.ScaleTransfer.Coord
