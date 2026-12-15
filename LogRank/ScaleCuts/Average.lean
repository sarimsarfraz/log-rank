module
public import LogRank.ScaleCuts.Precision

/-! Averaging the simultaneous operator inequality against an arbitrary second input. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord
open ScaleModel (Op)

variable {X U V Z W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
  [Fintype W] [Fintype I] [Fintype J] {A : Matrix Z (U × V) ℝ}
  {u : U → ℝ} {v : V → ℝ} {C D K R a p b ε M : ℝ} {L : ℕ}

variable {μ : Law X} {u₀ : X → U → ℝ} {v₀ : X → V → ℝ}

lemma average_exception (μ : Law X) (P : X → Prop) (f g : X → ℝ)
    (h : ∀ x, 0 < μ x → ¬P x → f x ≤ g x)
    (he : ∀ x, 0 < μ x → f x ≤ g x + b) :
    μ.E f ≤ μ.E g + b * μ.prob P := by
  rw [Law.prob_E,← Law.E_mul_left,← Law.E_add]
  apply Law.E_mono
  intro x hx
  split
  · rw [mul_one]
    exact he x hx
  · rw [mul_zero,add_zero]
    exact h x hx ‹_›

lemma pulse_bound (hA : Bound A R) (hr : 0 ≤ R) (hu : vnorm u ≤ 1) (hv : vnorm v ≤ 1) :
    pulse A u v ≤ R := by
  apply (hA _).trans
  rw [vnorm_prod]
  exact mul_le_of_le_one_right hr ((mul_le_of_le_one_right (vnorm_nn _) hv).trans hu)

lemma weighted_average (hR : 0 ≤ R) (hA : Bound A R)
    (h : ∀ x, 0 < μ x → vnorm (u₀ x) ≤ 1 ∧ vnorm (v₀ x) ≤ 1)
    (he : μ.prob (fun x => ∃ v, M^2 *
      (μ.E (fun y => (pulse A (u₀ y) v)^2) + ε^2 * (v ⬝ᵥ v))
      < (pulse A (u₀ x) v)^2) ≤ b) :
    μ.E (fun x => (pulse A (u₀ x) (v₀ x))^2) ≤
      M^2 * μ.E (fun x => μ.E fun y => (pulse A (u₀ y) (v₀ x))^2) +
        (M*ε)^2 + R^2 * b := by
  rw [← Law.E_mul_left]
  conv_rhs => lhs; rhs; rw [← μ.E_const ((M*ε)^2)]
  rw [← Law.E_add]
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (sq_nonneg _)))
  refine average_exception _ _ _ _ ?_ ?_
  · intro x hx hg
    have h' := le_of_not_gt fun h' => hg ⟨v₀ x,h'⟩
    apply h'.trans
    rw [mul_add,mul_pow,← mul_assoc]
    apply add_le_add le_rfl
    exact mul_le_of_le_one_right (by positivity)
      (by simpa only [one_pow] using (vnorm_iff zero_le_one).mp (h x hx).2)
  · intro x hx
    apply le_add_of_nonneg_of_le (add_nonneg (mul_nonneg (sq_nonneg _)
      (μ.E_nonneg fun _ => sq_nonneg _)) (sq_nonneg _))
    exact pow_le_pow_left₀ (vnorm_nn _) (pulse_bound hA hR (h x hx).1 (h x hx).2) _

lemma Room.exception {B : ℝ} (h : Room K a B) (hR : 0 < R) (hε : 0 < ε)
    (hb : log (2*R/ε) ≤ B) :
    R^2 * exp (-(K^(a/2))) ≤ (ε/2)^2 := by
  have he := h.ge (show a/64 ≤ a/2 by linarith [h.pos])
  have hd : 2*log (2*R/ε) ≤ K^(a/2) := by linarith [h.four]
  rw [log_div (by positivity) hε.ne',log_mul (by norm_num) hR.ne'] at hd
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_exp,log_pow,log_div hε.ne' (by norm_num)]
  push_cast
  linarith only [hd]

end LogRank.ScaleCuts
