module

public import LogRank.TangentBalance.Relative

/-!
# Choosing the law and the relative comparison scale
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentBalance
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra ScaleTransfer TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open ScaleModel (Op)
variable {Y V : Type} [Fintype Y] [Fintype V]
  {p μ : Law Y} {s : Y → V → ℝ}
  {K C η A B : ℝ} {D L : ℕ}

lemma cubic_budget (hb : 4 ≤ B) (ha : 0 ≤ A) (hab : A ≤ 10*B)
    (hL : B^(3*L) ≤ log K) : A^L ≤ log K := by
  rw [pow_mul] at hL
  refine (pow_le_pow_left₀ ha (hab.trans ?_) L).trans hL
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)

lemma regularize (h : Regularization L) (hk : 2 ≤ K) (hd : 2 ≤ D)
    (hL : (2+(D:ℝ))^(3*L) ≤ log K) (hv : (Fintype.card V : ℝ) ≤ K^D)
    (p : Law Y) (hs : ∀ y, vnorm (s y) ≤ 2) :
    ∃ μ : Law Y, Change p μ (K^(1/4:ℝ)) ∧ Scalar μ K (1/8) (halved s) := by
  have hd' : (2:ℝ) ≤ D := by exact_mod_cast hd
  have hL' : (2 + log (2 + (Fintype.card Unit : ℝ)) + log (2*D) +
      1/(1/4-1/8))^L ≤ log K := by
    norm_num
    refine cubic_budget (by linarith : 4 ≤ 2+(D:ℝ)) ?_ ?_ hL
    · linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 3),
        log_nonneg (by linarith : (1:ℝ) ≤ 2*D)]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),
      log_le_sub_one_of_pos (by linarith : (0:ℝ) < 2*D)]
  have hv' : (Fintype.card V : ℝ) ≤ K^(D:ℝ) := by rwa [Real.rpow_natCast]
  obtain ⟨μ,hμ,hs',_⟩ := h (V := fun _ : Unit => V) hk (by linarith : (1:ℝ) ≤ D)
    (by norm_num : (0:ℝ) < 1/8) (by norm_num : (1:ℝ)/8 < 1/4) (by norm_num) hL'
    (fun _ => hv') p (fun _ => halved s) (fun _ y _ => (halved_bound hs y).trans (by norm_num))
  exact ⟨μ,hμ,hs' ()⟩

lemma comparison_budget (hd : 2 ≤ D) (hη : 0 < η) (hη' : η ≤ 1)
    (hL : (2+(D:ℝ)+log (2/η))^(3*L) ≤ log K) :
    (2+2*(D:ℝ)+1/(1/8)+log (2*4/(η/4)))^L ≤ log K := by
  have hd' : (2:ℝ) ≤ D := by exact_mod_cast hd
  have ht := log_nonneg ((le_div_iff₀ hη).mpr (by linarith) : 1 ≤ 2/η)
  rw [show 2*4/(η/4) = 16*(2/η) by ring,log_mul (by norm_num) (by positivity)]
  refine cubic_budget (by linarith) ?_ ?_ hL
  · linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 16)]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]

lemma comparison_factor (hC : 1 ≤ C) (D : ℕ) :
    (ScaleCuts.multiplier C (2*D) (1/8))^2 ≤ exp (32*C*((D:ℝ)+1)) := by
  rw [ScaleCuts.multiplier,← exp_nat_mul,exp_le_exp]
  push_cast
  linarith

/-- Both copies are halved only while applying the pencil inequality. The
coefficient after returning to the original scale does not depend on η. -/
theorem comparison (h : ScaleCuts.Relative C L) (hC : 1 ≤ C)
    (hk : 2 ≤ K) (hd : 2 ≤ D) (hv : (Fintype.card V : ℝ) ≤ K^D)
    (hs : ∀ y, vnorm (s y) ≤ 2) (hr : Scalar μ K (1/8) (halved s))
    (hη : 0 < η) (hη' : η ≤ 1) (hL : (2+(D:ℝ)+log (2/η))^(3*L) ≤ log K) :
    Relative μ s (exp (32*C*((D:ℝ)+1))) η := by
  have hv' : (Fintype.card V : ℝ) ≤ K^(2*(D:ℝ)) := by
    rw [← Real.rpow_natCast] at hv
    exact hv.trans (rpow_le_rpow_of_exponent_le (by linarith)
      (by linarith [Nat.cast_nonneg (α := ℝ) D]))
  have hw : (Fintype.card (V × V) : ℝ) ≤ K^(2*(D:ℝ)) := by
    rw [Fintype.card_prod,Nat.cast_mul,two_mul,rpow_add (by linarith : 0 < K),rpow_natCast]
    exact mul_self_le_mul_self (by positivity) hv
  have hd' : (2:ℝ) ≤ D := by exact_mod_cast hd
  have hc := zero_lt_one.trans_le hC
  refine relative_of_energies (one_le_exp_iff.mpr (by positivity)) hη.le ?_
  intro A hA
  have ht := h hk (by linarith : 1 ≤ 2*(D:ℝ)) (le_refl 4) (by norm_num : (0:ℝ) < 1/8)
    (by norm_num) (div_pos hη (by norm_num : (0:ℝ) < 4)) (by linarith)
    (comparison_budget hd hη hη' hL) hv' hv' hw μ (halved s) (halved s) A
    (((Op.of_small hA).mono (by norm_num)).bound)
    (fun y _ => ⟨halved_bound hs y,halved_bound hs y⟩) hr
  exact ht.trans (add_le_add_left
    (mul_le_mul_of_nonneg_right (comparison_factor hC D)
      (μ.E_nonneg fun _ => μ.E_nonneg fun _ => sq_nonneg _)) _)

end LogRank.TangentBalance
