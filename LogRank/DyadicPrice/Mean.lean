module
public import LogRank.DyadicPrice.Telescope

/-! Comparing mean single-scale and dyadic prices to the entropy of a signal. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Park

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {w : Law G} {N : ℕ}

lemma D_mean (X Y : Law G) :
    X.E (D Y) = (X ⊛ Y).H - Y.H + (X ⊛ Y).KL Y := by
  have h : X.E (D Y) =
      X.E (fun a => Y.E (fun x => log (Y x) - log (Y (a+x)))) := by
    refine X.E_congr fun a _ => ?_
    rw [D_eq]
    exact Y.E_congr fun x _ => by rw [add_comm]
  rw [h,KL,E_sub,E_log,E_conv X Y (fun z => log (Y z))]
  simp only [E_sub,E_log,E_const]
  ring

lemma D_lower (X : Law G) (hw : ∀ x, 0 < w x) :
    X.H - w.H ≤ X.E (D w) := by
  have h := KL_nonneg (show (X ⊛ w).AC w from fun x _ => hw x)
  have ht := H_conv_ge w X
  rw [conv_comm] at ht
  rw [D_mean]
  linarith only [h,ht]

lemma E_price (X w : Law G) (N : ℕ) :
    X.E (price w N) = (∑ i ∈ range N, X.E (D (w.walk (2^i)))) / (N:ℝ) := by
  unfold price
  simp only [div_eq_mul_inv,E_mul_right,E_sum_finset]

lemma time_mono {i : ℕ} (h : i < N) : 2^i ≤ topTime N :=
  Nat.pow_le_pow_right (by decide) (show i ≤ N-1 by omega)

lemma price_lower (X : Law G) (hw : ∀ x, 0 < w x) (hn : 1 ≤ N) :
    X.H - (w.walk (topTime N)).H ≤ X.E (price w N) := by
  have ht : 0 < (N:ℝ) := by exact_mod_cast hn
  rw [E_price,le_div_iff₀ ht,mul_comm]
  calc
    _ = ∑ _i ∈ range N, (X.H - (w.walk (topTime N)).H) := by
      rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      have hh := (factor_estimates w (time_mono (mem_range.mp hi)) ⊥).1
      exact (sub_le_sub_left hh _).trans (D_lower X (dyadic_pos hw i))

theorem pair_lower (X : Law G) (hw : ∀ x, 0 < w x) (hn : 1 ≤ N) (h : G) :
    2*X.H - 2*(w.walk (topTime N)).H ≤ X.E (fun a => price w N a + price w N (h-a)) := by
  have h₁ := price_lower X hw hn
  have h₂ := price_lower (X.push (fun a => h-a)) hw hn
  rw [E_push,H_of_inj X (show Function.Injective (fun a => h-a) from
    sub_right_injective)] at h₂
  rw [E_add]
  linarith only [h₁,h₂]

end LogRank.Dyadic
