module

public import LogRank.PowersComm.HereditaryPower

/-!
# Choosing the rank reduction parameter at both rank scales
-/

@[expose] public section
noncomputable section
namespace LogRank.Powers
open Entropy Entropy.Law PowersRank PowersPeel Fractional Matrix Finset Real
open scoped Classical Matrix

variable {X Y : Type} {g : Bool → ℝ} {f : X → Y → Bool}
  {M : Matrix X Y ℝ} {S : Finset X} {T : Finset Y}
  {m R s b : ℕ} {U V L A B C : ℝ}

def rootCost (m b : ℕ) := (b:ℝ)^(1/(3*(m:ℝ)))

def complexity (m R : ℕ) := √(height R * height m)

def threshold (m b : ℕ) := log (b:ℝ) / m + 10^9 * height m

def effort (m R b : ℕ) := exp (10^4 * complexity m R) + rootCost m b

lemma complexity_pos (m R : ℕ) : 0 ≤ complexity m R := sqrt_nonneg _

lemma root_ge (hb : 1 ≤ b) (m : ℕ) : 1 ≤ rootCost m b :=
  one_le_rpow (Nat.one_le_cast.mpr hb) (by positivity)

lemma effort_ge (hb : 1 ≤ b) (m R : ℕ) : 1 ≤ effort m R b :=
  (root_ge hb m).trans (le_add_of_nonneg_left (exp_pos _).le)

lemma high_step (hm : 2 ≤ m) (hs : 2 ≤ s) (hsR : s ≤ R)
    (hv : 10^9 * height m ≤ log (s:ℝ)) (hb : 2*log (b:ℝ) < m*log (s:ℝ)) :
    ∃ U, Admissible s m U ∧ exp U ≤ effort m R b ∧ allowance s m U < loss s b m := by
  let a := 10^4 * √(height m)
  have hx := height_one hm
  have he : 16 ≤ log (s:ℝ) := by linarith only [hx,hv]
  have hp : 0 < log (s:ℝ) := by linarith only [he]
  have ha : 0 < a := by unfold a; positivity
  have ha₂ : a^2 = 10^8 * height m := by
    rw [show a = 10^4 * √(height m) from rfl,mul_pow,sq_sqrt (by linarith only [hx])]
    ring
  have h₁ : a ≤ √(log (s:ℝ)) := (le_sqrt ha.le hp.le).mpr (by linarith only [ha₂,hv,hx])
  have h₂ : 10^8 * height m ≤ a * √(log (s:ℝ)) := by
    rw [← ha₂,sq]
    exact mul_le_mul_of_nonneg_left h₁ ha.le
  refine ⟨a*√(log (s:ℝ)),⟨rank_large hs he,by linarith only [h₂,hx],?_,hm,?_⟩,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg _)).trans_eq (mul_self_sqrt hp.le)
  · have h := log_height (show 1 ≤ m by omega)
    linarith only [h,h₂,hx]
  · refine le_trans ?_ (le_add_of_nonneg_right
      (show 0 ≤ rootCost m b by unfold rootCost; positivity))
    have hs₁ : 1 ≤ s := by omega
    have hR := (log_height hs₁).trans (height_mono hs₁ hsR)
    rw [exp_le_exp,complexity,mul_comm (height R),sqrt_mul (by linarith only [hx])]
    unfold a
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hR)
      (sqrt_nonneg _)) (by norm_num)
  rw [allowance_sqrt ha hp,ha₂,loss]
  have hx₀ : 0 < height m := by linarith only [hx]
  rw [show 10^6 * m * height m / (10^8 * height m) = (m:ℝ)/100 by field_simp; ring]
  linarith only [hb,mul_nonneg (Nat.cast_nonneg m) hp.le]

lemma low_step (hm : 2 ≤ m) (hs : 2 ≤ s) (R : ℕ) (hb : 1 ≤ b)
    (hv : 10^9 * height m ≤ log (s:ℝ)) (hlo : m*log (s:ℝ) ≤ 2*log (b:ℝ))
    (ht : threshold m b < log (s:ℝ)) :
    ∃ U, Admissible s m U ∧ exp U ≤ effort m R b ∧ allowance s m U < loss s b m := by
  have hx := height_one hm
  have he : 16 ≤ log (s:ℝ) := by linarith only [hx,hv]
  have hp : 0 < log (s:ℝ) := by linarith only [he]
  have hm₀ : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have hb₁ : (1:ℝ) ≤ b := Nat.one_le_cast.mpr hb
  have hb₀ := zero_lt_one.trans_le hb₁
  refine ⟨1/8*log (s:ℝ),⟨rank_large hs he,by linarith only [hx,hv],
    by linarith only [he],hm,?_⟩,?_,?_⟩
  · linarith only [hx,hv,log_height (show 1 ≤ m by omega)]
  · refine le_trans ?_ (le_add_of_nonneg_left (exp_pos _).le)
    rw [rootCost,rpow_def_of_pos hb₀,exp_le_exp,mul_one_div,le_div_iff₀ (by positivity)]
    linarith only [hlo,log_nonneg hb₁]
  rw [allowance_linear (by norm_num : (0:ℝ)<1/8) hp,loss]
  unfold threshold at ht
  have h := mul_lt_mul_of_pos_left ht hm₀
  rw [mul_add,mul_div_cancel₀ _ hm₀.ne'] at h
  rw [show 10^6 * m * height m / (1/8)^2 = 64000000 * m * height m by ring]
  linarith only [h,mul_nonneg hm₀.le (show 0 ≤ height m by linarith only [hx])]

theorem main_step (hm : 1 ≤ m) (hs : 2 ≤ s) (hsR : s ≤ R) (hb : R ≤ b)
    (ht : threshold m b < log (s:ℝ)) :
    ∃ U, Admissible s m U ∧ exp U ≤ effort m R b ∧ allowance s m U < loss s b m := by
  have hp : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  have he : log (s:ℝ) ≤ log (b:ℝ) := log_le_log hp (Nat.cast_le.mpr (hsR.trans hb))
  have hx := height_half hm
  have hm' : 2 ≤ m := by
    by_contra h
    have hm₁ : m = 1 := by omega
    rw [threshold,hm₁,Nat.cast_one,div_one] at ht
    rw [hm₁] at hx
    linarith only [hx,ht,he]
  have hb₁ : 1 ≤ b := by omega
  have hv : 10^9 * height m ≤ log (s:ℝ) :=
    (le_add_of_nonneg_left (div_nonneg (log_nonneg (Nat.one_le_cast.mpr hb₁))
      (Nat.cast_nonneg _))).trans ht.le
  rcases lt_or_ge (2 * log (b:ℝ)) (m * log (s:ℝ)) with h|h
  · exact high_step hm' hs hsR hv h
  exact low_step hm' hs R hb₁ hv h ht

end LogRank.Powers
