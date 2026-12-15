module

public import LogRank.PowersComm.Main

/-!
# Absorbing the square-root term at fixed tensor degree
-/

@[expose] public section
noncomputable section
namespace LogRank.Powers
open Entropy Entropy.Law PowersRank PowersPeel Fractional Matrix Finset Real
open scoped Classical Matrix

variable {X Y : Type} {g : Bool → ℝ} {f : X → Y → Bool}
  {M : Matrix X Y ℝ} {S : Finset X} {T : Finset Y}
  {m R s b : ℕ} {U V L A B C : ℝ}

lemma fixed_exponent (hm : 1 ≤ m) (hr : 2 ≤ R) (hb : R ≤ b) (C : ℝ) :
    C * complexity m R ≤ height m * (2*C^2*m) + log (b:ℝ) / (3*m) := by
  have hL := height_one hr
  have hJ := height_half hm
  have hp : 0 < height m := by linarith only [hJ]
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hr' : 0 < (R:ℝ) := Nat.cast_pos.mpr (by omega)
  have he : complexity m R ^ 2 = height R * height m :=
    sq_sqrt (mul_nonneg (by linarith only [hL]) hp.le)
  have hu : height R ≤ 2 * log (b:ℝ) :=
    (height_le_double hr).trans
      (mul_le_mul_of_nonneg_left (log_le_log hr' (Nat.cast_le.mpr hb)) zero_le_two)
  have hv := mul_le_mul_of_nonneg_right hu hp.le
  have hs := sq_nonneg (complexity m R - 3*C*m*height m)
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity : (0:ℝ)<3*m)]
  apply le_of_mul_le_mul_right _ hp
  linarith only [he,hv,hs,sq_nonneg (C*m*height m)]

lemma fixed_exp_cost (hm : 1 ≤ m) (hr : 2 ≤ R) (hb : R ≤ b) (C : ℝ) :
    exp (C * complexity m R) ≤ principal (2*C^2*m) m b R := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hb' : 0 < (b:ℝ) := Nat.cast_pos.mpr (by omega)
  have hL := height_one hr
  unfold principal
  refine le_trans ?_ (le_mul_of_one_le_right
    (by unfold rootCost; positivity) (one_le_pow₀ hL))
  rw [rpow_def_of_pos (by positivity : (0:ℝ)<2*m),rootCost,rpow_def_of_pos hb',
    ← exp_add,exp_le_exp,mul_one_div]
  exact fixed_exponent hm hr hb C

lemma fixed_price (hm : 1 ≤ m) (hc : 1 ≤ C) :
    2 * C ≤ (2*(m:ℝ))^(4*C*m) := by
  have hm' : 1 ≤ (m:ℝ) := Nat.one_le_cast.mpr hm
  have hh := mul_le_mul_of_nonneg_right (height_half hm) (show 0 ≤ (m:ℝ) by positivity)
  rw [rpow_def_of_pos (by positivity)]
  refine le_trans ?_ (add_one_le_exp _)
  change _ ≤ height m * _ + _
  have h : 1/2 ≤ height m * m := by linarith only [hh,hm']
  linarith only [mul_le_mul_of_nonneg_right h (zero_le_one.trans hc)]

theorem fixed_power_bound (h : PowerBound) : FixedPowerBound := by
  obtain ⟨C,hC,h⟩ := h
  have hh : C ≤ 2*C^2 := by nlinarith only [hC]
  refine ⟨2*C^2+4*C,by linarith only [hh,hC],?_⟩
  intro X Y _ _ g hi hg f m M R b hr hm
  obtain ⟨n,hn,hcost⟩ := h g hi hg f m hr hm
  have hb : R ≤ b := rank_le_degree M hm
  have hb₁ : 1 ≤ b := by omega
  have hm' : 1 ≤ (m:ℝ) := Nat.one_le_cast.mpr hm
  have hL := height_one hr
  have he : C ≤ 2*C^2*m := hh.trans (le_mul_of_one_le_right (by positivity) hm')
  have h₁ : principal C m b R ≤ principal (2*C^2*m) m b R := by
    unfold principal
    have h₂ := root_ge hb₁ m
    have h₃ : (1:ℝ) ≤ 2*m := by linarith only [hm']
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_le h₃ he) (zero_le_one.trans h₂)) (by positivity)
  have hp : 0 ≤ principal (2*C^2*m) m b R := by
    unfold principal rootCost
    positivity
  refine ⟨n,hn,hcost.trans ?_⟩
  change C * (principal C m b R + exp (C * complexity m R)) ≤ _
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ (fixed_exp_cost hm hr hb C))
    (zero_le_one.trans hC)).trans ?_
  rw [← two_mul,← mul_assoc,mul_comm C]
  refine (mul_le_mul_of_nonneg_right (fixed_price hm hC) hp).trans_eq ?_
  unfold principal rootCost height
  rw [add_mul,rpow_add (by positivity : (0:ℝ)<2*m)]
  ring

end LogRank.Powers
