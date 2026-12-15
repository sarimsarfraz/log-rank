module
public import LogRank.PowersEncoding.Costs

/-!
# Simultaneous transfer of the hereditary assumptions

Increasing the rank threshold pays for a constant multiplicative
loss in a power-saving hypothesis. In the small-density hypothesis
we instead decrease the density by a factor depending only on m.
-/

@[expose] public section
noncomputable section
namespace LogRank.PowersEncoding
open PowersRank Powers Fractional Matrix Real Finset
open scoped Classical Matrix

variable {X Y : Type} {g : Bool → ℝ} {f : X → Y → Bool}
  {m n s t : ℕ} {α ε η : ℝ}

lemma transfer (hg : Function.Injective g) {b b' : ℕ → ℝ} {n' : ℕ}
    (hh : Hereditary (canonical f g) m n b)
    (h : ∀ s t : ℕ, n' ≤ t → t ≤ 2*s → s ≤ 2*t → n ≤ s ∧ 2*b s ≤ b' t) :
    Hereditary (canonical f (simple g)) m n' b' := by
  intro S T t ht
  obtain ⟨hts,hst,hd,_⟩ := compare_blocks f hg m S T
  obtain ⟨hs,hb⟩ := h _ t ht hts hst
  refine (Nat.cast_le.mpr hd).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left (hh S T hs) zero_le_two).trans hb

lemma exponent_budget (hm : 2 ≤ m) (hη : 0 < η) (hη' : η ≤ 1/2)
    (he : 2*η ≤ ε) (hs : 1 ≤ s) (ht : 1 ≤ t) (hst : s ≤ 2*t)
    (hb : ((2:ℝ)^(m+1))^(1/η) ≤ t) :
    2 * (s:ℝ)^((m:ℝ)-ε) ≤ (t:ℝ)^((m:ℝ)-η) := by
  have hs₁ : 1 ≤ (s:ℝ) := Nat.one_le_cast.mpr hs
  have ht₁ : 1 ≤ (t:ℝ) := Nat.one_le_cast.mpr ht
  have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have h₁ : (2:ℝ)^(m+1) ≤ (t:ℝ)^η := by
    have hh := rpow_le_rpow (by positivity) hb hη.le
    rwa [← rpow_mul (by positivity),one_div,inv_mul_cancel₀ hη.ne',rpow_one] at hh
  have h₂ : (s:ℝ)^((m:ℝ)-ε) ≤ (2*(t:ℝ))^((m:ℝ)-2*η) := by
    refine (rpow_le_rpow_of_exponent_le hs₁ (show (m:ℝ)-ε ≤ (m:ℝ)-2*η by linarith)).trans ?_
    exact rpow_le_rpow (by positivity) (by exact_mod_cast hst) (by linarith)
  have h₃ : (2:ℝ)^((m:ℝ)-2*η) ≤ 2^m := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [mul_rpow (by norm_num) (by positivity)] at h₂
  rw [pow_succ'] at h₁
  refine (mul_le_mul_of_nonneg_left h₂ zero_le_two).trans ?_
  rw [← mul_assoc,show (m:ℝ)-η = η + ((m:ℝ)-2*η) by ring,rpow_add (by positivity)]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h₃ zero_le_two).trans h₁)
    (by positivity)

theorem hereditary_power (h : Powers.HereditaryPower) : HereditaryPower := by
  intro m hm ε he n
  let η := min (ε/2) (1/2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη' : η ≤ 1/2 := min_le_right _ _
  have hε : 2*η ≤ ε := by linarith only [show η ≤ ε/2 from min_le_left _ _]
  let z := ((2:ℝ)^(m+1))^(1/η)
  let n' := 2*n + 2 + ⌈z⌉₊
  obtain ⟨C,hC,h⟩ := h m hm η hη n'
  refine ⟨2*C+2,by positivity,?_⟩
  intro X Y _ _ g hg f M R hr hh
  let N := canonical f (simple g)
  have hi := simple_inj hg
  by_cases hr' : 2 ≤ R
  case neg =>
    apply short hg f (lt_of_not_ge hr')
    refine le_trans ?_ (add_one_le_exp _)
    have hh : 1/2 ≤ log (2*(R:ℝ)) := by
      rw [show R = 1 by omega,Nat.cast_one,mul_one]
      have h₁ := log_le_sub_one_of_pos (show (0:ℝ) < 1/2 by norm_num)
      rw [one_div,log_inv] at h₁
      linarith only [h₁]
    have hb : 1/2 ≤ √(log (2*(R:ℝ))) :=
      (le_sqrt (by norm_num) (by linarith only [hh])).mpr (by linarith only [hh])
    linarith only [hb,mul_nonneg hC.le (sqrt_nonneg (log (2*(R:ℝ))))]
  have hv := height_one hr'
  have hw : 1 ≤ √(height R) := one_le_sqrt.mpr hv
  by_cases ht : 2 ≤ N.rank
  · have h' : Hereditary N m n' (fun s => (s:ℝ)^((m:ℝ)-η)) := by
      apply transfer hg hh
      intro s t ht' hts hst
      unfold n' at ht'
      exact ⟨by omega,exponent_budget hm hη hη' hε (by omega) (by omega) hst
        ((Nat.le_ceil z).trans (Nat.cast_le.mpr (by omega)))⟩
    obtain ⟨k,hk,hcost⟩ := h _ hi (simple_values g) f ht h'
    have hb := sqrt_twice (zero_le_one.trans hv) (height_twice ht (compare_simple f hg m).1)
    refine ⟨k,hk,hcost.trans (exp_le_exp.mpr ?_)⟩
    change C * √(height N.rank) ≤ (2*C+2)*√(height R)
    linarith only [mul_le_mul_of_nonneg_left hb hC.le,hw]
  refine short hi f (lt_of_not_ge ht) ((show (2:ℝ) ≤ _ from ?_).trans (add_one_le_exp _))
  change 2 ≤ (2*C+2)*√(height R) + 1
  linarith only [hw,mul_nonneg hC.le (sqrt_nonneg (height R))]

theorem hereditary_subpower (h : Powers.HereditarySubpower) : HereditarySubpower := by
  intro m hm α hα
  obtain ⟨δ,hδ,h⟩ := h m hm α hα
  refine ⟨δ / (2*2^m),by positivity,fun n => ?_⟩
  obtain ⟨C,hC,h⟩ := h (2*n)
  refine ⟨C * 2^α + 2,by positivity,?_⟩
  intro X Y _ _ g hg f M R hr hh
  let N := canonical f (simple g)
  have hi := simple_inj hg
  by_cases ht : 2 ≤ N.rank
  · have h' : Hereditary N m (2*n) (fun s => δ*(s:ℝ)^m) := by
      apply transfer hg hh
      intro s t ht' hts hst
      refine ⟨by omega,?_⟩
      have hst' : (s:ℝ) ≤ 2*t := by exact_mod_cast hst
      calc
        _ ≤ 2 * (δ / (2*2^m) * (2*(t:ℝ))^m) := by gcongr
        _ = _ := by rw [mul_pow]; field_simp
    obtain ⟨k,hk,hcost⟩ := h _ hi (simple_values g) f ht h'
    have hN : (N.rank:ℝ) ≤ 2*R := by exact_mod_cast (compare_simple f hg m).1
    refine ⟨k,hk,hcost.trans ?_⟩
    refine (mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _) hN hα.le) hC.le).trans ?_
    rw [mul_rpow (by norm_num) (Nat.cast_nonneg R),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_two) (by positivity)
  apply short hi f (lt_of_not_ge ht)
  exact le_mul_of_one_le_right (show (0:ℝ) ≤ 2 by norm_num)
    (one_le_rpow (Nat.one_le_cast.mpr (by omega : 1 ≤ R)) hα.le) |>.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))

end LogRank.PowersEncoding
