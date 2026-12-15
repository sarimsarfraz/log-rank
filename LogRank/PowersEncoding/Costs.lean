module
public import LogRank.PowersEncoding.Spec
public import LogRank.PowersEncoding.Ranks
public import LogRank.Powers

/-!
# Absorbing a factor of two in the ordinary and tensor ranks
-/

@[expose] public section
noncomputable section
namespace LogRank.PowersEncoding
open PowersRank Powers Fractional Matrix Real Finset
open scoped Classical Matrix

variable {X Y : Type} [Fintype X] [Fintype Y] {g : Bool → ℝ}
  {C : ℝ} {m b R s t : ℕ}

lemma short (hg : Function.Injective g) (f : X → Y → Bool)
    (hs : (canonical f g).rank < 2) {A : ℝ} (ha : 2 ≤ A) :
    ∃ n : ℕ, Protocol f n ∧ (n:ℝ) ≤ A := by
  have h := PowersPeel.direct g hg f univ univ
  rw [PowersPeel.rk,rankOn_univ] at h
  obtain ⟨F,hF,he⟩ := h
  have hh : F = f := funext fun x => funext fun y => he x (mem_univ _) y (mem_univ _)
  refine ⟨_,hh ▸ hF,le_trans ?_ ha⟩
  exact_mod_cast Nat.succ_le_of_lt hs

lemma height_twice (hs : 2 ≤ s) (hh : s ≤ 2*R) :
    height s ≤ 2*height R := by
  have hr : 1 ≤ R := by omega
  have hp : 0 < (R:ℝ) := Nat.cast_pos.mpr hr
  refine (height_mono (by omega : 1 ≤ s) hh).trans ?_
  rw [height,Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
  have he : log 2 ≤ height R := log_le_log (by norm_num) (by
    have h : (1:ℝ) ≤ R := Nat.one_le_cast.mpr hr
    linarith)
  change log 2 + height R ≤ 2*height R
  linarith only [he]

lemma sqrt_twice {u v : ℝ} (hv : 0 ≤ v) (h : u ≤ 2*v) : √u ≤ 2*√v := by
  rw [← sqrt_sq (by norm_num : (0:ℝ) ≤ 2),← sqrt_mul (by norm_num)]
  exact sqrt_le_sqrt (by linarith only [h,hv])

lemma root_twice (hm : 1 ≤ m) (ht : t ≤ 2*b) : rootCost m t ≤ 2*rootCost m b := by
  have hm₁ : (1:ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hq : 1/(3*(m:ℝ)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 3*m)]
    linarith
  unfold rootCost
  refine (rpow_le_rpow (Nat.cast_nonneg t) (Nat.cast_le.mpr ht) (by positivity)).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_rpow (by norm_num) (Nat.cast_nonneg b)]
  exact mul_le_mul_of_nonneg_right (le_trans (rpow_le_rpow_of_exponent_le (by norm_num) hq)
    (rpow_one 2).le) (by positivity)

lemma principal_twice (hc : 1 ≤ C) (hm : 1 ≤ m) (hr : 2 ≤ R) (hs : 2 ≤ s)
    (hh : s ≤ 2*R) (ht : t ≤ 2*b) :
    principal C m t s ≤ 256*principal (256*C) m b R := by
  have hm₁ : (1:ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hp := height_one hs
  have hq := height_one hr
  have hx := root_twice hm ht
  have ht' : 0 ≤ rootCost m t := by unfold rootCost; positivity
  unfold principal
  calc
    _ ≤ (2*(m:ℝ))^(256*C) * (2*rootCost m b) * (2*height R)^7 := by
      refine mul_le_mul (mul_le_mul ?_ hx ht' (by positivity))
        (pow_le_pow_left₀ (by linarith) (height_twice hs hh) _) (by positivity) ?_
      · exact rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      unfold rootCost
      positivity
    _ = _ := by ring

lemma compare_cost (hc : 1 ≤ C) (hm : 1 ≤ m) (hr : 2 ≤ R) (hs : 2 ≤ s)
    (hh : s ≤ 2*R) (ht : t ≤ 2*b) :
    C * (principal C m t s + exp (C*complexity m s)) ≤
      256*C * (principal (256*C) m b R + exp (256*C*complexity m R)) := by
  have hv : 0 ≤ height m := by linarith only [height_half hm]
  have hu : 0 ≤ height R := by linarith only [height_one hr]
  have hs' : complexity m s ≤ 2*complexity m R := by
    apply sqrt_twice (mul_nonneg hu hv)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (height_twice hs hh) hv
  have he : exp (C*complexity m s) ≤ exp (256*C*complexity m R) := by
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hs' (zero_le_one.trans hc),
      mul_nonneg (zero_le_one.trans hc) (complexity_pos m R)]
  rw [mul_add,mul_add (256*C)]
  refine add_le_add ?_ (mul_le_mul (by linarith) he (exp_pos _).le (by positivity))
  rw [mul_assoc 256 C,mul_left_comm 256 C]
  exact mul_le_mul_of_nonneg_left (principal_twice hc hm hr hs hh ht) (zero_le_one.trans hc)

theorem power_bound (h : Powers.PowerBound) : PowerBound := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨256*C,by linarith,?_⟩
  intro X Y _ _ g hg f m M R b hr hm
  let N := canonical f (simple g)
  have hi := simple_inj hg
  change ∃ n : ℕ, Protocol f n ∧ (n:ℝ) ≤
    256*C * (principal (256*C) m b R + exp (256*C*complexity m R))
  by_cases hs : 2 ≤ N.rank
  · obtain ⟨n,hn,hcost⟩ := h _ hi (simple_values g) f m hs hm
    obtain ⟨hh,_,ht,_⟩ := compare_simple f hg m
    exact ⟨n,hn,hcost.trans (compare_cost hC hm hr hs hh ht)⟩
  apply short hi f (lt_of_not_ge hs)
  have hp : 0 ≤ principal (256*C) m b R := by
    have := height_one hr
    unfold principal rootCost
    positivity
  have he : 1 ≤ exp (256*C*complexity m R) :=
    one_le_exp (mul_nonneg (by positivity) (complexity_pos _ _))
  exact (show (2:ℝ) ≤ 256*C by linarith).trans (le_mul_of_one_le_right
    (by positivity) (he.trans (le_add_of_nonneg_left hp)))

/-- Absorb a fixed-degree remainder at the same exponent as the
ternary estimate, using the original lower bound R ≤ degree M m. -/
theorem fixed_power_bound (h : PowerBound) : FixedPowerBound := by
  obtain ⟨C,hC,h⟩ := h
  have hh : C ≤ 2*C^2 := by nlinarith only [hC]
  refine ⟨2*C^2+4*C,by linarith only [hh,hC],?_⟩
  intro X Y _ _ g hi f m M R b hr hm
  obtain ⟨n,hn,hcost⟩ := h g hi f m hr hm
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

end LogRank.PowersEncoding
