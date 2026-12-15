module
public import LogRank.MonoidHeat.Test
public import LogRank.MonoidHeat.Insertion
public import LogRank.Heat.Lower

/-!
# A common reference for the letter and the visible sum

Only two lengths are needed. Use the equally weighted mixture of the
input law and the law of the sum of exactly the visible number of
letters. Regularity on the retained event alone controls both atoms,
including an empty visible tuple.
-/

@[expose] public section
noncomputable section
namespace LogRank.MonoidHeat
open Entropy Finset Real
open Heat (WeakScale regular)
open scoped Classical

variable {M I : Type} [Fintype M] [AddCommMonoid M]
  (η : Law M) {K d : ℝ} {n : ℕ}

def reference (m : ℕ) : Law M where
  mass x := (η x + walk η m x)/2
  nn x := div_nonneg (add_nonneg (η.nn _) ((walk η m).nn _)) (by norm_num)
  total := by rw [← sum_div, sum_add_distrib, Law.total, Law.total]; norm_num

def cap (K d : ℝ) (n : ℕ) := 4*n*d*log K

lemma half_exp {v : ℝ} (hv : 1 ≤ v) : exp (-(3*v)) ≤ exp (-(2*v)) / 2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  have h : 2 ≤ exp v := by linarith only [add_one_le_exp v, hv]
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

lemma price_one (h : WeakScale K d n) {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ (m:ℝ)*d*log K :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hm) h.degree)
    (by linarith only [h.large])

lemma price_mono (h : WeakScale K d n) {a b : ℕ} (hab : a ≤ b) :
    (a:ℝ)*d*log K ≤ (b:ℝ)*d*log K :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab)
    h.d_pos.le) h.log_pos.le

lemma letter_lower (h : WeakScale K d n) (m : ℕ) {a : M} (ha : regular η K d a) :
    exp (-(3*d*log K)) ≤ reference η m a := by
  have hu : 1 ≤ d*log K := by simpa using price_one h (m := 1) le_rfl
  unfold regular at ha
  rw [rpow_def_of_pos h.K_pos,show log K * (-2*d) = -(2*(d*log K)) by ring] at ha
  rw [mul_assoc]
  exact (half_exp hu).trans (div_le_div_of_nonneg_right
    (ha.trans (le_add_of_nonneg_right ((walk η m).nn _))) zero_le_two)

lemma sum_lower (h : WeakScale K d n) (x : I → M) (J : Finset I)
    (hx : ∀ i, regular η K d (x i)) :
    exp (-(3*(max 1 J.card:ℕ)*d*log K)) ≤ reference η J.card (∑ i ∈ J, x i) := by
  let m := max 1 J.card
  let y : J → M := fun i => x i
  have he : (η.samples J) y ≤ walk η J.card (∑ i ∈ J, x i) := by
    have ht := (η.samples J).le_push (fun z : J → M => ∑ i, z i) y
    rw [push_samples_sum,Fintype.card_coe,sum_coe_sort] at ht
    exact ht
  have hp : (K ^ (-2*d)) ^ J.card ≤ (η.samples J) y := by
    rw [Law.samples_apply]
    have hk := h.K_pos
    simpa using (prod_le_prod₀ (s := (univ : Finset J))
      (f := fun _ => K ^ (-2*d)) (g := fun i => η (y i))
      (fun _ _ => by positivity) (fun i _ => hx i))
  rw [rpow_def_of_pos h.K_pos,← exp_nat_mul] at hp
  have hi : exp (-(2*((m:ℝ)*d*log K))) ≤ (η.samples J) y := by
    refine (exp_le_exp.mpr ?_).trans hp
    linarith only [price_mono h (show J.card ≤ m from le_max_right _ _)]
  have hg := (half_exp (price_one h (show 1 ≤ m from le_max_left _ _))).trans
    (div_le_div_of_nonneg_right (hi.trans he) zero_le_two)
  rw [show 3 * (↑(max 1 J.card):ℝ) * d * log K = 3*((m:ℝ)*d*log K) by unfold m; ring]
  exact hg.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left (η.nn _)) zero_le_two)


lemma cap_one (h : WeakScale K d n) : 1 ≤ cap K d n := by
  unfold cap
  linarith only [price_one h h.count]

omit [AddCommMonoid M] in
lemma fits_cap (h : WeakScale K d n) {ν : Law M} {m : ℕ} (hm : m ≤ n) {a : M}
    (ha : exp (-(3*m*d*log K)) ≤ ν a) : Fits ν (cap K d n) a := by
  refine (exp_le_exp.mpr ?_).trans ha
  unfold cap
  linarith only [price_mono h hm, price_one h h.count]

lemma charge_cap (h : WeakScale K d n) : 2 * n * charge K (cap K d n) ≤ 1 := by
  have hk := h.K_pos
  have hd := h.d_pos
  have hl := h.log_pos
  have hh : 16 * (n:ℝ)^2 * d ≤ K ^ (1/20:ℝ) := by
    linarith only [h.small,mul_nonneg (sq_nonneg (n:ℝ)) hd.le]
  have hx : log K ≤ K ^ (1/10:ℝ) := by
    linarith only [Heat.Kernel.log_small h.one h.large,hl]
  calc
    _ = K ^ (3/100:ℝ) * (16*n^2*d*log K) / K ^ (1/2:ℝ) := by
      unfold charge cap
      rw [show (3/100:ℝ) = 1/100+1/50 by norm_num,rpow_add hk]
      ring
    _ ≤ K ^ (3/100:ℝ) * (K ^ (1/20:ℝ)*K ^ (1/10:ℝ)) / K ^ (1/2:ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul hh hx hl.le (by positivity)) (by positivity))
        (by positivity)
    _ ≤ 1 := by
      rw [div_le_one (by positivity),← rpow_add hk,← rpow_add hk]
      exact rpow_le_rpow_of_exponent_le h.one (by norm_num)

end LogRank.MonoidHeat
