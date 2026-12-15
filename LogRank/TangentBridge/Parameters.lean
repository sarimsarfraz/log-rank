module

public import LogRank.TangentBalance.Spec
public import LogRank.TangentSpec
public import LogRank.ScaleBridge.Main

/-!
# A uniform choice of rectangle parameters at every rank
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentBridge
open Entropy Fractional PowersPeel ScaleBridge TangentBalance
open Finset Matrix Real ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

/-- When the rectangle threshold has exponent N, this is the saving in the
power of log rank. The two extra powers give room for rounding. -/
def saving (N : ℕ) : ℝ := 1 / ((N:ℝ)+2)

def coefficient (N : ℕ) : ℝ := 100*(11:ℝ)^N

def width (N : ℕ) (t : ℝ) : ℕ := ⌈t^saving N⌉₊ + 2

def budget (N : ℕ) (t : ℝ) : ℝ := exp (coefficient N * t^(1-saving N))

variable {t : ℝ} {N : ℕ}

lemma saving_pos (N : ℕ) : 0 < saving N := by unfold saving; positivity

lemma saving_le (N : ℕ) : saving N ≤ 1/2 :=
  one_div_le_one_div_of_le (by norm_num) (by simp)

lemma saving_lt (N : ℕ) : saving N < 1 := (saving_le _).trans_lt (by norm_num)

lemma coefficient_ge (N : ℕ) : 100 ≤ coefficient N :=
  le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))

lemma coefficient_pos (N : ℕ) : 0 < coefficient N := by linarith [coefficient_ge N]

lemma width_ge (N : ℕ) (t : ℝ) : 2 ≤ width N t := Nat.le_add_left _ _

lemma half_pow (ht : 1/2 ≤ t) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    1/2 ≤ t^a := by
  rcases le_total t 1 with h|h
  · have hw := rpow_le_rpow_of_exponent_ge (by linarith : 0 < t) h ha'
    rw [rpow_one] at hw
    exact ht.trans hw
  exact le_trans (by norm_num) (one_le_rpow h ha)

lemma first_half (N : ℕ) (ht : 1/2 ≤ t) : 1/2 ≤ t^saving N :=
  half_pow ht (saving_pos _).le (saving_lt _).le

lemma second_half (N : ℕ) (ht : 1/2 ≤ t) : 1/2 ≤ t^(1-saving N) :=
  half_pow ht (sub_nonneg.mpr (saving_lt _).le) (sub_le_self _ (saving_pos _).le)

lemma split_power (N : ℕ) (ht : 1/2 ≤ t) :
    t^saving N * t^(1-saving N) = t := by
  rw [← rpow_add (by linarith : 0 < t),add_sub_cancel,rpow_one]

lemma square_power (N : ℕ) (ht : 1/2 ≤ t) : t ≤ 2*(t^(1-saving N))^2 := by
  have h : t^saving N ≤ 2*t^(1-saving N) := by
    rcases le_total t 1 with h|h
    · exact (rpow_le_one (by linarith : 0 ≤ t) h (saving_pos N).le).trans
        (by linarith [second_half N ht])
    exact (rpow_le_rpow_of_exponent_le h
      (by linarith [saving_le N] : saving N ≤ 1-saving N)).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))
  exact (split_power N ht).symm.trans_le
    ((mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring))

lemma budget_large (N : ℕ) (ht : 1/2 ≤ t) : 17 ≤ budget N t ∧ 2+t ≤ budget N t := by
  let v := t^(1-saving N)
  have hw : 1/2 ≤ v := second_half N ht
  have he : 1+50*v ≤ exp (coefficient N * v/2) := by
    refine le_trans ?_ (add_one_le_exp _)
    linarith only [mul_le_mul_of_nonneg_right (coefficient_ge N)
      (by linarith : 0 ≤ v)]
  have hh := pow_le_pow_left₀ (by linarith : 0 ≤ 1+50*v) he 2
  rw [sq (exp _),← exp_add,add_halves] at hh
  have hh' : t ≤ 2*v^2 := square_power N ht
  change 17 ≤ exp (coefficient N*v) ∧ 2+t ≤ exp (coefficient N*v)
  constructor <;> nlinarith only [hw,hh,hh',sq_nonneg v]

lemma exponent_identity (N : ℕ) : saving N * ((N:ℝ)+1) = 1 - saving N := by
  unfold saving
  field_simp
  ring

lemma degree_budget (N : ℕ) (ht : 1/2 ≤ t) :
    (2+(width N t:ℝ))^N ≤ log (budget N t) := by
  have hp : 0 < t := by linarith
  have hs := first_half N ht
  have hf : 2+(width N t:ℝ) ≤ 11*t^saving N := by
    unfold width
    push_cast
    linarith only [hs,Nat.ceil_lt_add_one (by positivity : 0 ≤ t^saving N)]
  have hm : t^(1-saving N) = (t^saving N)^N * t^saving N := by
    rw [← exponent_identity,rpow_mul hp.le,rpow_add (by positivity),rpow_natCast,rpow_one]
  rw [budget,log_exp,coefficient,hm]
  refine (pow_le_pow_left₀ (by positivity) hf N).trans ?_
  rw [mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ (11:ℝ)^N * (t^saving N)^N),
    show 0 ≤ (11:ℝ)^N * (t^saving N)^N by positivity]

lemma dimension (N : ℕ) (ht : 1/2 ≤ t) : exp t ≤ budget N t ^ width N t := by
  have hp : 0 < t := by linarith
  have hd : t^saving N ≤ (width N t:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  rw [budget,← exp_nat_mul,exp_le_exp]
  exact (split_power N ht).symm.trans_le (mul_le_mul hd
    (le_mul_of_one_le_left (by positivity) (by linarith [coefficient_ge N]))
    (by positivity) (by positivity))

end LogRank.TangentBridge
