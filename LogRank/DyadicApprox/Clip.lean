module
public import LogRank.DyadicCND.Main

/-!
# Removing the positive Walsh coefficients of the dyadic price

The pairwise loss only sees coefficients on cuts containing both endpoints.
-/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

/-- Positive Walsh mass away from the trivial character. -/
def priceMass (d : G → ℝ) : ℝ :=
  ∑ q : AddChar G ℂ, if q = 0 then 0 else max (Cross.coeff d q) 0

namespace Clip

def positive (d : G → ℝ) (q : AddChar G ℂ) :=
  if q = 0 then 0 else max (Cross.coeff d q) 0

def excess (d : G → ℝ) (a : G) := ∑ q, positive d q * (1 - Cross.bit q a)

def corrected (d : G → ℝ) (a : G) := d a + excess d a

def hit (q : AddChar G ℂ) (a : G) : ℝ := if Cross.bit q a = -1 then 1 else 0

def active (d : G → ℝ) (a b : G) :=
  ∑ q, positive d q * hit q a * hit q b

def loss (d : G → ℝ) (a b : G) := 1 - exp (-4 * active d a b)

lemma positive_nn (d : G → ℝ) (q : AddChar G ℂ) : 0 ≤ positive d q := by
  unfold positive
  split
  · exact le_rfl
  · exact le_max_right _ _

omit [Fintype G] in
lemma hit_nn (q : AddChar G ℂ) (a : G) : 0 ≤ hit q a := by
  unfold hit; split <;> norm_num

lemma active_nn (d : G → ℝ) (a b : G) : 0 ≤ active d a b :=
  sum_nonneg fun q _ => mul_nonneg (mul_nonneg (positive_nn d q) (hit_nn q a)) (hit_nn q b)

lemma active_le (d : G → ℝ) (a b : G) : active d a b ≤ priceMass d := by
  refine sum_le_sum fun q _ => ?_
  change positive d q * hit q a * hit q b ≤ positive d q
  have h := positive_nn d q
  unfold hit
  split <;> split <;> simp [h]

lemma loss_nn (d : G → ℝ) (a b : G) : 0 ≤ loss d a b :=
  sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith [active_nn d a b]))

lemma loss_le (d : G → ℝ) (a b : G) : loss d a b ≤ 1 :=
  sub_le_self _ (exp_pos _).le

lemma loss_le_active (d : G → ℝ) (a b : G) : loss d a b ≤ 4 * active d a b := by
  unfold loss
  linarith only [add_one_le_exp (-4 * active d a b)]

lemma loss_le_mass (d : G → ℝ) (a b : G) : loss d a b ≤ 4 * priceMass d :=
  (loss_le_active d a b).trans (mul_le_mul_of_nonneg_left (active_le d a b) (by norm_num))

lemma cut {d : G → ℝ} (hg : ∀ a : G, a+a = 0) (h₀ : d 0 = 0) : CutPrice (corrected d) := by
  let c (q : AddChar G ℂ) := if q = 0 then 0 else positive d q - Cross.coeff d q
  refine ⟨AddChar G ℂ, inferInstance, c, Cross.bit, ?_, Cross.bit_sign hg, Cross.bit_add hg, ?_⟩
  · intro q
    unfold c positive
    by_cases hq : q = 0
    · simp [hq]
    · simp [hq]
  intro a
  have he (q : AddChar G ℂ) :
      c q * (1-Cross.bit q a) =
        (Cross.coeff d q * Cross.bit q a - Cross.coeff d q * Cross.bit q 0) +
        positive d q * (1-Cross.bit q a) := by
    by_cases h : q = 0
    · simp [h]
    · simp only [c, ite_eq_right h, Cross.bit_zero]
      ring
  simp_rw [he]
  rw [sum_add_distrib, sum_sub_distrib, Cross.inversion hg, Cross.inversion hg, h₀, sub_zero]
  rfl

lemma excess_add (hg : ∀ a : G, a+a = 0) (d : G → ℝ) (a b : G) :
    excess d (a+b) - excess d a - excess d b = -4 * active d a b := by
  simp only [excess, active, ← sum_sub_distrib, mul_sum, Cross.bit_add hg]
  refine sum_congr rfl fun q _ => ?_
  rcases Cross.bit_sign hg q a with ha|ha <;> rcases Cross.bit_sign hg q b with hb|hb <;>
    norm_num [hit, ha, hb]; ring

end Clip

lemma priceMass_nonneg (d : G → ℝ) : 0 ≤ priceMass d :=
  sum_nonneg fun q _ => Clip.positive_nn d q

/-- Mean square effect of deleting the positive Walsh coefficients. -/
def priceLoss (d : G → ℝ) (μ : Law G) : ℝ :=
  μ.E fun b => μ.E fun a => Clip.loss d a b ^ 2

/-- Positive Walsh mass weighted by the squared chance of crossing each cut. -/
def activeMass (d : G → ℝ) (μ : Law G) : ℝ :=
  ∑ q, Clip.positive d q * (μ.E (Clip.hit q))^2

lemma activeMass_eq (d : G → ℝ) (μ : Law G) :
    activeMass d μ = μ.E fun b => μ.E fun a => Clip.active d a b := by
  unfold activeMass Clip.active
  simp only [E, sq, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun q _ => by ring

lemma priceLoss_le_active (d : G → ℝ) (μ : Law G) :
    priceLoss d μ ≤ 4 * activeMass d μ := by
  rw [priceLoss, activeMass_eq, ← E_mul_left]
  refine μ.E_mono fun b _ => ?_
  rw [← E_mul_left]
  refine μ.E_mono fun a _ => ?_
  rw [sq]
  exact (mul_le_of_le_one_left (Clip.loss_nn d a b) (Clip.loss_le d a b)).trans
    (Clip.loss_le_active d a b)

lemma priceLoss_le_mass (d : G → ℝ) (μ : Law G) :
    √(priceLoss d μ) ≤ 4 * priceMass d := by
  have hn := priceMass_nonneg d
  refine sqrt_le_iff.mpr ⟨by positivity, μ.E_le_of_forall_le fun b _ =>
    μ.E_le_of_forall_le fun a _ => ?_⟩
  exact pow_le_pow_left₀ (Clip.loss_nn d _ _) (Clip.loss_le_mass d a b) _

end LogRank.Dyadic
