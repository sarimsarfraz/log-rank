module
public import LogRank.TangentArity.Expand
public import LogRank.TangentArity.Bounds

/-! Comparing the costs of the low-slot and free-slot estimates. -/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


variable {I : Type} [Fintype I] {m n p A m₀ L Lr t r : ℕ} {S k q C D Z : ℝ}

def groupPrice (S : ℝ) (p m₀ A t : ℕ) :=
  2^t*(S^(20*t)/(m₀:ℝ)^(t^A) + t*(20*accuracy S p))+5*accuracy S p

lemma extra_nn (t : ℕ) : 0 ≤ extra t := by unfold extra; split <;> norm_num

namespace Budget
variable (g : Budget I m n p A m₀ S k q C D Z L Lr)
include g

lemma pair_cost {j : ℕ} (hj : j ≤ 20*p) : S^p+S^j ≤ q := by
  have hn := g.order
  refine (add_le_add (pow_le_pow_right₀ g.one (by omega : p ≤ 20*p))
    (pow_le_pow_right₀ g.one hj)).trans ?_
  rw [← two_mul]
  refine le_trans ?_ (g.power (by omega : 20*p+1 ≤ 2000*p))
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (by linarith only [g.base]) (pow_nonneg g.pos.le _)

lemma weighted_cost (_ht : t ≤ p) (r : ℕ) : Z/S^(2*t) ≤ principal S Z t r := by
  unfold principal
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans g.z)
    (one_le_pow₀ (one_le_pow₀ g.one))) (pow_nonneg g.pos.le _)

lemma mesh_price (ht : t ≤ p) (r : ℕ) : 1/q ≤ principal S Z t r / 2 := by
  have hp := g.pos
  have hq := g.room.pos
  refine le_trans ?_ (div_le_div_of_nonneg_right (g.weighted_cost ht r) (by norm_num))
  rw [div_div,div_le_div_iff₀ hq (by positivity)]
  have h₀ : S^(2*t)*2 ≤ q := by
    refine le_trans ?_ (g.power (by have := g.order; omega : 2*t+1 ≤ 2000*p))
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by linarith only [g.base]) (by positivity)
  linarith only [h₀,le_mul_of_one_le_left hq.le g.z]

lemma interpolate_cost : S^p * (S * (1/q^16)) ≤ 1/q := by
  have hs := g.pos
  have hq := g.room.pos
  refine (mul_le_mul g.cap (mul_le_mul_of_nonneg_right g.size
    (by positivity : 0 ≤ 1/q^16)) (by positivity) hq.le).trans ?_
  field_simp
  exact one_le_pow₀ g.room.one

lemma main_cost (ht : 2 ≤ t) (hu : t ≤ p) :
    S^(20*t)/(m₀:ℝ)^(t^A) ≤ Z/S^(80*t) := by
  have h₀ := g.soft t ht hu
  have hp := g.pos
  have hz := zero_lt_one.trans_le g.z
  have hm : 0 < (m₀:ℝ)^(t^A) := pos_of_mul_pos_right
    ((pow_pos hp _).trans_le h₀) hz.le
  rw [div_le_div_iff₀ hm (by positivity),← pow_add,
    show 20*t+80*t = 100*t by omega]
  exact h₀

lemma aux_cost (hu : t ≤ p) : S^2 * accuracy S p ≤ Z/S^(80*t) := by
  have hp := g.pos
  rw [accuracy,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),← pow_add]
  exact (pow_le_pow_right₀ g.one (by have := g.order; omega :
    2+80*t ≤ 1000*p)).trans (le_mul_of_one_le_left (by positivity) g.z)

lemma group_cost (ht : 2 ≤ t) (hu : t ≤ p) (hs : (t:ℝ) ≤ S) :
    2*groupPrice S p m₀ A t ≤ Z/S^(2*t)/2 := by
  have hp := g.pos
  have hz := zero_lt_one.trans_le g.z
  have hx := g.main_cost ht hu
  have hy := g.aux_cost hu
  have h₁ : (t:ℝ)*(20*accuracy S p) ≤ Z/S^(80*t) := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by nlinarith only [hs,g.base] : (t:ℝ)*20 ≤ S^2)
      g.positive.le).trans hy
  have h₂ : 5*accuracy S p ≤ Z/S^(80*t) :=
    (mul_le_mul_of_nonneg_right (by nlinarith only [g.base] : (5:ℝ) ≤ S^2)
      g.positive.le).trans hy
  have ht' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by linarith only [g.base] : 2 ≤ S) t
  have hd := g.positive
  unfold groupPrice
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul ht' (add_le_add hx h₁) (by positivity) (by positivity))
    (h₂.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (n:=t) g.one)))) (by norm_num)).trans ?_
  have hv : 12*S^t*S^(2*t) ≤ S^(80*t) := by
    rw [mul_assoc,← pow_add]
    exact (mul_le_mul_of_nonneg_right (by linarith only [g.base] : 12 ≤ S)
      (by positivity)).trans ((pow_succ' _ _).symm.le.trans
        (pow_le_pow_right₀ g.one (by omega)))
  field_simp
  nlinarith only [hv]



lemma coarse_cost (hr : 1 ≤ r) (ht : t ≤ r) :
    2*(S^(10*(t+r))+5*accuracy S p) ≤ principal S Z t r / 2 := by
  have hp := g.pos
  let j := 10*(t+r)
  have hh : 5*accuracy S p ≤ 5*S^j :=
    mul_le_mul_of_nonneg_left (g.small.trans (one_le_pow₀ g.one)) (by norm_num)
  suffices he : 24*S^j*S^(2*t) ≤ Z*(S^1000)^r by
    rw [principal,div_div,le_div_iff₀ (by positivity)]
    change 2*(S^j+_) * _ ≤ _
    linarith only [he,mul_le_mul_of_nonneg_right hh (pow_nonneg hp.le (2*t))]
  rw [mul_assoc,← pow_add,← pow_mul]
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) g.z)
  refine (mul_le_mul_of_nonneg_right (by linarith only [g.base] : 24 ≤ S)
    (by positivity)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ g.one (by unfold j; omega)

lemma early_cost (ht : t ≤ 1) (r : ℕ) :
    2*5 ≤ principal S Z t r / 2 + extra t := by
  have hp := g.pos
  have hz := zero_lt_one.trans_le g.z
  have h : 0 ≤ principal S Z t r := by unfold principal; positivity
  rw [extra,ite_eq_left ht]
  linarith only [h]

lemma exp_cost (ht : t ≤ p) (r : ℕ) :
    principal S Z t r / 2 + extra t + 1/q ≤
      principal S Z t r + extra t := by
  linarith only [g.mesh_price ht r]

end Budget
end LogRank.TangentArity.Cut
