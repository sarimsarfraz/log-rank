module
public import LogRank.ScaleModel.Corrects
public import LogRank.ScaleModel.Compression

/-! Elementary bookkeeping for multiplicative costs in one dimension step. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleNumbers
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts

variable {K D B U V L P S R W M C ξ θ δ ε N r t z d e c b a u v x y : ℝ} {p q m n : ℕ}

/-- A nonnegative quantity bounded by the exponential of an allowance.
The parameter may be negative. -/
structure Major (x b : ℝ) : Prop where
  nn : 0 ≤ x
  le : x ≤ exp b

namespace Major

lemma of_log (hx : 0 < x) (h : log x ≤ b) : Major x b :=
  ⟨hx.le,(log_le_iff_le_exp hx).mp h⟩

lemma of_neg_log (hx : 0 < x) (h : -log x ≤ b) : Major x⁻¹ b :=
  of_log (inv_pos.mpr hx) (by rwa [log_inv])

lemma log_le (h : Major x b) (hx : 0 < x) : log x ≤ b := (log_le_iff_le_exp hx).mpr h.le

lemma mono (h : Major x a) (hab : a ≤ b) : Major x b :=
  ⟨h.nn,h.le.trans (exp_le_exp.mpr hab)⟩

lemma smaller (h : Major x a) (hy : 0 ≤ y) (hyx : y ≤ x) : Major y a :=
  ⟨hy,hyx.trans h.le⟩

lemma exp_self (b : ℝ) : Major (exp b) b := ⟨(exp_pos _).le,le_rfl⟩

lemma cheap (hx : 0 ≤ x) (hb : x ≤ b+1) : Major x b :=
  ⟨hx,hb.trans (add_one_le_exp _)⟩

lemma one : Major 1 0 := cheap zero_le_one (by norm_num)
lemma two : Major 2 1 := cheap zero_le_two (by norm_num)

lemma mul (h : Major x a) (g : Major y b) : Major (x*y) (a+b) :=
  ⟨mul_nonneg h.nn g.nn,by
    rw [exp_add]
    exact mul_le_mul h.le g.le g.nn (exp_pos _).le⟩

lemma add_same (h : Major x a) (g : Major y a) : Major (x+y) (a+1) := by
  refine ⟨add_nonneg h.nn g.nn,?_⟩
  rw [exp_add]
  linarith only [h.le,g.le,mul_le_mul_of_nonneg_left two.le (exp_pos a).le]

lemma add (h : Major x a) (g : Major y b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Major (x+y) (a+b+1) :=
  (h.mono (le_add_of_nonneg_right hb)).add_same (g.mono (le_add_of_nonneg_left ha))

lemma pow (h : Major x a) (p : ℕ) : Major (x^p) (p*a) :=
  ⟨pow_nonneg h.nn _,by rw [exp_nat_mul]; exact pow_le_pow_left₀ h.nn h.le p⟩

lemma rpow (h : Major x a) (hb : 0 ≤ b) : Major (x^b) (a*b) :=
  ⟨rpow_nonneg h.nn _,by rw [exp_mul]; exact rpow_le_rpow h.nn h.le hb⟩

lemma scale (hk : 0 < K) (a : ℝ) : Major (K^a) (log K*a) :=
  ⟨(rpow_pos_of_pos hk _).le,(rpow_def_of_pos hk _).le⟩

lemma div (h : Major x a) (g : Major y⁻¹ b) : Major (x/y) (a+b) := by
  rw [div_eq_mul_inv]
  exact h.mul g

lemma le_one (h : Major x a) (ha : a ≤ 0) : x ≤ 1 :=
  h.le.trans (exp_le_one_iff.mpr ha)

lemma le_pow (h : Major x a) (hk : 0 < K) (ha : a ≤ log K*b) : x ≤ K^b := by
  rw [rpow_def_of_pos hk]
  exact (h.mono ha).le

lemma le_of_inv (h : Major x a) (g : Major y⁻¹ b) (hy : 0 < y)
    (hs : a+b ≤ 0) : x ≤ y :=
  (div_le_one hy).mp ((h.div g).le_one hs)

end Major

end LogRank.ScaleNumbers
