module

public import LogRank.Stretched.Sign.Cost
public import LogRank.Orders
public import LogRank.Rank

/-!
# Applying the quantitative inverse theorem to signs

The recursive construction charges a query for each support character
or difference. Both have order controlled by the original support.
The same bit budget applies to every continuation of the query tree.
-/
@[expose] public section
noncomputable section
namespace LogRank.Stretched.Sign
open Real
open scoped Classical

def CubicThreshold : Prop :=
  ∀ (d D : ℕ), 1 ≤ d → D = 10^9*d → ∀ K : ℝ, 1 ≤ K →
    10^15*(D:ℝ)^3 ≤ log K → Threshold d K (exp (-30*(D:ℝ)^2))

def bits (r : ℕ) := 2 * Nat.clog 2 (2*r^2)

lemma bits_le {r : ℕ} (hr : 0 < r) : (bits r:ℝ) ≤ 10 * log (2 * (r:ℝ)) := by
  let b := Nat.clog 2 (2*r^2)
  have h1 : 1 < 2*r^2 := by have := pow_pos hr 2; omega
  have he : (2:ℝ) ^ b.pred < 2*(r:ℝ)^2 := by
    exact_mod_cast Nat.pow_pred_clog_lt_self 2 h1
  have hlog := log_lt_log (by positivity) he
  rw [log_pow,log_mul (by norm_num) (by positivity),log_pow] at hlog
  have hb : (b:ℝ) = (b.pred:ℝ)+1 := by
    exact_mod_cast (Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide : 1 < 2) h1)).symm
  have hh : 1/2 ≤ log 2 := by simpa using log_size_lower (r := 1) (by decide)
  have hzero := log_nonneg (Nat.one_le_cast.mpr hr : (1:ℝ) ≤ r)
  rw [bits,Nat.cast_mul,log_mul (by norm_num) (by positivity)]
  norm_num only [Nat.cast_ofNat] at hlog ⊢
  change 2 * (b:ℝ) ≤ _
  linarith only [hlog,hb,hh,hzero,mul_le_mul_of_nonneg_left hh
    (Nat.cast_nonneg b.pred : (0:ℝ) ≤ b.pred)]

variable {G : Type} [AddCommGroup G] [Fintype G]

lemma bit_cover (f : G → Bool) :
    Covers (fun q => Nat.clog 2 (addOrderOf q) ≤ bits (sparsity f)) f := by
  constructor
  · intro s hs
    exact (Nat.clog_mono_right 2 (support_order f s hs)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  intro s hs t ht
  have hd := (AddCommute.all s (-t)).addOrderOf_add_dvd_mul_addOrderOf
  rw [addOrderOf_neg,← sub_eq_add_neg] at hd
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [bits,two_mul,pow_add]
  exact (Nat.le_of_dvd (mul_pos (addOrderOf_pos s) (addOrderOf_pos t)) hd).trans
    (Nat.mul_le_mul ((support_order f s hs).trans (Nat.le_pow_clog (by decide) _))
      ((support_order f t ht).trans (Nat.le_pow_clog (by decide) _)))

lemma queries (ht : CubicThreshold) {Q : AddChar G ℂ → Prop} {f : G → Bool}
    (hQ : Covers Q f) :
    ∃ n, Queries Q f n ∧
      (n:ℝ) ≤ 176 * level (sparsity f) * log (2 * (sparsity f:ℝ))^2 := by
  let r := sparsity f
  have hr : 0 < r := sparsity_pos f
  let K := level r
  have hk : 1 ≤ K := level_one hr
  have hk₀ := zero_lt_one.trans_le hk
  rcases parameters hr with h|⟨d,D,hd,hD,hK,hR⟩
  · refine ⟨_,Queries.all_support hQ.1,h.trans ?_⟩
    have hh : 1 ≤ 176 * log (2 * (r:ℝ))^2 := by nlinarith only [log_size_lower hr]
    change K ≤ 176 * K * log (2 * (r:ℝ))^2
    rw [mul_comm 176, mul_assoc]
    exact le_mul_of_one_le_right hk₀.le hh
  let δ := exp (-30*(D:ℝ)^2)
  have hδ : 0 < δ := exp_pos _
  have hδ' : 1 / δ ≤ K := by
    rw [one_div,← exp_neg,le_log_iff_exp_le hk₀ |>.symm]
    have hD₁ : 1 ≤ (D:ℝ) :=
      Nat.one_le_cast.mpr (by rw [hD]; exact Nat.one_le_iff_ne_zero.mpr (by positivity))
    have hD₂ := mul_le_mul_of_nonneg_right hD₁ (sq_nonneg (D:ℝ))
    linarith only [hK,hD₂,sq_nonneg (D:ℝ)]
  obtain ⟨n,hn,hb⟩ := query_budget hQ hk₀ hδ hk hδ' (ht d D hd hD K hk hK) hR
  refine ⟨n,hn,hb.trans_eq ?_⟩
  change 8 * (2 * K + 20 * K) * log (2 * (r:ℝ))^2 = 176 * K * log (2 * (r:ℝ))^2
  ring

theorem tree (ht : CubicThreshold) (f : G → Bool) :
    ∃ k, CharacterTree f k ∧ (k:ℝ) ≤ stretchedCost (sparsity f) := by
  have hr := sparsity_pos f
  obtain ⟨n,hn,hb⟩ := queries ht (bit_cover f)
  refine ⟨_,hn.toCharacterTree (fun _ h => h),?_⟩
  rw [Nat.cast_mul]
  have hk := zero_lt_one.trans_le (level_one hr)
  have hc := mul_le_mul hb (bits_le hr) (Nat.cast_nonneg _) (by positivity)
  refine hc.trans (le_trans (le_of_eq ?_) (absorb hr))
  ring

theorem abelian (ht : CubicThreshold) : AbelianStretched := by
  intro A _ _ f
  obtain ⟨k,hk,hb⟩ := tree ht f
  refine ⟨k,hk,hb,hk.protocol,?_⟩
  rw [rank_identity A,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

theorem xor (ht : CubicThreshold) : XorStretched := by
  intro n f
  obtain ⟨k,hk,hb⟩ := tree ht f
  exact ⟨k,hk.toParityTree (cube_double n),hb⟩

end LogRank.Stretched.Sign
