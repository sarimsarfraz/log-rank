module
public import LogRank.PowersBlocks.Split
public import LogRank.PowersEntropy.Support

/-! Binary support tests already prove the rank reduction estimate
with a cutoff on its left side. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

lemma Scale.log_degree (h : Scale m U d) : 1/2 ≤ log (2*(m:ℝ)) := by
  rw [log_mul (by norm_num) h.mpos.ne']
  linarith only [log_two.1,h.mlog]

lemma Scale.cost (h : Scale m U d) : 1/2 ≤ d * log (2*(m:ℝ)) :=
  h.log_degree.trans (le_mul_of_one_le_left (by linarith only [h.log_degree]) h.ratio)

lemma log_add_lower {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    min (-log x) (-log y) ≤ -log (x+y) + log 2 := by
  rcases le_total x y with he|he
  · refine (min_le_right _ _).trans ?_
    have ht := log_le_log (add_pos hx hy) (show x+y ≤ 2*y by linarith)
    rw [log_mul (by norm_num) hy.ne'] at ht
    linarith only [ht]
  refine (min_le_left _ _).trans ?_
  have ht := log_le_log (add_pos hx hy) (show x+y ≤ 2*x by linarith)
  rw [log_mul (by norm_num) hx.ne'] at ht
  linarith only [ht]

lemma divide_error {x b : ℝ} (hn : 0 < N)
    (h : (N:ℝ)*x ≤ N*b + log 2) : x ≤ b + 1 := by
  have hh : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hn
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ))
  linarith only [h,hh,log_two.2]

lemma Scale.short_cost (h : Scale m U d) :
    8*(m:ℝ)*d*log m + 1 + log 2 + m*log 4 ≤ 16*m*d*log (2*(m:ℝ)) := by
  have hc := mul_le_mul_of_nonneg_left h.cost h.mpos.le
  have hl : log (m:ℝ) ≤ log (2*(m:ℝ)) :=
    log_le_log h.mpos (by linarith only [h.mone])
  have he : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith only [log_two.2]
  linarith only [mul_le_mul_of_nonneg_left he h.mpos.le,hc,log_two.2,h.mone,
    mul_le_mul_of_nonneg_left hl (mul_nonneg h.mpos.le h.dpos.le)]

lemma short_numeric (h : Scale m U d) {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hc : -log (4^m*b/r^m + exp (-U/8)) ≤ 8*m*d*log m + 1) :
    min (m*log r - log b) (U/8) ≤ 16*m*d*log (2*(m:ℝ)) := by
  have hl := log_add_lower (by positivity : 0 < 4^m*b/r^m) (exp_pos (-U/8))
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) hb.ne',
    log_pow,log_pow,log_exp] at hl
  rcases min_le_iff.mp hl with he|he
  · exact (min_le_left _ _).trans (by linarith only [he,hc,h.short_cost])
  refine (min_le_right _ _).trans ?_
  have hm := mul_nonneg h.mpos.le (log_nonneg (by norm_num : (1:ℝ) ≤ 4))
  linarith only [he,hc,h.short_cost,hm]

theorem short (comparison : ProductComparison) (e : Ensemble X ι)
    (h : Scale m U d) (hm : 2 ≤ m) (hr : 0 < Fintype.card ι)
    (hb : log (Fintype.card ι:ℝ) ≤ d*U) (hi : e.Isotropic 4)
    (hc : e.Cap 100 (10^8)⁻¹ (exp U)) :
    min (m*log (Fintype.card ι:ℝ) - log ((e.ρ m).A.rank:ℝ)) (U/8) ≤
      16*m*d*log (2*(m:ℝ)) := by
  obtain ⟨N,hN,hs,hf⟩ := interval e h hb hm (by linarith only [h.upper,h.large])
  apply short_numeric h (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr (e.ρ m).rank_pos)
  have hw := comparison e (m := m) (N := N) (ε := exp (-U/8)) (e.ρ m).test
    h.degree hN (exp_pos _) (by norm_num) hi hc (h.noise_budget (by decide)
      (by rw [Fintype.card_bool,Nat.cast_ofNat]; linarith only [log_two.2,h.large]) hs)
  simp only [testKL,Fintype.sum_bool,(e.ρ m).test_mass_true,(e.ρ m).test_mass_false,
    (e.ρ m).test_trace,zero_mul,one_mul,add_zero,one_div,log_inv] at hw
  exact divide_error hN (hw.trans (add_le_add hf le_rfl))

end LogRank.PowersBlocks
