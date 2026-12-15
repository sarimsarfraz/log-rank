module
public import LogRank.PowersBlocks.Short
public import LogRank.PowersEntropy.Product
public import LogRank.PowersRank

/-! Rank reduction from the support test. This result already suffices
for the fixed-arity hereditary bounds. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

open PowersRank Fractional

lemma exp_large (h : 1000 ≤ U) : (10:ℝ)^12 ≤ exp U := by
  rw [← log_le_iff_le_exp (by positivity), log_pow]
  push_cast
  linarith only [h,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

lemma ratio_scale (hm : 2 ≤ m) (hU : 1000 ≤ U) (hr : U ≤ log (R:ℝ))
    (hu : log (m:ℝ) ≤ U/128) : Scale m U (log (R:ℝ)/U) :=
  ⟨hU,(one_le_div (by linarith only [hU] : 0 < U)).mpr hr,by omega,hu⟩

lemma lift_dimension {r b a : ℕ} (hr : 0 < R) (hn : R ≤ 3*r)
    (ha : 0 < a) (hb : a ≤ b) :
    m*log (R:ℝ) - log (b:ℝ) ≤ (m*log (r:ℝ) - log (a:ℝ)) + 2*m := by
  have hp : 0 < r := by omega
  have hh := log_le_log (Nat.cast_pos.mpr hr) (Nat.cast_le.mpr hn)
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)] at hh
  have he := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
  have hv : log (R:ℝ) ≤ 2 + log (r:ℝ) := by linarith only [hh,he]
  linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) m),
    log_le_log (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr hb)]

lemma short_ensemble (e : Ensemble X ι) (h : Scale m U d) (hm : 2 ≤ m)
    (hr : 0 < Fintype.card ι) (hb : log (Fintype.card ι:ℝ) ≤ d*U)
    (hi : e.Isotropic 4) (hc : e.Cap 100 (10^8)⁻¹ (exp U)) :
    min (m*log (Fintype.card ι:ℝ) - log ((e.ρ m).A.rank:ℝ)) (U/8) ≤
      16*m*d*log (2*(m:ℝ)) :=
  short product_comparison e h hm hr hb hi hc

lemma dimension_scale {r : ℕ} (hn : 0 < r) (hl : r ≤ R) (hU : 1000 ≤ U) :
    log (r:ℝ) ≤ log (R:ℝ)/U*U := by
  rw [div_mul_cancel₀ _ (by linarith only [hU] : U ≠ 0)]
  exact log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hl)

lemma short_lift {b : ℕ} (e : Ensemble X ι) (h : Scale m U d)
    (hm : 2 ≤ m) (hr : 0 < R) (hn : R ≤ 3*Fintype.card ι)
    (hb : log (Fintype.card ι:ℝ) ≤ d*U) (hi : e.Isotropic 4)
    (hc : e.Cap 100 (10^8)⁻¹ (exp U)) (ha : (e.ρ m).A.rank ≤ b) :
    min (m*log (R:ℝ) - log (b:ℝ)) (U/8) ≤ 100*m*d*log (2*(m:ℝ)) := by
  have hs := short_ensemble e h hm (by omega) hb hi hc
  have hh := mul_le_mul_of_nonneg_left h.cost h.mpos.le
  rcases min_le_iff.mp hs with hu|hu
  · refine (min_le_left _ _).trans ?_
    linarith only [hu,hh,h.mone,lift_dimension (m := m) hr hn (e.ρ m).rank_pos ha]
  exact (min_le_right _ _).trans (by linarith only [hu,hh,h.mone])

variable {Y : Type} [Fintype Y]

theorem short_rank (M : Matrix X Y ℝ) (p : Law X)
    (ha : ∀ x y, M x y = -1 ∨ M x y = 0 ∨ M x y = 1)
    (hr : 16 ≤ M.rank) (hU : 1000 ≤ U) (hu : U ≤ log (M.rank:ℝ))
    (hm : 2 ≤ m) (hd : log (m:ℝ) ≤ U/128) :
    (∃ S : Finset X, exp (-100*exp U*log (M.rank:ℝ)) ≤ p.prob (· ∈ S) ∧
      2 * rankOn M S univ ≤ M.rank) ∨
    min (m * log (M.rank:ℝ) - log ((rowPower M m).rank:ℝ)) (U/8) ≤
      100*m*(log (M.rank:ℝ)/U)*log (2*(m:ℝ)) := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  push Not at hn
  obtain ⟨r,h₁,h₂,e,hi,hc,hb⟩ := adaptRows M p hr (exp_large hU) ha hn
  exact short_lift e (ratio_scale hm hU hu hd) hm (by omega)
    (by rwa [Fintype.card_fin]) (by rw [Fintype.card_fin]; exact dimension_scale (by omega) h₂ hU)
    hi hc (hb m)

end LogRank.PowersBlocks
