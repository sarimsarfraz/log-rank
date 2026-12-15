module
public import LogRank.TangentArity.Likelihood

/-! The simultaneous hypotheses for one application of the two-state comparison. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open TangentStates
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι] {μ : Law X}
  {a : Signal μ ι} {D k S : ℝ} {m : ℕ}

def bulk (D S : ℝ) := S ^ (2 * exponent D)

structure Scope (a : Signal μ ι) (D k S : ℝ) : Prop where
  dimension : 1 ≤ D
  large : 2 ≤ k
  scale : 2 ≤ S
  logdim : log (Fintype.card ι : ℝ) ≤ S
  bound : (Fintype.card ι : ℝ) ≤ k^D
  control : 2 * exponent D * log S ≤ log k
  conc : a.ensemble.Cap 2 1 k

lemma exponent_ge (h : 1 ≤ D) : 1 ≤ exponent D :=
  le_trans (by nlinarith only [h,sq_nonneg D]) (exponent_large h)

lemma log_scale (hs : 2 ≤ S) : 1/2 ≤ log S :=
  two_log.1.trans (log_le_log (by norm_num) hs)

lemma bulk_le (hs : 2 ≤ S) (hd : 1 ≤ D) : S ≤ bulk D S := by
  unfold bulk
  exact Real.self_le_rpow_of_one_le (by linarith) (by linarith [exponent_ge hd])

lemma bulk_cut (hs : 2 ≤ S) (hd : 1 ≤ D) : bulk D S ^ (-rate D) ≤ 1/S := by
  have hs' : 0 < S := by linarith
  have he := exponent_ge hd
  unfold bulk rate
  rw [← Real.rpow_mul hs'.le,show 2 * exponent D * -(100 / exponent D) = -200 by
      have hh : 0 < exponent D := by linarith
      field_simp
      ring,one_div,← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

namespace Scope

lemma rarity (h : Scope a D k S) (hm : (m:ℝ)+1 ≤ S) :
    Rare (a.prod (a.copies m)).ensemble.state (a.independent (a.copies m)).ensemble.state
      (bulk D S) (rate D) := by
  have hs := h.scale
  have hd := h.dimension
  have he := exponent_ge hd
  have hs' : 0 < S := by linarith
  have hk := h.large
  have hk' : 0 < k := by linarith
  refine comparison a _ (m := m+1) hd hk (by omega) ?_ h.bound ?_ h.conc ?_ ?_
  · exact le_trans (by nlinarith only [log_scale hs,he]) h.control
  · rw [Fintype.card_fun, Fintype.card_fin,Nat.cast_pow]
    refine (pow_le_pow_left₀ (by positivity) h.bound m).trans ?_
    rw [← Real.rpow_mul_natCast hk'.le]
    exact rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; nlinarith)
  · have hh : 2*((m+1:ℕ):ℝ) ≤ S^2 := by push_cast; nlinarith
    unfold bulk
    rw [show 2 * exponent D = (↑(2:ℕ):ℝ) * exponent D by norm_num,
      Real.rpow_natCast_mul hs'.le]
    exact Real.rpow_le_rpow (by positivity) hh (by linarith)
  · apply (log_le_log_iff (by unfold bulk; positivity) (by positivity)).mp
    rw [bulk,log_rpow hs',log_rpow hk']
    exact h.control.trans (le_mul_of_one_le_left (log_nonneg (by linarith))
      (by linarith))

lemma information (h : Scope a D k S) (hm : (m:ℝ)+1 ≤ S) :
    a.II (a.copies m) ≤ 20*exponent D*log S := by
  have hs := h.scale
  have hd := h.dimension
  have he := exponent_ge hd
  have hs' : 0 < S := by linarith
  have hb := bulk_le hs hd
  have hb' := bulk_cut hs hd
  have hx : 0 < bulk D S := hs'.trans_le hb
  have h₀ : 2*bulk D S^(-rate D)+2/bulk D S ≤ 4/S := by
    have h' := one_div_le_one_div_of_le hs' hb
    linarith only [hb',h',show 2/bulk D S = 2*(1/bulk D S) by ring,
      show 4/S = 4*(1/S) by ring]
  have h₁ := mul_le_mul h.logdim h₀ (by positivity) hs'.le
  rw [mul_div_cancel₀ _ hs'.ne'] at h₁
  refine (II_bound a _ (h.rarity hm) (by linarith)).trans ?_
  have hx : log (bulk D S) = 2 * exponent D * log S := log_rpow hs' _
  rw [hx]
  nlinarith only [h₁,he,log_scale hs]

end Scope
end LogRank.TangentArity

