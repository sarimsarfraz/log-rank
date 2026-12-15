module
public import LogRank.TangentCoarse.Residual
public import LogRank.TangentArity.Price
public import LogRank.TangentShift.Log
public import LogRank.ScaleCuts.Order

/-!
# The terminal entropy price and dilution survive later choices
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize TangentArity
variable {t : Tools} {p : Plan t} {m n Q : ℕ} {a K σ : ℝ}
  {X U V P : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype P]
  {μ ν : Law X} {v : Signal μ V}

lemma stable_dilute (q : Slack K σ) (ha : 0.09 ≤ a) (ha' : a ≤ 0.20)
    (hv : v.ensemble.Isotropic 2) (hc : Scalar μ K (a-8*σ) v.v)
    (hν : Shift μ ν (K^(a-9*σ))) : Dilute ν v.v (K^(-(σ/10^5))) := by
  rw [show a-9*σ = a-8*σ-σ by ring] at hν
  have hn := q.stable (by linarith only [ha,q.le]) (by linarith only [ha',q.pos])
    (signal_bdd v) hc hν
  have hB := (second_psd ν v.v).isHermitian.sub (second_psd μ v.v).isHermitian
  have ht (T : Mat V) (hT : Small T) :
      (Tᵀ*T*(second ν v.v - second μ v.v)).trace ≤ tiny K σ ^ 50 := by
    have hl := Op.of_small hT
    have h := (dual _ (hl.transpose.on_right hl).small).trans hn
    rw [ip_flip,transpose_mul,transpose_transpose,trace_mul_comm] at h
    exact (le_abs_self _).trans h
  obtain ⟨Δ,hΔ,hd,hh⟩ := positive_part hB ht
  refine ⟨Δ,hΔ,?_,?_⟩
  · rw [← neg_div]
    exact hd.trans (pow_le_of_le_one q.lpos.le q.lone (by decide))
  intro x
  have h := hh x
  rw [quad_sub] at h
  rw [quad_plus,quad_smul,quad_one,div_mul_eq_mul_div]
  have hi : quad (second μ v.v) x ≤ 2 * (x ⬝ᵥ x) / Fintype.card V :=
    v.ensemble.iso_quad hv x
  linarith only [hi,h]

lemma stable_entropy (q : Slack K σ) (ha : 0.09 ≤ a) (ha' : a ≤ 0.20)
    (hc : Scalar μ K (a-8*σ) (v.copies n).v)
    (hν : Shift μ ν (K^(a-9*σ))) :
    (v.copies n).H - ((restrictSignal v hν.change.ac).copies n).H ≤
      1 + tiny K σ * ((n:ℝ)*log (Fintype.card V:ℝ)) := by
  have hν' : Shift μ ν (K^(a-8*σ-σ)) := by
    rwa [show a-8*σ-σ = a-9*σ by ring]
  have hn := q.stable (by linarith only [ha,q.le]) (by linarith only [ha',q.pos])
    (signal_bdd (v.copies n)) hc hν'
  rw [ScaleNuclear.sub_comm] at hn
  have he : nuclear ((v.copies n).ensemble.state.A -
      ((restrictSignal v hν.change.ac).copies n).ensemble.state.A) ≤ tiny K σ :=
    hn.trans (pow_le_of_le_one q.lpos.le q.lone (by decide))
  have hh := TangentShift.entropy_abs he
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,log_pow] at hh
  exact (le_abs_self _).trans hh

lemma copies_ge (hm : 1 ≤ m) : 1 ≤ copiesAt m := by
  have h : (1:ℝ) ≤ copiesAt m :=
    (one_le_rpow (by exact_mod_cast hm : 1 ≤ (m:ℝ)) (by norm_num)).trans (Nat.le_ceil _)
  exact_mod_cast h

lemma copies_log (hm : 1 ≤ m) :
    log (copiesAt m:ℝ) ≤ 1 + 1.02*log (m:ℝ) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ := zero_lt_one.trans_le hm'
  have hn₀ := zero_lt_one.trans_le (one_le_rpow hm' (by norm_num : (0:ℝ) ≤ 1.02))
  have hn : (copiesAt m:ℝ) ≤ 2*(m:ℝ)^(1.02:ℝ) := by
    unfold copiesAt
    linarith only [Nat.ceil_lt_add_one hn₀.le,one_le_rpow hm' (by norm_num : (0:ℝ) ≤ 1.02)]
  have hh := log_le_log (by exact_mod_cast copies_ge hm : 0 < (copiesAt m:ℝ)) hn
  rw [log_mul (by norm_num) hn₀.ne',log_rpow hm₀] at hh
  linarith only [hh,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma Plan.copies_le {m : ℕ} (p : Plan t) (hm : 1 ≤ m) : copiesAt m ≤ p.Q m := by
  have hn : (1:ℝ) ≤ copiesAt m := by exact_mod_cast copies_ge hm
  have hh := (rpow_le_rpow_of_exponent_le hn (one_le_pow₀ p.ratio_one (n := t.B))).trans (Nat.le_ceil _)
  rw [rpow_one] at hh
  unfold Q
  have hl := Nat.cast_le.mp hh
  omega

namespace Plan

structure TerminalChecks (p : Plan t) : Prop where
  slack : Slack p.K p.σ
  log_lower : 1000 ≤ log (p.m₀:ℝ)
  mark_loss : tiny p.K p.σ * (p.D*log p.K) ≤ 1
  width_loss : 10*p.D*log p.K ≤ (p.m₀:ℝ)^(0.02:ℝ)

lemma TerminalChecks.extra (q : p.TerminalChecks) (hm : p.m₀ ≤ m)
    (hd : (Fintype.card P:ℝ) ≤ p.K^(5*p.D)) (hp : 0 < Fintype.card P) :
    2*m*log (Fintype.card P:ℝ)/(copiesAt m:ℝ) ≤ 1 := by
  have hm₁ := p.hm.trans hm
  have hn : 0 < (copiesAt m:ℝ) := by exact_mod_cast (copies_ge hm₁)
  have hm₀ : 0 < (m:ℝ) := by exact_mod_cast hm₁
  have hl := log_le_log (Nat.cast_pos.mpr hp) hd
  rw [log_rpow p.k0] at hl
  have hw := q.width_loss.trans
    (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hm) (by norm_num))
  rw [div_le_one hn]
  calc
    _ ≤ (m:ℝ)*(m:ℝ)^(0.02:ℝ) :=
      by linarith only [mul_le_mul_of_nonneg_left hl hm₀.le,mul_le_mul_of_nonneg_left hw hm₀.le]
    _ = (m:ℝ)^(1.02:ℝ) := by
      rw [show (1.02:ℝ) = 1+0.02 by norm_num,rpow_add hm₀,rpow_one]
    _ ≤ _ := Nat.le_ceil _

set_option maxHeartbeats 500000 in
lemma TerminalChecks.entropy (q : p.TerminalChecks) (hm : p.m₀ ≤ m)
    (ha : 0.09 ≤ a) (ha' : a ≤ 0.20) (hv : Ready v p.K p.D p.σ a (p.Q m))
    (hg : LowGap v m) (hν : Shift μ ν (p.K^(a-9*p.σ)))
    (hd : (Fintype.card P:ℝ) ≤ p.K^(5*p.D)) (hp : 0 < Fintype.card P) :
    log (Fintype.card V:ℝ) - ((restrictSignal v hν.change.ac).copies (copiesAt m)).H/copiesAt m +
      2*m*log (Fintype.card P:ℝ)/copiesAt m ≤ 1.34*log (m:ℝ) := by
  have hm₁ := p.hm.trans hm
  have hn := copies_ge hm₁
  have hn₁ : (1:ℝ) ≤ copiesAt m := by exact_mod_cast hn
  have he := stable_entropy q.slack ha ha'
    (v := v) (hv.powers _ hn (p.copies_le hm₁)) hν
  have hV := (rpow_pos_of_pos p.k0 _).trans_le hv.lower
  have hl := log_le_log hV hv.dim
  rw [log_rpow p.k0] at hl
  have hle := (mul_le_mul_of_nonneg_left hl q.slack.lpos.le).trans q.mark_loss
  have hr :
      (v.copies (copiesAt m)).H/copiesAt m -
        ((restrictSignal v hν.change.ac).copies (copiesAt m)).H/copiesAt m ≤ 2 := by
    rw [← sub_div,div_le_iff₀ (zero_lt_one.trans_le hn₁)]
    linarith only [he,hn₁,mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (copiesAt m))]
  have hm' := q.log_lower.trans
    (log_le_log (zero_lt_one.trans_le p.m1) (Nat.cast_le.mpr hm))
  unfold LowGap at hg
  linarith only [TangentArity.iso_entropy v hv.iso,hg,copies_log hm₁,hm',hr,q.extra hm hd hp]

end Plan
end LogRank.TangentCoarse

