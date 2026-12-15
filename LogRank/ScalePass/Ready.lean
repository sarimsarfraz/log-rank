module
public import LogRank.ScalePass.Trim

/-! Assembly of the certificate for a full pass. -/
@[expose] public section
noncomputable section
namespace LogRank.ScalePass
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers

variable {s : Stage} {A U W δ a b x y u v : ℝ} {n m i j k p q : ℕ}

namespace Plan
variable (h : Plan s m A n U W δ)
include h

variable (hn' : 21 ≤ n)

theorem tail : (h.pass hn').Tail (exp (-level A U 222)) (exp (-level A U 230)) := by
  have hr : 1/10 ≤ (h.pass hn').rankRate := rate_ge _ _ _
  have hr' : (h.pass hn').rankRate ≤ 1/5 := rate_le h.hm (half_le h.hn)
  have ha := (alpha_gauge s).trans (h.alpha_lt hn')
  have he := exp_pos (-level A U 230)
  have he' := exp_le_one_iff.mpr (neg_nonpos.mpr (h.lad.pos 230).le)
  have hs := h.reserves
  refine ⟨exp_pos _,he,he',by linarith only [hr],by linarith only [hr'],
    h.reg_size (by linarith only [hr]) hr' (h.list_size.mono (h.lad.mono (by decide))),
    h.dimension_low hn',h.output hn',hs.for_rate ha,?_,?_,h.first hr,h.trim hn',
    h.all_bins hn' hr,h.end_cost hn',h.fields,?_,h.approximate hn',h.recurse hn'⟩
  · have hp := h.p_plus.trans (h.lad.base_le (show 1 ≤ 242 by decide))
    have hh := hs.multi ha hp he he' h.inv_eps
    rw [Nat.cast_add,Nat.cast_one] at hh
    exact hh
  · refine hs.relative ha (by linarith only [h.raw_ge hn']) he he' ?_ h.inv_eps
    exact (four_major.mul (h.raw_bound hn')).mono (by
      linarith only [hs.large,h.lad.mono (show 207 ≤ 242 by decide)])
  · exact ((h.tier_width (halfSize n)).mono (h.lad.mono (show 204 ≤ 250 by decide))).le

theorem ready : (h.pass hn').Ready replacementCheck := by
  exact ⟨h.stack,h.start_width,fun k _ _ => h.tier_small k,h.start_coeff,
    fun _ hk hk' => h.steps hn' hk hk',fun _ hk _ => h.step_cost hk,
    fun _ hk _ => later s m hk,fun _ hk hk' => h.word_cost hn' hk hk',
    ⟨_,_,h.tail hn'⟩,h.error_cost⟩

end Plan

end LogRank.ScalePass
