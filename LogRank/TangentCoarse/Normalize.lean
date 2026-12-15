module
public import LogRank.TangentCoarse.Slack

/-!
# Normalization of an exact flat image
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

variable {X U V : Type} [Fintype X] [Fintype U] [Fintype V]
    {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {a b t w K σ : ℝ}

def direction (v : V → ℝ) := (vnorm v)⁻¹ • v

lemma direction_unit {v : V → ℝ} (h : 0 < vnorm v) : direction v ⬝ᵥ direction v = 1 := by
  rw [direction,dot_scale,← vnorm_sq,inv_pow,inv_mul_cancel₀ (by positivity)]

lemma direction_dist {v : V → ℝ} (h : 0 < vnorm v) (hw : 0 < w) :
    vnorm (direction v - w⁻¹ • v) = |w - vnorm v| / w := by
  rw [direction,← sub_smul,vnorm_scale,← abs_of_pos h,← abs_mul]
  rw [show |vnorm v| = vnorm v from abs_of_pos h,sub_mul,inv_mul_cancel₀ h.ne',
    ← abs_of_pos hw,← abs_div,abs_of_pos hw]
  congr 1
  field_simp

lemma direction_gap (q : Slack K σ) (hw : tiny K σ ≤ w^2) (hp : 0 < w)
    {v : V → ℝ} (hv : |vnorm v^2 - w^2| ≤ tiny K σ^20) :
    tiny K σ ≤ vnorm v ∧ vnorm (direction v - w⁻¹ • v) ≤ tiny K σ^18 := by
  have hl := q.lpos
  have hw' : tiny K σ ≤ w := by
    apply le_of_sq_le_sq _ hp.le
    exact (pow_le_of_le_one hl.le q.lone (by decide : 2 ≠ 0)).trans hw
  have hu : tiny K σ ≤ vnorm v := by
    apply le_of_sq_le_sq _ (vnorm_nn _)
    linarith only [hw,(abs_le.mp hv).1,q.lpow (by decide : 2 ≤ 20),
      q.absorb (by norm_num : (2:ℝ) ≤ 10^6) (by decide : 1 < 2)]
  refine ⟨hu,?_⟩
  rw [direction_dist (hl.trans_le hu) hp,div_le_iff₀ hp]
  apply le_of_mul_le_mul_right _ (add_pos hp (hl.trans_le hu))
  rw [← abs_of_pos (add_pos hp (hl.trans_le hu)),← abs_mul,
    abs_of_pos (add_pos hp (hl.trans_le hu)),mul_comm (w-vnorm v),← sq_sub_sq,abs_sub_comm]
  refine hv.trans ?_
  calc
    _ = tiny K σ^18 * tiny K σ * tiny K σ := by ring
    _ ≤ _ := by
      have : tiny K σ ≤ w + vnorm v := hw'.trans (le_add_of_nonneg_right (vnorm_nn _))
      gcongr

lemma norm_event (q : Slack K σ) (ha : σ ≤ a) (hc : Scalar μ K a u) (hu : Bdd μ u 1)
    (hw : μ.E (fun x => vnorm (u x)^2) = w^2) :
    ∃ ν, Shift μ ν 1 ∧ ∀ x, 0 < ν x → |vnorm (u x)^2 - w^2| ≤ tiny K σ^20 := by
  have ht : Tails μ K a (fun x => vnorm (u x)^2) := by
    simpa only [vnorm_sq,quad_one] using hc _ (Op.one U).small
  have he := ht.stable_abs (fun x hx => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (vnorm_nn _) (hu x hx) 2).trans (by norm_num))
      q.two q.pos ha (q.log_linear le_rfl) (shift_zero μ (rpow_nonneg q.k0.le _))
  rw [hw] at he
  have hl := q.lpos
  obtain ⟨ν,hν,hv⟩ := small_event (by positivity : 0 < tiny K σ^20) (fun _ => abs_nonneg _)
    ((he.trans q.stable_loss).trans (by
      rw [le_div_iff₀ (by norm_num),mul_comm]
      exact q.absorb (by norm_num) (by decide)))
  exact ⟨ν,hν.mono event_cost,hv⟩


lemma raw_flat (q : Slack K σ) (ha : σ ≤ a) (ha' : a ≤ 1)
    (hc : Scalar μ K a u) (hu : Bdd μ u 1)
    (he : second μ u = b • (1 : Mat U)) (hw : w^2 = (Fintype.card U:ℝ)*b)
    (hs : tiny K σ ≤ w^2) (hn : Shift μ ν 1) :
    Flat ν (fun x => w⁻¹ • u x) (tiny K σ^49) := by
  have hd : 0 < (Fintype.card U:ℝ)*b := hw ▸ q.lpos.trans_le hs
  have hd' : 0 < (Fintype.card U:ℝ) := by
    by_contra! h
    rw [le_antisymm h (by positivity),zero_mul] at hd
    exact lt_irrefl _ hd
  have hb : 0 < b := pos_of_mul_pos_right hd hd'.le
  have hf : (w^2)⁻¹ • second μ u = uniformGram U := by
    rw [he,smul_smul,hw,show ((Fintype.card U:ℝ)*b)⁻¹*b = (Fintype.card U:ℝ)⁻¹
      by field_simp,uniformGram]
  rw [Flat,cov_scale,inv_pow,← hf,← smul_sub,ScaleNuclear.scale,abs_of_nonneg
    (inv_nonneg.mpr (sq_nonneg _)),inv_mul_le_iff₀ (q.lpos.trans_le hs)]
  refine (q.stable ha ha' hu hc (q.shift_one ha hn)).trans ?_
  rw [show tiny K σ^50 = tiny K σ*tiny K σ^49 by ring]
  exact mul_le_mul_of_nonneg_right hs (by have := q.lpos; positivity)

/-- Normalization costs at most one and loses σ in the scalar rate.
The same construction applies to both the original input and each residual. -/
theorem normalize_flat (q : Slack K σ) (ha : σ ≤ a) (ha' : a ≤ 1)
    (hc : Scalar μ K a u) (hu : Bdd μ u 1)
    (he : second μ u = b • (1 : Mat U)) (hw : w^2 = (Fintype.card U:ℝ)*b)
    (hp : 0 < w) (hs : tiny K σ ≤ w^2) :
    ∃ (ν : Law X) (d : Signal ν U),
      Shift μ ν 1 ∧ Scalar ν K (a-σ) d.v ∧ Flat ν d.v (tiny K σ^16) ∧
      Bdd ν (fun x => d.v x - w⁻¹ • u x) (tiny K σ^18) := by
  have hv : μ.E (fun x => vnorm (u x)^2) = w^2 := by
    rw [← trace_second_norm,he,trace_smul,trace_one,smul_eq_mul,hw,mul_comm]
  obtain ⟨ν,hν,hv⟩ := norm_event q ha hc hu hv
  have hg (x) (hx : 0 < ν x) := direction_gap q hs hp (hv x hx)
  let d : Signal ν U := ⟨fun x => direction (u x),
    fun x hx => direction_unit (q.lpos.trans_le (hg x hx).1)⟩
  let r x := w⁻¹ • u x
  have he' : Bdd ν (d.v - r) (tiny K σ^18) := fun x hx => (hg x hx).2
  refine ⟨ν,d,hν,?_,?_,he'⟩
  · refine normalized_scalar q.two q.pos ha ha' q.log_small hc hu hν (Op.one U) ?_ ?_
    · intro x hx
      rw [one_mulVec]
      exact q.denominator.trans (hg x hx).1
    · intro x _
      rw [one_mulVec]
      rfl
  have hr : Bdd ν r 2 := by
    have h := (signal_bdd d).sub he'
    rw [sub_sub_cancel] at h
    exact h.mono (by linarith only [q.lpow_one 18])
  have ht := raw_flat q ha ha' hc hu he hw hs hν
  refine (ht.transfer (cov_dist (signal_bdd d) hr he')).mono ?_
  linarith only [q.lpow (by decide : 18 ≤ 49),
    q.absorb (by norm_num : (4:ℝ) ≤ 10^6) (by decide : 16 < 18)]

end LogRank.TangentCoarse

