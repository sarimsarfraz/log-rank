module
public import LogRank.SongOverlap.Potential

/-!
# The grouped descent step for local predictors

The potential is a finite weighted sum of traces of ridge effects.
The same Gaussian coupling controls both the row law and the metric change.
-/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

namespace Ridge
variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq X] [DecidableEq ι]
  {D : Mat ι} {t : ℝ} {j : ℕ} {J : X → ℝ → Matrix X ι ℝ} {p : Law X}
  {z : X → ι → ℝ}

local notation "d₀" => Fintype.card ι
local notation "l₀" => levels (Fintype.card ι)

lemma step_overlap (hd : 0 < d₀) (ht : 1 ≤ t) (tr : Transport z J t) (h : D.PosDef)
    (hj : j < l₀) (hm : mean J t p h (j+1) ≤ 2*mean J t p h j) :
    mean J t p h j / 16 ≤ p.E (fun x =>
      ((gaussian p z (rate_pos hd ht hj)).post x).E (fun i =>
        (effect J t h j i * effect J t h (j+1) x).trace)) := by
  have ha := at_ge hd ht (Nat.succ_le_of_lt hj)
  have hb := at_lt hd ht j
  obtain ⟨β,hβ,A,V,hA,hV,hf⟩ := tr.factor _ _ ha hb
  unfold mean at hm
  simp only [effect,width_succ] at hm ⊢
  refine two_levels p z (rate_pos hd ht hj) (fun i => normal h (slice J t j i))
    (fun i => normal h (slice J t (j+1) i)) A V hA hV ?_ ?_ (width_pos hd j) hm
  · intro i x
    unfold normal slice rate
    rw [← Matrix.smul_mul,hf,Matrix.mul_assoc]
  · intro i
    exact info_dom h (tr.mono i _ _ ha hb.le)

lemma step_point (hd : 0 < d₀) (ht : 1 ≤ t) (tr : Transport z J t) (h : D.PosDef)
    (hdm : Dom 1 D) (hj : j < l₀) (i x : X) :
    wt j * (effect J t h j i * effect J t h (j+1) x).trace ≤
      rowValue J t D i - rowValue J t (update J t (width d₀ l₀)⁻¹ D x) i := by
  let Q := eff (width d₀ l₀) (info h (J x t))
  have hQ : Q.PosSemidef := eff_psd (width_pos hd _) (info_psd _ _)
  let E := update J t (width d₀ l₀)⁻¹ D x
  have hdrop (k : ℕ) (hk : k ≤ l₀) :
      (effect J t h k i * Q).trace ≤ charge J t D k i - charge J t E k i := by
    have hb := info_bound h hdm (tr.bound i _ (at_ge hd ht hk))
    have ht' : Dom (info h (slice J t k i)) (((2:ℝ)^steps d₀ * width d₀ k) • (1 : Mat ι)) := by
      refine hb.trans (fun v => ?_)
      rw [quad_smul,quad_smul,quad_one]
      exact mul_le_mul_of_nonneg_right (width_top hd hk) (dot_nn _)
    exact dyadic_drop h _ _ (steps d₀) (width_pos hd _) (width_pos hd _) ht'
  have hq : Dom (effect J t h (j+1) x) Q := by
    have hm := info_dom h (tr.mono x _ t le_rfl (at_ge hd ht (Nat.succ_le_of_lt hj)))
    exact (eff_mono (width_pos hd _) (info_psd _ _) (info_psd _ _) hm).trans
      (eff_scale (width_pos hd _) (width_anti hd (Nat.succ_le_of_lt hj)) (info_psd _ _))
  have h₁ := hq.pair (effect_psd (J := J) (j := j) (t := t) hd h i)
  rw [trace_mul_comm,trace_mul_comm Q] at h₁
  have hj' := (h₁.trans (hdrop j hj.le))
  have hnn (k : ℕ) (hk : k ∈ range (l₀+1)) :
      0 ≤ wt k * charge J t D k i - wt k * charge J t E k i := by
    rw [← mul_sub]
    exact mul_nonneg (wt_pos _).le ((psd_pair (effect_psd hd h _) hQ).trans
      (hdrop k (Nat.le_of_lt_succ (mem_range.mp hk))))
  rw [rowValue,rowValue,← sum_sub_distrib]
  refine le_trans ?_ (single_le_sum hnn (mem_range.mpr (Nat.lt_succ_of_le hj.le)))
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left hj' (wt_pos _).le

lemma descent (hd : 0 < d₀) (ht : 1 ≤ t) (tr : Transport z J t) (h : D.PosDef)
    (hdm : Dom 1 D) (hj : j < l₀) (hm : mean J t p h (j+1) ≤ 2*mean J t p h j) :
    p.E (fun x => potential J t ((gaussian p z (rate_pos hd ht hj)).post x)
        (update J t (width d₀ l₀)⁻¹ D x)) ≤
      potential J t p D - wt j * (mean J t p h j / 16) := by
  let o := gaussian p z (rate_pos hd ht hj)
  have hh := p.E_mono fun x _ => (o.post x).E_mono fun i _ =>
    step_point hd ht tr h hdm hj i x
  simp only [Law.E_mul_left,Law.E_sub] at hh
  have havg : p.E (fun x => (o.post x).E (rowValue J t D)) = potential J t p D :=
    o.avg _
  rw [havg] at hh
  rw [le_sub_comm]
  exact (mul_le_mul_of_nonneg_left (step_overlap hd ht tr h hj hm) (wt_pos j).le).trans hh

end Ridge

open Ridge in
/-- One-step descent, using a trace potential and the original metric update. -/
theorem overlap : Overlap := by
  refine ⟨10^9,by norm_num,?_⟩
  intro X ι _ _ _ _ z J t hd ht tr d l
  refine ⟨potential J t,potential_base hd J t,?_⟩
  intro p D h hdm
  refine ⟨potential_nn hd h,?_⟩
  rcases le_or_gt (1/2) (p.prob (Ready J t D)) with hs|ha
  · exact Or.inl hs
  right
  obtain ⟨j,hj,hm,hcost⟩ := peak hd h ha
  exact ⟨_,_,rate_pos hd ht hj,inv_nonneg.mpr (width_pos hd _).le,width_bound hd,
    rate_bound hd ht hj,(descent hd ht tr h hdm hj hm).trans (sub_le_sub_left hcost _)⟩

end LogRank.SongZhang.Gram
