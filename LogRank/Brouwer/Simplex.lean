module
public import LogRank.Brouwer.Mesh

/-! Fixed points on a finite simplex from near coincidence in all coordinates. -/
@[expose] public section
noncomputable section
namespace LogRank.Brouwer
open Finset
open scoped Classical


lemma compact_zero {E : Type} [TopologicalSpace E] [Nonempty E] [CompactSpace E]
    (g : E → ℝ) (hg : Continuous g) (h : ∀ ε : ℝ, 0 < ε → ∃ x, g x ≤ ε) :
    ∃ x, g x ≤ 0 := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg.continuousOn
  refine ⟨x,le_of_forall_pos_le_add fun ε he => ?_⟩
  obtain ⟨y,hy⟩ := h ε he
  rw [zero_add]
  exact (hx (Set.mem_univ y)).trans hy

variable {I : Type} [Fintype I] [Nonempty I]

lemma label (x y : simplex I) : ∃ i, x.val i ≤ y.val i := by
  by_contra! h
  have hh := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ => h i)
  rw [x.property.2,y.property.2] at hh
  exact hh.false

theorem coordinate_approx (f : simplex I → simplex I) (hf : Continuous f)
    {ε : ℝ} (he : 0 < ε) :
    ∃ x, ∀ i, x.val i ≤ (f x).val i + ε := by
  obtain ⟨η,hη,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) (ε/2) (half_pos he)
  let δ := min (η/2) (ε/2)
  have hd : 0 < δ := lt_min (half_pos hη) (half_pos he)
  have hη' : δ < η := lt_of_le_of_lt (min_le_left ..) (half_lt_self hη)
  have he' : δ ≤ ε/2 := min_le_right ..
  have hn : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  obtain ⟨T,hT,ht⟩ := net (E := simplex I) (div_pos hd hn)
  have : Nonempty ↥T := nonempty_coe_sort.mpr hT
  choose c hc using fun a : ↥T => label a.val (f a.val)
  obtain ⟨S,⟨a,ha⟩,m,hm,hh,hs⟩ := small_cell (div_pos hd hn) (fun t : ↥T => t.val) c ht
  rw [mul_div_cancel₀ _ hn.ne'] at hs
  refine ⟨a.val,fun i => ?_⟩
  obtain ⟨h₁,h₂⟩ := hs a ha i
  by_cases hi : 0 < m i
  · obtain ⟨b,hb,hc'⟩ := hh i hi
    have hclose : dist b.val a.val ≤ δ := by
      rw [Subtype.dist_eq,dist_pi_le_iff hd.le]
      intro j
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [hs a ha j,hs b hb j]
    have hb' := h (hclose.trans_lt hη')
    have hc'' := hc b
    rw [hc'] at hc''
    have hu := (dist_le_pi_dist (f b.val).val (f a.val).val i).trans_lt hb'
    rw [Real.dist_eq,abs_lt] at hu
    linarith [hs b hb i]
  linarith [(f a.val).property.1 i]

theorem simplex_fixed (f : simplex I → simplex I) (hf : Continuous f) :
    ∃ x, f x = x := by
  let g (x : simplex I) (i : I) := max 0 (x.val i - (f x).val i)
  have hg : Continuous (fun x => ∑ i, g x i) := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.max (((continuous_apply i).comp continuous_subtype_val).sub
      ((continuous_apply i).comp (continuous_subtype_val.comp hf)))
  have hx (ε : ℝ) (he : 0 < ε) : ∃ x, ∑ i, g x i ≤ ε := by
    have hI : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    have hp := div_pos he hI
    obtain ⟨x,hx⟩ := coordinate_approx f hf hp
    refine ⟨x,(sum_le_sum (s := univ) (fun i _ => show g x i ≤ ε / Fintype.card I from
      max_le hp.le (by linarith [hx i]))).trans_eq ?_⟩
    rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hI.ne']
  obtain ⟨x,h⟩ := compact_zero _ hg hx
  have hl (i : I) (_ : i ∈ univ) : x.val i ≤ (f x).val i := by
    apply sub_nonpos.mp
    exact (le_max_right _ _).trans ((single_le_sum (f := g x) (s := univ)
      (fun _ _ => le_max_left _ _) (mem_univ i)).trans h)
  have heq := (sum_eq_sum_iff_of_le hl).mp (x.property.2.trans (f x).property.2.symm)
  exact ⟨x,Subtype.ext (funext fun i => (heq i (mem_univ i)).symm)⟩

end LogRank.Brouwer
