module
public import LogRank.Brouwer.Simplex

/-! Fixed points of continuous self-maps of nonempty compact convex sets over the reals. -/
@[expose] public section
noncomputable section
namespace LogRank.Brouwer
open Finset
open scoped Classical


variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
  [Fintype I]

omit [NormedSpace ℝ E] in
/-- Normalize continuous weights supported on a finite cover by open balls. -/
theorem weights {ε : ℝ} (p : I → K) (hp : ∀ x : K, ∃ i, dist x (p i) < ε) :
    ∃ w : K → simplex I, Continuous w ∧
      ∀ x i, ε ≤ dist x (p i) → (w x).val i = 0 := by
  let a (x : K) (i : I) := max 0 (ε - dist x (p i))
  let b (x : K) := ∑ i, a x i
  have ha (x i) : 0 ≤ a x i := le_max_left _ _
  have hb (x) : 0 < b x := by
    obtain ⟨i,hi⟩ := hp x
    exact (lt_of_lt_of_le (sub_pos.mpr hi) (le_max_right _ _)).trans_le
      (single_le_sum (s := univ) (f := a x) (fun j _ => ha x j) (mem_univ i))
  have hac (i : I) : Continuous (fun x => a x i) :=
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hbc : Continuous b := continuous_finsetSum _ fun i _ => hac i
  have hmem (x : K) : (fun i => a x i / b x) ∈ simplex I := by
    refine ⟨fun i => div_nonneg (ha x i) (hb x).le,?_⟩
    simp only [div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ (hb x).ne'
  refine ⟨fun x => ⟨_,hmem x⟩,Continuous.subtype_mk (continuous_pi fun i =>
    (hac i).div hbc fun x => (hb x).ne') _,?_⟩
  intro x i he
  change a x i / b x = 0
  rw [show a x i = 0 from max_eq_left (sub_nonpos.mpr he),zero_div]

theorem approximate [Nonempty I] (hc : Convex ℝ K) (f : K → K) (hf : Continuous f)
    {ε : ℝ} (p : I → K) (hp : ∀ x : K, ∃ i, dist x (p i) < ε) :
    ∃ x, dist (f x) x ≤ ε := by
  obtain ⟨w,hw,hzero⟩ := weights p hp
  let b : simplex I → K := fun u => ⟨∑ i, u.val i • (p i).val,
    hc.sum_mem (fun i _ => u.property.1 i) u.property.2 (fun i _ => (p i).property)⟩
  have hb : Continuous b := Continuous.subtype_mk (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const) _
  obtain ⟨u,hu⟩ := simplex_fixed (fun u => w (f (b u))) (hw.comp (hf.comp hb))
  let y := f (b u)
  refine ⟨b u,?_⟩
  change dist y (b u) ≤ ε
  have hh (i : I) : ‖u.val i • (y.val - (p i).val)‖ ≤ u.val i * ε := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (u.property.1 i),← dist_eq_norm]
    by_cases hi : dist y (p i) < ε
    · exact mul_le_mul_of_nonneg_left hi.le (u.property.1 i)
    have hz : u.val i = 0 := by rw [← hu]; exact hzero y i (le_of_not_gt hi)
    rw [hz,zero_mul,zero_mul]
  have he : y.val - (b u).val = ∑ i, u.val i • (y.val - (p i).val) := by
    simp only [smul_sub,sum_sub_distrib,← sum_smul,u.property.2,one_smul,b]
  rw [Subtype.dist_eq,dist_eq_norm,he]
  refine (norm_sum_le ..).trans ((sum_le_sum fun i _ => hh i).trans_eq ?_)
  rw [← sum_mul,u.property.2,one_mul]

/-- The Schauder fixed-point theorem for a compact convex domain in a normed space. -/
theorem fixed_point (hK : IsCompact K) (hc : Convex ℝ K) (hn : K.Nonempty)
    (f : K → K) (hf : Continuous f) : ∃ x, f x = x := by
  have : Nonempty K := hn.to_subtype
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have h (ε : ℝ) (he : 0 < ε) : ∃ x, dist (f x) x ≤ ε := by
    obtain ⟨T,hT,ht⟩ := net (E := K) he
    have : Nonempty ↥T := nonempty_coe_sort.mpr hT
    exact approximate hc f hf (fun i : ↥T => i.val) ht
  obtain ⟨x,hx⟩ := compact_zero _ (hf.dist continuous_id) h
  exact ⟨x,dist_eq_zero.mp (hx.antisymm dist_nonneg)⟩

theorem fixed_point_on (hK : IsCompact K) (hc : Convex ℝ K) (hn : K.Nonempty)
    (f : E → E) (hf : ContinuousOn f K) (hm : Set.MapsTo f K K) :
    ∃ x ∈ K, f x = x := by
  obtain ⟨x,hx⟩ := fixed_point hK hc hn _ (hf.mapsToRestrict hm)
  exact ⟨x,x.property,congrArg Subtype.val hx⟩

end LogRank.Brouwer
