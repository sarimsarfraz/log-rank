module
public import LogRank.TangentArity.Average
public import LogRank.TangentArity.Section

/-! Smoothing a partial contraction by independent tilted vectors. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {A I Ω : Type} [Fintype A] [Fintype I] [Fintype Ω] [DecidableEq A] [DecidableEq I]
  {L : ℕ}

lemma meanC_partial_product (p : Law Ω) (T : Finset A) (f : A → Ω → ℂ) :
    meanC (p.samples A) (fun z => ∏ i ∈ T, f i (z i)) =
      ∏ i ∈ T, meanC p (f i) := by
  let g i z := if i ∈ T then f i z else 1
  have hh (z : A → Ω) : ∏ i, g i (z i) = ∏ i ∈ T, f i (z i) := by
    simp only [g,← prod_filter,filter_mem_eq_inter,univ_inter]
  have he (i : A) : meanC p (g i) = if i ∈ T then meanC p (f i) else 1 := by
    by_cases h : i ∈ T <;> simp [g,h,meanC_const]
  simpa only [hh,he,← prod_filter,filter_mem_eq_inter,univ_inter] using meanC_product p g

lemma smooth_mean (f : (A → I) → ℂ) (S : Finset A) (x : Ball I)
    (hL : 0 < L) (y : I → ℂ) :
    meanC ((tilt L x).samples A) (fun z => poly (part f S (point ∘ z)) y) =
      poly (jet f S x.val) y := by
  simp only [part_poly,jet_poly,Function.comp_apply]
  rw [meanC_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [meanC_mul_right,meanC_mul_left,
    meanC_partial_product _ _ (fun i z => point z (a i))]
  simp_rw [tilt_mean x hL]

lemma smooth_kernel (S : Finset A) (a b : A → I) (x : Ball I) (hL : 0 < L) :
    meanC ((tilt L x).samples A) (fun z => kernel S a b (point ∘ z)) =
      ∑ T ∈ Sᶜ.powerset, ((8/(L:ℝ):ℝ):ℂ)^T.card * kernel (S ∪ T) a b (fun _ => x.val) := by
  let v : ℂ := (8/(L:ℝ):ℝ)
  let e i := if a i = b i then (1:ℂ) else 0
  let w i := x.val (a i) * star (x.val (b i))
  have hw (i) : meanC (tilt L x) (fun z => point z (a i) * star (point z (b i))) =
      v * e i + w i := by
    rw [tilt_diag x hL]
    simp [v,e,w,mul_ite,add_comm]
  unfold kernel
  simp only [Function.comp_apply]
  rw [meanC_mul_left,meanC_partial_product _ _ (fun i z =>
    point z (a i) * star (point z (b i)))]
  simp_rw [hw]
  rw [prod_add,mul_sum]
  refine sum_congr rfl fun T hT => ?_
  have hd : Disjoint S T := disjoint_left.mpr fun i hi ht =>
    (mem_compl.mp (mem_powerset.mp hT ht)) hi
  rw [prod_union hd,prod_mul_distrib,prod_const,compl_union,sdiff_eq_inter_compl]
  unfold e v w
  ring

lemma smooth_sq (f : (A → I) → ℂ) (S : Finset A) (x : Ball I) (hL : 0 < L) :
    ((tilt L x).samples A).E (fun z => cnorm (part f S (point ∘ z))^2) =
      ∑ T ∈ Sᶜ.powerset, (8/(L:ℝ))^T.card * cnorm (jet f (S ∪ T) x.val)^2 := by
  apply Complex.ofReal_injective
  rw [← meanC_lift]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow (8/(L:ℝ)),jet]
  simp_rw [part_sq,meanC_sum,meanC_mul_left,smooth_kernel _ _ _ x hL]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end LogRank.TangentArity.Transport

