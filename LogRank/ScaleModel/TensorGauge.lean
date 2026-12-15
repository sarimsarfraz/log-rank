module
public import LogRank.ScaleModel.GroupGauge

/-! Combining whole gauges on tensor products and normalizing the output groups. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


variable {V I : Type} [Fintype V] {R m : ℝ}

def withIdentity (N : Gauge V) : Gauge V where
  J := Option N.J
  E := fun j => Option.elim j V N.E
  ran j := by cases j <;> simp only [Option.elim_some,Option.elim_none] <;> infer_instance
  B j := match j with
  | none => (1 : Mat V)
  | some k => N.B k

lemma withIdentity_op {N : Gauge V} (h : GaugeSize N R m) (hr : 1 ≤ R) :
    GaugeSize (withIdentity N) R (m+1) := by
  constructor
  · change (Fintype.card (Option N.J) : ℝ) ≤ _
    simpa only [Fintype.card_option,Nat.cast_add,Nat.cast_one] using add_le_add_left h.1 1
  · rintro (_|j)
    · exact (Op.one V).mono hr
    · exact h.2 j

lemma withIdentity_adm {N : Gauge V} {v : V → ℝ} (h : N.adm v) :
    ∀ j, vnorm ((withIdentity N).B j *ᵥ v) ≤ 1 := by
  rintro (_|j)
  · change vnorm ((1 : Mat V) *ᵥ v) ≤ 1
    rw [one_mulVec]
    exact h.1
  · exact h.2 j

lemma withIdentity_admC (N : Gauge V) (v : V → ℂ)
    (h : ∀ j, cnorm (opC ((withIdentity N).B j) v) ≤ 1) : N.admC v := by
  refine ⟨?_,fun j => h (some j)⟩
  have he : cnorm (opC (1 : Mat V) v) ≤ 1 := h none
  rwa [opC_one] at he

def readNorm (N : Gauge V) (v : V → ℂ) (j : (withIdentity N).J) :=
  cnorm (opC ((withIdentity N).B j) v)

lemma readNorm_id (N : Gauge V) (v : V → ℂ) : readNorm N v none = cnorm v := by
  change cnorm (opC (1 : Mat V) v) = _
  rw [opC_one]

lemma readNorm_max (N : Gauge V) (v : V → ℂ) :
    ∃ j, ∀ k, readNorm N v k ≤ readNorm N v j := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ (readNorm N v) ⟨none,mem_univ _⟩
  exact ⟨j,fun k => hj k (mem_univ _)⟩

variable [Fintype I] [DecidableEq I] {U : I → Type} [∀ i, Fintype (U i)]

def gaugeTensor (N : ∀ i, Gauge (U i)) : Gauge (∀ i, U i) where
  J := ∀ i, (withIdentity (N i)).J
  E := fun j => ∀ i, (withIdentity (N i)).E (j i)
  B := fun j => tensorMap (fun i => (withIdentity (N i)).B (j i))

lemma gaugeTensor_size {N : ∀ i, Gauge (U i)} (h : ∀ i, GaugeSize (N i) R m) (hr : 1 ≤ R) :
    GaugeSize (gaugeTensor N) (R^Fintype.card I) ((m+1)^Fintype.card I) := by
  have hh (i : I) := withIdentity_op (h i) hr
  constructor
  · change (Fintype.card (∀ i, (withIdentity (N i)).J):ℝ) ≤ _
    rw [Fintype.card_pi, Nat.cast_prod]
    simpa only [prod_const,card_univ] using prod_le_prod₀ (s := univ)
      (f := fun i => (Fintype.card (withIdentity (N i)).J:ℝ)) (g := fun _ => m+1)
      (fun _ _ => by positivity) (fun i _ => (hh i).1)
  · intro j
    let fi (i : I) := (withIdentity (N i)).ran (j i)
    have ht := Op.product (a := fun _ => R) (fun i => (hh i).2 (j i))
    rw [prod_const,card_univ] at ht
    exact ht

lemma gaugeTensor_adm {N : ∀ i, Gauge (U i)} {v : ∀ i, U i → ℝ}
    (h : ∀ i, (N i).adm (v i)) : (gaugeTensor N).adm (product v) := by
  refine ⟨product_unit (fun i => (h i).1),?_⟩
  intro j
  let fi (i : I) := (withIdentity (N i)).ran (j i)
  have ht := product_unit (fun i => withIdentity_adm (h i) (j i))
  rw [← tensorMap_apply] at ht
  exact ht

lemma gaugeTensor_choose {N : ∀ i, Gauge (U i)} {v : ∀ i, U i → ℂ}
    (h : (gaugeTensor N).admC (product v)) (j : ∀ i, (withIdentity (N i)).J) :
    ∏ i, readNorm (N i) (v i) (j i) ≤ 1 := by
  let B := fun i => (withIdentity (N i)).B (j i)
  have ht : cnorm ((tensorMap B).map Complex.ofReal *ᵥ product v) ≤ 1 := h.2 j
  rw [← ctensor_real,ctensor_apply,cproduct_norm] at ht
  exact ht

omit [∀ i, Fintype (U i)] [DecidableEq I] in
lemma product_scale (v : ∀ i, U i → ℂ) (c : I → ℝ) :
    product (fun i => (c i:ℂ) • v i) = ((∏ i, c i : ℝ):ℂ) • product v := by
  funext x
  simp only [product, Pi.smul_apply, smul_eq_mul, Complex.ofReal_prod, prod_mul_distrib]

lemma spread_factor (r : I → ℝ) (hn : ∀ i, 0 ≤ r i) (hr : ∏ i, r i ≤ 1) :
    ∃ c : I → ℝ, (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧ ∏ i, c i = ∏ i, r i := by
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨fun _ => 1, fun _ => ⟨zero_le_one,le_rfl⟩,by simp⟩
  | inr h =>
    obtain ⟨i⟩ := h
    refine ⟨fun j => if j=i then ∏ i, r i else 1, fun j => ?_, ?_⟩
    · dsimp only
      split
      · exact ⟨prod_nonneg (fun i _ => hn i), hr⟩
      · exact ⟨zero_le_one,le_rfl⟩
    · rw [prod_ite_eq' _ i (fun _ => ∏ i, r i),ite_eq_left (mem_univ _)]


lemma gaugeTensor_admC {N : ∀ i, Gauge (U i)} {v : ∀ i, U i → ℂ}
    (h : (gaugeTensor N).admC (product v)) :
    ∃ c : I → ℝ, (∀ i, 0 ≤ c i ∧ (N i).admC ((c i:ℂ) • v i)) ∧
      product (fun i => (c i:ℂ) • v i) = product v := by
  choose j hj using fun i => readNorm_max (N i) (v i)
  let r := fun i => readNorm (N i) (v i) (j i)
  have hn (i : I) : 0 ≤ r i := cnorm_nn _
  have hr : ∏ i, r i ≤ 1 := gaugeTensor_choose h j
  by_cases he : ∏ i, r i = 0
  · have hv : product v = 0 := by
      rw [← cnorm_eq_zero, cproduct_norm]
      refine le_antisymm (he ▸ ?_) (prod_nonneg fun _ _ => cnorm_nn _)
      exact prod_le_prod₀ (fun i _ => cnorm_nn _) (fun i _ =>
        (readNorm_id _ _).symm.le.trans (hj i none))
    refine ⟨fun _ => 0,fun i => ⟨le_rfl,?_⟩,?_⟩
    · simpa only [Complex.ofReal_zero,zero_smul] using gauge_zero (N i)
    · rw [product_scale,hv,smul_zero]
  obtain ⟨c,hc,hcr⟩ := spread_factor r hn hr
  have hp (i : I) := (hn i).lt_of_ne (prod_ne_zero_iff.mp he i (mem_univ i)).symm
  refine ⟨fun i => c i / r i,fun i => ⟨div_nonneg (hc i).1 (hn i),?_⟩,?_⟩
  · apply withIdentity_admC
    intro k
    rw [opC_smul,cnorm_real_smul,abs_of_nonneg (div_nonneg (hc i).1 (hn i))]
    calc
      _ ≤ (c i / r i) * r i :=
        mul_le_mul_of_nonneg_left (hj i k) (div_nonneg (hc i).1 (hn i))
      _ ≤ 1 := by rw [div_mul_cancel₀ _ (hp i).ne']; exact (hc i).2
  · rw [product_scale,prod_div_distrib,hcr,div_self he,Complex.ofReal_one,one_smul]

end LogRank.ScaleModel
