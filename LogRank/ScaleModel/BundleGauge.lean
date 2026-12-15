module
public import LogRank.ScaleModel.Bundle

/-! The product gauge for low factors and the resulting real and complex observations. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts
namespace Channel
variable {X I Z V U : Type} [Fintype X] [Fintype I] [DecidableEq I] [Fintype Z]
  [Fintype U] [Fintype V] {p : ℕ} {P S B M R m K : ℝ} {μ : Law X}
  {T : I → Channel Z p} {N : ∀ i, Gauge (T i).Low}

def lowGauge (T : I → Channel Z p) (N : ∀ i, Gauge (T i).Low) : Gauge (∀ a, Slot T a) :=
  gaugePull (gaugeTensor N) (bundle T)

omit [Fintype Z] in
lemma lowGauge_size (h : ∀ i, GaugeSize (N i) R m) (hr : 1 ≤ R) :
    GaugeSize (lowGauge T N) (R^Fintype.card I) ((m+1)^Fintype.card I) := by
  simpa only [lowGauge,mul_one] using
    gaugePull_size (gaugeTensor_size h hr) (bundle_op T)

lemma lowGauge_adm (h : ∀ i, TestsGroup (N i) (T i).coeff P S B M)
    {u : ∀ i, (T i).U → ℝ} {g : ∀ i, (T i).J → ℝ}
    (hu : ∀ i, vnorm (u i) ≤ 1) (hg : ∀ i, vnorm (g i) ≤ 1)
    (hc : ∀ i, Caps (T i).coeff (u i) P S)
    (hv : ∀ i, Op (slice (T i).matrix (prodVec (power p (u i)) (g i))) B) :
    (lowGauge T N).adm (product (actualSlots T u g)) := by
  apply gaugePull_adm (product_unit (actualSlots_unit hu hg))
  rw [bundle_apply,grouped_actual]
  exact gaugeTensor_adm (fun i => (h i).actual _ _ (hu i) (hg i) (hc i) (hv i))

lemma lowGauge_admC (h : ∀ i, TestsGroup (N i) (T i).coeff P S B M)
    {u : ∀ a, Slot T a → ℂ} (ha : (lowGauge T N).admC (product u)) :
    ∃ g : ∀ i, (T i).Low → ℂ, (∀ i, (T i).tested (M*P) S (M*B) (g i)) ∧
      opC (bundle T) (product u) = product g := by
  have ht := gaugePull_admC (bundle_op T) ha
  rw [bundle_applyC] at ht
  obtain ⟨c,hc,he⟩ := gaugeTensor_admC ht
  refine ⟨_,?_,(bundle_applyC _ _).trans he.symm⟩
  exact fun i => (h i).accepted _ (hc i).2 ((groupedLow_pure _ _ _).scale (hc i).1)

lemma lowGauge_choose (h : ∀ i, TestsGroup (N i) (T i).coeff P S B M)
    {t : X → ∀ a, Slot T a → ℂ}
    (ha : ∀ x, 0 < μ x → (lowGauge T N).admC (product (t x))) :
    ∃ g : X → ∀ i, (T i).Low → ℂ,
      (∀ x, 0 < μ x → ∀ i, (T i).tested (M*P) S (M*B) (g x i)) ∧
      ∀ x, opC (bundle T) (product (t x)) = product (g x) := by
  have hh (x : X) : ∃ v : ∀ i, (T i).Low → ℂ,
      (0 < μ x → ∀ i, (T i).tested (M*P) S (M*B) (v i)) ∧
      opC (bundle T) (product (t x)) = product v := by
    by_cases hx : 0 < μ x
    · obtain ⟨v,hv,he⟩ := lowGauge_admC h (ha x hx)
      exact ⟨v,fun _ => hv,he⟩
    · exact ⟨_,fun hx' => False.elim (hx hx'),bundle_applyC T _⟩
  choose g hg he using hh
  exact ⟨g,hg,he⟩

omit [Fintype Z] in
lemma bundle_stable {t : X → ∀ a, Slot T a → ℂ} {g : X → ∀ i, (T i).Low → ℂ}
    (h : Stable μ K (fun x => product (t x)))
    (he : ∀ x, opC (bundle T) (product (t x)) = product (g x)) :
    Stable μ K (fun x => product (g x)) := by
  intro ν hn
  have hh := (bundle_op T).lift.eval (h ν hn)
  rw [one_mul,Matrix.mulVec_sub,cmean_map,cmean_map] at hh
  simp only [← he,opC]
  exact hh

def flat (T : I → Channel Z p) :
    Matrix (I → Z) ((∀ i, (T i).H) × (∀ a, Slot T a)) ℝ :=
  joint T * ((1 : Mat (∀ i, (T i).H)) ⊗ₖ bundle T)

lemma flat_op (h : ∀ i, Op (T i).matrix R) : Op (flat T) (R^Fintype.card I) := by
  apply (joint_op h).on_right
  simpa only [one_mul] using (Op.one (∀ i, (T i).H)).kron (bundle_op T)

omit [Fintype Z] in
lemma flat_apply (T : I → Channel Z p)
    (w : ∀ i, (T i).H → ℝ) (u : ∀ i, (T i).U → ℝ) (g : ∀ i, (T i).J → ℝ) :
    flat T *ᵥ prodVec (product w) (product (actualSlots T u g)) =
      product (fun i => slice (T i).matrix (prodVec (power p (u i)) (g i)) *ᵥ w i) := by
  rw [flat,← mulVec_mulVec,kron_prodVec,one_mulVec,bundle_apply,grouped_actual,joint_apply]

omit [Fintype Z] in
lemma flat_applyC (T : I → Channel Z p)
    (w : (∀ i, (T i).H) → ℂ) (t : (∀ a, Slot T a) → ℂ) :
    opC (flat T) (productPair w t) = opC (joint T) (pair w (opC (bundle T) t)) := by
  change opC (flat T) (pair w t) = _
  rw [flat,opC_mul,opC_kron,opC_one]

end Channel
end LogRank.ScaleModel
