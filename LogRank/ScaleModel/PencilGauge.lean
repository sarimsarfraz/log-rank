module
public import LogRank.ScaleModel.Gauge

/-! Turning a finite pencil cover into a gauge on its entire input. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts
variable {U V Z : Type} [Fintype U] [Fintype V] [Fintype Z]
  {H K D R a C M : ℝ} {L : ℕ}

def fixRight (U : Type) (v : V → ℝ) : Matrix (U × V) U ℝ :=
  Matrix.of fun i j => if i.1 = j then v i.2 else 0

omit [Fintype V] in
lemma fixRight_apply (u : U → ℝ) (v : V → ℝ) :
    fixRight U v *ᵥ u = prodVec u v := by
  funext i
  simp [fixRight,mulVec_apply,dotProduct,prodVec,mul_comm]

omit [Fintype V] in
lemma fixRight_applyC (u : U → ℂ) (v : V → ℝ) :
    opC (fixRight U v) u = pair u (lift v) := by
  funext i
  simp [opC,fixRight,mulVec_apply,dotProduct,pair,lift,mul_comm,apply_ite Complex.ofReal]

lemma fixRight_op {v : V → ℝ} (hv : vnorm v ≤ 1) (U : Type) [Fintype U] :
    Op (fixRight U v) 1 := by
  refine ⟨zero_le_one,fun u => ?_⟩
  rw [fixRight_apply, one_mul, vnorm_prod]
  exact mul_le_of_le_one_right (vnorm_nn _) hv

/-- The tested pencil bound, before and after the complex product extraction. -/
structure TestsPencil (N : Gauge U) (A : Matrix Z (U × V) ℝ) (H M : ℝ) : Prop where
  actual : ∀ u, vnorm u ≤ 1 → Op (slice A u) H → N.adm u
  accepted : ∀ u, N.admC u → COp (cslice A u) (M*H)

lemma TestsPencil.real {N : Gauge U} {A : Matrix Z (U × V) ℝ}
    (h : TestsPencil N A H M) {u : U → ℝ} (hu : N.adm u) : Op (slice A u) (M*H) := by
  have hc := h.accepted _ (gauge_lift.mpr hu)
  rw [cslice_lift] at hc
  exact gauge_real_op hc

lemma pencil_gauge (hcov : Cover C L) (hK : 2 ≤ K) (hD : 1 ≤ D) (hR : 4 ≤ R)
    (ha : 0 < a) (ha' : a ≤ 1) (hlarge : (2+D+1/a+log (2*R))^L ≤ log K)
    (hU : (Fintype.card U:ℝ) ≤ K^D) (hV : (Fintype.card V:ℝ) ≤ K^D)
    (hZ : (Fintype.card Z:ℝ) ≤ K^D) {A : Matrix Z (U × V) ℝ} (hA : Op A R)
    (hH : 1 ≤ H) :
    ∃ N : Gauge U, GaugeSize N R (exp (K^a)) ∧ TestsPencil N A H (multiplier C D a) := by
  have hHp := zero_lt_one.trans_le hH
  obtain ⟨s,hs,hv,h⟩ := hcov hK hD hR ha ha' hlarge hU hV hZ _ (hA.divide hH).bound
  let N : Gauge U := {
    J := s
    E := fun _ => Z
    B := fun j => (H⁻¹ • A) * fixRight U j.val
  }
  refine ⟨N,⟨?_,fun j : s => (hA.divide hH).on_right (fixRight_op (hv _ j.property) U)⟩,
    ⟨?_,?_⟩⟩
  · change (Fintype.card s:ℝ) ≤ _
    rwa [Fintype.card_coe]
  · intro u hu hslice
    refine ⟨hu,fun j : s => ?_⟩
    change vnorm (((H⁻¹ • A) * fixRight U j.val) *ᵥ u) ≤ 1
    rw [← mulVec_mulVec, fixRight_apply, smul_mulVec, vnorm_scale, ← slice_apply,
      abs_of_pos (inv_pos.mpr hHp),inv_mul_le_iff₀ hHp]
    exact hslice.eval (hv _ j.property)
  · intro u hu
    have hc (v : V → ℝ) (hvs : v ∈ s) :
        cnorm ((H⁻¹ • A).map Complex.ofReal *ᵥ productPair u (lift v)) ≤ 4 := by
      have ht : cnorm (opC ((H⁻¹ • A) * fixRight U v) u) ≤ 1 := hu.2 ⟨v,hvs⟩
      rw [opC_mul, fixRight_applyC] at ht
      exact ht.trans (by norm_num)
    refine ⟨mul_nonneg (exp_pos _).le hHp.le, fun v => ?_⟩
    have ht : cnorm (opC (H⁻¹ • A) (pair u v)) ≤ multiplier C D a * cnorm v :=
      h u hu.1 hc v
    rw [opC_scale, cnorm_real_smul, abs_of_pos (inv_pos.mpr hHp), inv_mul_le_iff₀ hHp] at ht
    rw [cslice_apply, mul_comm _ H, mul_assoc]
    exact ht

end LogRank.ScaleModel
