module
public import LogRank.SongZhang.Fit

/-! The mixed test implies the small inverse trace needed for recursive prediction. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]

lemma dual_bounds {Z B : Mat ι} (hz : Z.PosSemidef) (ht : Z.trace = 1)
    (σ : ι → ℝ) (hσ : ∀ i, 0 < σ i) (hs : ∑ i, (σ i)^2 = 1)
    (he : hs2 ((Z-B)*diagInv σ) ≤ 1/100) :
    9/10 ≤ B.trace ∧ ∀ H : Mat ι, Small H → |(H * B).trace| ≤ 2 := by
  have h (H : Mat ι) (hH : Small H) : |(H * (Z-B)).trace| ≤ 1/10 := by
    have t := (trace_error (Z := Z) (B := B) σ hσ hs hH).trans he
    nlinarith [sq_abs (H * (Z-B)).trace]
  refine ⟨?_,fun H hH => ?_⟩
  · have t := h 1 (fun v => by rw [one_mulVec])
    rw [Matrix.one_mul,trace_sub,ht] at t
    linarith [(abs_le.mp t).2]
  have h₁ := trace_contraction hz hH
  have h₂ := h H hH
  rw [ht] at h₁
  rw [Matrix.mul_sub,trace_sub] at h₂
  rw [abs_le] at *
  constructor <;> linarith

lemma light_bounds {B : Mat ι} {σ : ι → ℝ} {w z : ℝ}
    (hw : 1 ≤ w) (hd : (Fintype.card ι:ℝ) ≤ w^2) (hz : 10^8*w ≤ z)
    (h₁ : hs2 B ≤ 4*z⁻¹) (h₂ : hs2 (B*diagInv σ) ≤ (2*Fintype.card ι+2)*z⁻¹) :
    4*w * hs2 B ≤ 1/10^5 ∧ (∑ i, ∑ j, (B i j)^2 / σ j) ≤ 1/10^5 := by
  have hw' : 0 < w := by linarith
  have hz' : 0 < z := by linarith
  have h : w*z⁻¹ ≤ 1/10^8 := by
    rw [← div_eq_mul_inv]
    field_simp
    linarith
  have h₃ := mul_le_mul_of_nonneg_left h₁ hw'.le
  constructor
  · linarith
  have h₄ : (2*Fintype.card ι+2:ℝ)*z⁻¹ ≤ 4*w^2*z⁻¹ :=
    mul_le_mul_of_nonneg_right (by nlinarith) (inv_nonneg.mpr hz'.le)
  apply le_of_mul_le_mul_left _ (show 0 < 2*w by positivity)
  refine (energy_le B σ w).trans ?_
  linarith [mul_le_mul_of_nonneg_left h₃ hw'.le,mul_le_mul_of_nonneg_left h hw'.le]

lemma last_bound {x w z k d : ℝ} (hw : 1 ≤ w) (hk : 1 ≤ k) (h : k*x ≤ z⁻¹)
    (hd : 0 ≤ d) (hdk : d ≤ k*w) (hz : 10^8*w ≤ z) : d*x ≤ 1/10^5 := by
  have hk' : 0 < k := by linarith
  have hz' : 0 < z := by linarith
  have h₁ := mul_le_mul_of_nonneg_left h hd
  have h₂ := mul_le_mul_of_nonneg_right hdk (inv_nonneg.mpr hz'.le)
  have ht : w * z⁻¹ ≤ 1/10^8 := by
    rw [← div_eq_mul_inv]
    field_simp
    linarith
  apply le_of_mul_le_mul_left _ hk'
  linarith [mul_le_mul_of_nonneg_left ht hk'.le]

lemma first_trace (m : Model X ι) (σ : ι → ℝ) (u : X → ι → ℝ) (Q : State ι)
    (x : X) {w : ℝ} (hw : 1 ≤ w)
    (hσ : ∀ i, 0 < σ i) (hs : ∑ i, (σ i)^2 = 1)
    (hd : (Fintype.card ι:ℝ) ≤ w^2) (hdk : (Fintype.card ι:ℝ) ≤ m.k*w)
    (ha : m.a = difference σ u x) (hR : m.R = diagInv σ * diagInv σ)
    (hJ : Dom (diagInv σ * Q.A * diagInv σ) m.W)
    (hD : Dom m.R ((Fintype.card ι:ℝ) • m.W))
    (hn : ¬Bad u σ (4*w) Q x) :
    ((m.F 1)⁻¹).trace ≤ 10^8*w := by
  by_contra! h
  let z := ((m.F 1)⁻¹).trace
  have hz : 100 ≤ z := by unfold z; linarith
  obtain ⟨Z,c,hzc,ht,hb,hd',he,hk⟩ :=
    m.caps σ _ hR hJ hD (show 0 < z by linarith)
  rw [ha] at hb hd' he hk
  have h₀ : z⁻¹ ≤ 1/100 := by
    have hz' : 0 < z := by linarith
    field_simp
    linarith
  obtain ⟨h₁,h₂⟩ := dual_bounds hzc ht σ hσ hs (he.trans h₀)
  obtain ⟨h₃,h₄⟩ := light_bounds hw hd h.le hb hd'
  apply hn
  refine ⟨c,h₁,h₂,h₃,h₄,?_⟩
  have h₅ := last_bound hw m.hk hk (Nat.cast_nonneg _) hdk h.le
  simpa only [Matrix.mul_assoc] using h₅

end LogRank.SongZhang.Gram
