module

public import LogRank.GroupFusion.Charge
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The weighted sum of coefficient vectors on a regular pair fiber
controls its conditional tensor mean in any isometric coordinates. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.GroupFusion

open Parent TensorTest

variable {A M J V : Type} [Fintype A] [AddCommMonoid M] [Fintype J]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  (key : A → M) (regular : A → A → Prop) {p : A → ℝ} {a b : A}

/-- The unnormalized weighted sum at a single key. -/
def fiberVector (p : A → ℝ) (r : M) (W : A × A → V) : V :=
  ∑ e : A × A, (fiberWeight key p regular r e.1 e.2 : ℂ) • W e

lemma fiberVector_norm (hp : IsLaw p) (r : M) (W : A × A → V)
    (hw : ∀ e, fiberWeight key p regular r e.1 e.2 ≠ 0 → ‖W e‖ = 1) :
    ‖fiberVector key regular p r W‖ ≤ fiberMass key p regular r := by
  calc
    _ ≤ ∑ e : A × A, ‖(fiberWeight key p regular r e.1 e.2 : ℂ) • W e‖ :=
      norm_sum_le _ _
    _ = ∑ e : A × A, fiberWeight key p regular r e.1 e.2 := by
      refine sum_congr rfl fun e _ => ?_
      by_cases he : fiberWeight key p regular r e.1 e.2 = 0
      · simp [he]
      rw [norm_smul, hw e he, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (fiberWeight_nn key regular hp _ _ _)]
    _ = _ := Fintype.sum_prod_type _

lemma reference_vector (p : A → ℝ) (hr : regular a b) (W : A × A → V) :
    (∑ e, (joint (reference key p regular a b) e : ℂ) • W e) =
      (((fiberMass key p regular (key a + key b))⁻¹ : ℝ) : ℂ) • fiberVector key regular p (key a + key b) W := by
  simp only [joint, reference, ite_eq_left hr, fiberVector, smul_sum]
  exact sum_congr rfl fun e _ => by rw [div_eq_mul_inv, mul_comm, Complex.ofReal_mul,
    mul_smul]

/-- The energy of the transported mean is the squared norm of the mean
before changing coordinates. Agreement of the tensors is needed only
on the support of the weights. -/
lemma mean_energy {B : Type} [Fintype B] (q : B → ℝ) (W : B → V)
    (F : V →ₗᵢ[ℂ] EuclideanSpace ℂ J) (T : B → J → ℂ)
    (ht : ∀ e, q e ≠ 0 → T e = (F (W e)).ofLp) :
    energy (tensorMean q T) = ‖∑ e, (q e : ℂ) • W e‖ ^ 2 := by
  rw [← F.norm_map, EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun j _ => ?_
  let L := (PiLp.projₗ 2 (fun _ : J => ℂ) j : EuclideanSpace ℂ J →ₗ[ℂ] ℂ).comp F.toLinearMap
  have he : tensorMean q T j = L (∑ e, (q e : ℂ) • W e) := by
    rw [map_sum]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : q e = 0
    · simp [h]
    simp only [map_smul, ht e h, Complex.real_smul]
    rfl
  rw [he]
  rfl

lemma reference_energy (hp : IsLaw p) (hr : regular a b) (W : A × A → V)
    (F : V →ₗᵢ[ℂ] EuclideanSpace ℂ J) (T : A × A → J → ℂ)
    (hw : ∀ e, fiberWeight key p regular (key a + key b) e.1 e.2 ≠ 0 → ‖W e‖ = 1)
    (ht : ∀ e, reference key p regular a b e.1 e.2 ≠ 0 → T e = (F (W e)).ofLp) :
    energy (tensorMean (joint (reference key p regular a b)) T) ≤
      ‖fiberVector key regular p (key a + key b) W‖ / fiberMass key p regular (key a + key b) := by
  have hn := fiberMass_nn key regular hp (key a + key b)
  rw [mean_energy (joint (reference key p regular a b)) W F _ ht, reference_vector key regular p hr, norm_smul, Complex.norm_real,
    Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hn), mul_comm, ← div_eq_mul_inv, sq]
  exact mul_le_of_le_one_right (div_nonneg (norm_nonneg _) hn)
    (div_le_one_of_le₀ (fiberVector_norm key regular hp _ W hw) hn)

/-- A concrete sufficient condition for a row of the phase operation.
The charge is the unnormalized fiber norm divided by its mass. -/
lemma ready_of_isometry (hp : IsLaw p) (hr : regular a b) (ha : 0 < p a) (hb : 0 < p b)
    {α u : ℝ} (P : Probe J) (H : P.Ω → Prop) (x : P.Ω → ℂ)
    (W : A × A → V) (F : V →ₗᵢ[ℂ] EuclideanSpace ℂ J) (T : A × A → J → ℂ)
    (htest : Good P (u ^ 2) (α / 8))
    (hmass : α ≤ avg P.p (fun ω => mark (H ω))) (hx : ∀ ω, H ω → x ω ≠ 0)
    (hw : ∀ e, fiberWeight key p regular (key a + key b) e.1 e.2 ≠ 0 → ‖W e‖ = 1)
    (ht : ∀ e, reference key p regular a b e.1 e.2 ≠ 0 → T e = (F (W e)).ofLp) :
    Ready (joint (reference key p regular a b)) P H x T α u
      (‖fiberVector key regular p (key a + key b) W‖ / fiberMass key p regular (key a + key b)) := by
  refine ⟨reference_law key regular hp hr ha hb, htest, hmass, hx, ?_,
    reference_energy key regular hp hr W F T hw ht⟩
  intro e he
  have hn : fiberWeight key p regular (key a + key b) e.1 e.2 ≠ 0 := by
    intro hz
    simp [joint, reference, hr, hz] at he
  rw [ht e he, energy, ← EuclideanSpace.norm_sq_eq, F.norm_map, hw e hn, one_pow]

end LogRank.GroupFusion
