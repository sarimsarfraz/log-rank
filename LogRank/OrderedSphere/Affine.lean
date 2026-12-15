module
public import LogRank.OrderedSphere.Spec
public import LogRank.OrderedSphere.Minor
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Affine independence detected by affine observations

Taking the constant functional and the linear ones recovers both
conditions on an affine dependence. A nonzero determinant of size k
therefore detects an independent tuple, with only degree-one probes.
-/
@[expose] public section
noncomputable section
namespace LogRank.Ordered.Sphere
open Finset
open scoped Classical RealInnerProductSpace

variable {X Y : Type}

variable {E : Type} [AddCommGroup E] [Module ℝ E] {k : ℕ}

lemma pair (z : Fin 2 → E) : affine E 2 z ↔ z 0 ≠ z 1 := by
  constructor
  · exact fun h => h.injective.ne (by decide)
  intro h
  have he : ![z 0,z 1] = z := by funext i; fin_cases i <;> rfl
  exact he ▸ affineIndependent_of_ne ℝ h

lemma shift (z : Fin k → E) (a : E) :
    affine E k (fun i => z i - a) ↔ affine E k z := by
  have he : (fun i => z i - a) = (AffineEquiv.constVAdd ℝ E (-a)) ∘ z := by
    funext i
    change z i - a = -a + z i
    rw [sub_eq_add_neg,add_comm]
  rw [he]
  exact (AffineEquiv.constVAdd ℝ E (-a)).affineIndependent_iff

def lift (x : E) (p : Probe E) := observe p x

lemma dependence (z : Fin k → E) (w : Fin k → ℝ) :
    (∑ i, w i • lift (z i)) = 0 ↔
      (∑ i, w i) = 0 ∧ (∑ i, w i • z i) = 0 := by
  constructor
  · intro h
    have hw : (∑ i, w i) = 0 := by
      simpa [sum_apply,lift,observe] using congrFun h ((0,1) : Probe E)
    refine ⟨hw,?_⟩
    by_contra hn
    obtain ⟨u,hu⟩ := Module.Projective.exists_dual_ne_zero ℝ hn
    apply hu
    simpa [sum_apply,lift,observe] using congrFun h ((u,0) : Probe E)
  rintro ⟨hw,hz⟩
  funext p
  have hh := congrArg p.1 hz
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at hh
  simp [lift,observe,mul_add,sum_add_distrib,← sum_mul,hw,hh]

lemma independent (z : Fin k → E) :
    affine E k z ↔ LinearIndependent ℝ (fun i => lift (z i)) := by
  rw [affine,affineIndependent_iff_of_fintype,Fintype.linearIndependent_iff]
  constructor
  · intro h w hw
    obtain ⟨h₁,h₂⟩ := (dependence z w).mp hw
    exact h w h₁ ((weightedVSub_eq_linear_combination _ h₁).trans h₂)
  intro h w h₁ h₂
  rw [weightedVSub_eq_linear_combination _ h₁] at h₂
  exact h w ((dependence z w).mpr ⟨h₁,h₂⟩)

theorem polynomial (E : Type) [AddCommGroup E] [Module ℝ E] : PolynomialTest (affine E) := by
  intro k hk
  refine ⟨1,by omega,fun z => ?_⟩
  rw [independent,exists_minor]
  constructor
  · rintro ⟨σ,hσ⟩
    refine ⟨fun i _ => σ i,?_⟩
    simpa [evaluated,lift] using hσ
  rintro ⟨p,hp⟩
  refine ⟨fun i => p i 0,?_⟩
  simpa [evaluated,lift] using hp

end LogRank.Ordered.Sphere
