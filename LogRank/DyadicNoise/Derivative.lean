module
public import LogRank.DyadicNoise.Ratio

/-! Exact directional derivatives at one scale. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

variable {w : Law G} {X : ℝ → G → ℝ} {b : G} {c : ℝ}

lemma Motion.log (h : Motion X w b c) (hw : ∀ x, 0 < w x) (z : G) :
    HasDerivAt (fun t => Real.log (X t z)) (c * velocity w b z / w z) 0 := by
  have hn : X 0 z ≠ 0 := by rw [h.at_zero]; exact (hw z).ne'
  simpa only [h.at_zero] using (h.diff z).log hn

lemma Motion.ent (h : Motion X w b c) (hw : ∀ x, 0 < w x) :
    HasDerivAt (fun t => Raw.ent (X t)) (c * D w b) 0 := by
  have hh := HasDerivAt.fun_sum (u := univ) (A := fun z t => X t z * Real.log (X t z))
    (fun z _ => (h.diff z).mul (h.log hw z))
  convert hh.neg using 1
  · rfl
  simp only [h.at_zero]
  have hv : ∑ z, velocity w b z * Real.log (w z) = -D w b := by
    rw [velocity_test, D_eq, E_sub, E_sub, neg_sub]
  calc
    _ = -(c * ∑ z, velocity w b z * Real.log (w z) + c * ∑ z, velocity w b z) := by
      rw [hv, velocity_sum]
      ring
    _ = _ := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun z _ => ?_
      have hz := hw z
      field_simp

lemma Motion.cost (h : Motion X w b c) (hw : ∀ x, 0 < w x) (a : G) :
    HasDerivAt (fun t => Raw.cost (X t) a) (-(c * decay w a b)) 0 := by
  have hh := HasDerivAt.fun_sum (u := univ)
    (A := fun z t => X t z * (Real.log (X t z) - Real.log (X t (z+a))))
    (fun z _ => (h.diff z).mul ((h.log hw z).sub (h.log hw (z+a))))
  convert hh using 1
  · rfl
  simp only [h.at_zero]
  calc
    _ = c * (∑ z, velocity w b z * (Real.log (w z) - Real.log (w (z+a))) +
      ∑ z, velocity w b z - ∑ z, w z * (velocity w b (z+a) / w (z+a))) := by
      rw [decay_eq hw, numerator hw, denominator hw, velocity_sum]
      ring
    _ = _ := by
      rw [← sum_add_distrib, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      have hz := hw z
      have ha := hw (z+a)
      field_simp
      ring

end LogRank.Dyadic
