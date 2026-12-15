module
public import LogRank.PPTHilbert.Basic

/-!
# Three mutually orthogonal translates

A cyclically invariant tensor has equal inner products against the three
cyclic translates of a vector. When these translates are orthogonal, the
sum gives a factor of three in the squared Cauchy–Schwarz bound.
-/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H : Type} [Fintype H]

def sqSum (v : H → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

def bracket (u v : H → ℂ) : ℂ := ∑ i, conj (u i) * v i

lemma sqSum_nn (v : H → ℂ) : 0 ≤ sqSum v := by unfold sqSum; positivity

lemma bracket_self (v : H → ℂ) : bracket v v = (sqSum v : ℂ) := by
  simp only [bracket, sqSum, Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, mul_comm]

lemma bracket_norm (v : H → ℂ) : ‖bracket v v‖ = sqSum v := by
  rw [bracket_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sqSum_nn v)]

lemma bracket_flip (v w : H → ℂ) : bracket w v = conj (bracket v w) := by
  simp [bracket, mul_comm]

lemma bracket_cs (v w : H → ℂ) : ‖bracket v w‖ ^ 2 ≤ sqSum v * sqSum w := scalar_cs v w

lemma bracket_add_left (u v w : H → ℂ) : bracket (u + v) w = bracket u w + bracket v w := by
  simp [bracket, add_mul, sum_add_distrib]

lemma bracket_add_right (u v w : H → ℂ) : bracket u (v + w) = bracket u v + bracket u w := by
  simp [bracket, mul_add, sum_add_distrib]

lemma bracket_perm (u v : H → ℂ) (e : Perm H) :
    bracket (u ∘ e) (v ∘ e) = bracket u v := Equiv.sum_comp e (fun i => conj (u i) * v i)

lemma cyclic_cs (u w : H → ℂ) (e : Perm H) (hc : ∀ i, e (e (e i)) = i)
    (hu : bracket u (u ∘ e) = 0) (hw : w ∘ e = w) :
    3 * ‖bracket u w‖ ^ 2 ≤ sqSum u * sqSum w := by
  let v := u ∘ e
  let z := v ∘ e
  have he : z ∘ e = u := funext fun i => congrArg u (hc i)
  have hsv : bracket v v = bracket u u := bracket_perm _ _ _
  have hsz : bracket z z = bracket u u := (bracket_perm _ _ _).trans hsv
  have huv : bracket u v = 0 := hu
  have hvz : bracket v z = 0 := (bracket_perm _ _ _).trans huv
  have hzu : bracket z u = 0 := by rw [← he, bracket_perm, hvz]
  have hvu : bracket v u = 0 := by rw [bracket_flip, huv, map_zero]
  have huz : bracket u z = 0 := by rw [bracket_flip, hzu, map_zero]
  have hzv : bracket z v = 0 := by rw [bracket_flip, hvz, map_zero]
  have hv : bracket v w = bracket u w := by simpa only [hw] using bracket_perm u w e
  have hz : bracket z w = bracket u w := by
    exact (show bracket z w = bracket v w by simpa only [hw] using bracket_perm v w e).trans hv
  have hs : sqSum (u + v + z) = 3 * sqSum u := by
    apply Complex.ofReal_injective
    rw [← bracket_self, Complex.ofReal_mul, ← bracket_self, Complex.ofReal_ofNat]
    simp only [bracket_add_left, bracket_add_right, hsv, hsz, huv, hvz, hzu, hvu, huz, hzv]
    ring
  have he' : bracket (u + v + z) w = 3 * bracket u w := by
    rw [bracket_add_left, bracket_add_left, hv, hz]
    ring
  have hcs := bracket_cs (u + v + z) w
  rw [hs, he', norm_mul, Complex.norm_ofNat] at hcs
  linarith

end LogRank.PPT.Wedge
