module
public import LogRank.DyadicCND.Spec

/-! A scalar inequality coupling the two pairings at an arbitrary positive scale. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

namespace Cross

def charge (s x f : ℝ) := f^2 * ((x-1)^2 + s^2)

lemma charge_nonneg (s x f : ℝ) : 0 ≤ charge s x f := by unfold charge; positivity

lemma deficit {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1 - x*y ≤ |x-1| + |y-1| := by
  have h : 1-x ≤ |x-1| := by linarith [neg_le_abs (x-1)]
  have g : 1-y ≤ |y-1| := by linarith [neg_le_abs (y-1)]
  rcases le_total x 1 with h' | h'
  · nlinarith [mul_le_mul_of_nonneg_left g hx, abs_nonneg (y-1)]
  · nlinarith [abs_nonneg (x-1)]

lemma discrepancy {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : x*y ≤ z) (h₂ : z ≤ 1) :
    |z^2 - x*y| ≤ (x*y + z^2) * (|x-1|+|y-1|) := by
  have h₀ := mul_nonneg hx hy
  have hz := h₀.trans h₁
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (deficit hx hy) (by positivity : 0 ≤ x*y+z^2))
  rw [abs_le]
  constructor
  · nlinarith only [pow_le_pow_left₀ h₀ h₁ 2, mul_nonneg (sq_nonneg z)
      (sub_nonneg.mpr (h₁.trans h₂))]
  · have h₃ : 0 ≤ 1-z^2 := by nlinarith
    nlinarith only [mul_nonneg h₀ h₃, mul_nonneg h₀ (sub_nonneg.mpr (h₁.trans h₂))]

lemma first_mix (s x y f g : ℝ) :
    2*s*(x*y)*|x-1| * |f| * |g| ≤ y^2*f^2*(x-1)^2 + x^2*g^2*s^2 := by
  have h := sq_nonneg (y*|f| * |x-1| - x*|g| * s)
  rw [sub_sq] at h
  simp only [mul_pow, sq_abs] at h
  linarith only [h]

lemma second_mix (s x z f g : ℝ) :
    2*s*z^2*|x-1| * |f| * |g| ≤ z^2*f^2*(x-1)^2 + z^2*g^2*s^2 := by
  have h := sq_nonneg (z*|f| * |x-1| - z*|g| * s)
  rw [sub_sq] at h
  simp only [mul_pow, sq_abs] at h
  linarith only [h]

lemma scalar {s x y z f g : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : f*g ≠ 0 → x*y ≤ z ∧ z ≤ 1) :
    2*s*(z^2*f*g - x*f*(y*g)) ≤
      (y^2+z^2)*charge s x f + (x^2+z^2)*charge s y g := by
  by_cases he : f*g = 0
  · have hh : z^2*f*g - x*f*(y*g) = 0 := by
      rw [show z^2*f*g - x*f*(y*g) = (z^2 - x*y)*(f*g) by ring, he, mul_zero]
    rw [hh, mul_zero]
    exact add_nonneg (mul_nonneg (by positivity) (charge_nonneg _ _ _))
      (mul_nonneg (by positivity) (charge_nonneg _ _ _))
  have hu := discrepancy hx hy (h he).1 (h he).2
  calc
    _ ≤ 2*s*|z^2*f*g - x*f*(y*g)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    _ = 2*s*|z^2 - x*y| * |f| * |g| := by
      rw [show z^2*f*g - x*f*(y*g) = (z^2-x*y)*f*g by ring, abs_mul, abs_mul]
      ring
    _ ≤ 2*s*((x*y + z^2) * (|x-1|+|y-1|))*|f| * |g| := by gcongr
    _ ≤ _ := by
      unfold charge
      linarith only [first_mix s x y f g, first_mix s y x g f,
        second_mix s x z f g, second_mix s y z g f]

end Cross
end LogRank.Dyadic
