module
public import LogRank.DyadicApprox.Gate

/-! Scalar comparison with a pair-dependent loss on the two supported decompositions. -/
@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G]

namespace Clip

lemma discrepancy {x y z r t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h₁ : (x*y)^2 * ((1-r)*(1-t)) ≤ z^2) (h₂ : z^2 ≤ 1) :
    |z^2 - x*y| ≤ (x*y + z^2) * (|x-1|+|y-1|) + x*y*(r+t) := by
  let e := |x-1|+|y-1|
  let q := (1-r)*(1-t)
  have hq : 0 ≤ q := mul_nonneg (by linarith) (by linarith)
  have hq' : q ≤ 1 :=
    (mul_le_of_le_one_right (by linarith : 0 ≤ 1-r) (by linarith : 1-t ≤ 1)).trans (by linarith)
  have hδ : 1-q ≤ r+t := by unfold q; nlinarith
  have hd : 1-x*y ≤ e := Cross.deficit hx hy
  have he : 0 ≤ e := by unfold e; positivity
  have hc : 1 - x*y*q ≤ e + (r+t) := by
    have hh := (mul_le_mul_of_nonneg_left hd hq).trans (mul_le_of_le_one_left he hq')
    linarith only [hh,hδ]
  have h₀ := mul_nonneg hx hy
  change (x*y)^2 * q ≤ _ at h₁
  change |z^2 - x*y| ≤ (x*y + z^2)*e + x*y*(r+t)
  apply abs_le.mpr
  constructor
  · linarith only [h₁,mul_le_mul_of_nonneg_left hc h₀,mul_nonneg (sq_nonneg z) he]
  · linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg z),
      mul_nonneg h₀ (sub_nonneg.mpr h₂), mul_nonneg h₀ he, mul_nonneg h₀ (add_nonneg hr ht)]

lemma scalar {s x y z u f g r t : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h₁ : (x*y)^2 * ((1-r)*(1-t)) ≤ z^2) (h₂ : z^2 ≤ 1) (h₃ : z^2 ≤ u^2) :
    2*s*(z^2*f*g - x*f*(y*g) - x*|f| * (y*|g|) * (r+t)) ≤
      (y^2+u^2)*Cross.charge s x f + (x^2+u^2)*Cross.charge s y g := by
  have hm := discrepancy hx hy hr hr' ht ht' h₁ h₂
  have hh : z^2*f*g - x*f*(y*g) ≤
      ((x*y + z^2) * (|x-1|+|y-1|) + x*y*(r+t))*|f| * |g| := by
    rw [show z^2*f*g - x*f*(y*g) = (z^2-x*y)*f*g by ring]
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul]
    gcongr
  calc
    _ ≤ 2*s*((x*y+z^2)*(|x-1|+|y-1|))*|f| * |g| := by
      linarith only [mul_le_mul_of_nonneg_left hh hs]
    _ ≤ (y^2+z^2)*Cross.charge s x f + (x^2+z^2)*Cross.charge s y g := by
      unfold Cross.charge
      linarith only [Cross.first_mix s x y f g, Cross.first_mix s y x g f,
        Cross.second_mix s x z f g, Cross.second_mix s y z g f]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (add_le_add_right h₃ _) (Cross.charge_nonneg _ _ _))
      (mul_le_mul_of_nonneg_right (add_le_add_right h₃ _) (Cross.charge_nonneg _ _ _))

lemma scalar_cut {s : ℝ} (hs : 0 ≤ s) (hg : ∀ a : G, a+a = 0)
    {d : G → ℝ} (h₀ : d 0 = 0) (t a h : G) (f g : ℝ) :
    2*s*(row (corrected d) t h ^ 2*f*g - row d t a*f*(row d t (a+h)*g) -
        row d t a * |f| * (row d t (a+h) * |g|) * (loss d a (t-a) + loss d (a+h) (t-(a+h)))) ≤
      (row d t (a+h)^2+row d t h^2)*Cross.charge s (row d t a) f +
      (row d t a^2+row d t h^2)*Cross.charge s (row d t (a+h)) g := by
  obtain ⟨h₁,h₂⟩ := sandwich (cut hg h₀) t a h
  have hx (c : G → ℝ) (b : G) : 0 ≤ row c t b := (exp_pos _).le
  refine scalar hs (hx _ _) (hx _ _) (loss_nn _ _ _) (loss_le _ _ _) (loss_nn _ _ _)
    (loss_le _ _ _) ?_ ?_ (pow_le_pow_left₀ (hx _ _) (row_le hg _ _ _) _)
  · rw [mul_pow, mul_mul_mul_comm, row_sq hg, row_sq hg, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (hx _ _) (hx _ _)) h₁ _
  · exact pow_le_one₀ (hx _ _) h₂

end Clip
end LogRank.Dyadic
