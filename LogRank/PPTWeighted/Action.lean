module
public import LogRank.PPTWeighted.Spec
public import LogRank.PPTReflection.Main

/-!
# Exact second moment in the array Cauchy–Schwarz estimate
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Weighted
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {T : Mat X} {A B : X → Matrix I J ℂ}

/-- The test acts on the reference array, so its cost depends only on that array. -/
def action (T : Mat X) (A : X → Matrix I J ℂ) : ℝ :=
  (pairing (T * T) A A).re

lemma pairing_left (ht : T.IsHermitian) (A B : X → Matrix I J ℂ) :
    pairing T A B = ∑ x, hs (mix T A x) (B x) := by
  have he : pairing T A B = conj (pairing T B A) := by
    simp only [pairing,map_sum,map_mul,hs_adj]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [← Complex.star_def,ht.apply]
  rw [he, pairing_mix]
  simp only [map_sum,hs_adj]

omit [Fintype I] [Fintype J] in
lemma mix_mul (T U : Mat X) (A : X → Matrix I J ℂ) :
    mix (T * U) A = mix T (mix U A) := by
  funext x
  ext i j
  simp only [mix_apply, mulVec_mulVec]

lemma action_eq (ht : T.IsHermitian) (A : X → Matrix I J ℂ) :
    action T A = ∑ x, mass (mix T A x) := by
  unfold action
  have he : pairing (T*T) A A = pairing T A (mix T A) := by
    rw [pairing_mix,mix_mul,pairing_mix]
  rw [he,pairing_left ht, Complex.re_sum]
  rfl

theorem deficit (ht : T.IsHermitian) {c : ℝ} (hc : action T A ≤ c)
    (ha : ∑ x, mass (A x) = 1) (hb : ∑ x, mass (B x) = 1) :
    ‖pairing T A B - ((pairing T A A).re:ℂ)‖^2 ≤
      c * (2*(1-(∑ x, hs (A x) (B x)).re)) := by
  rw [pairing_real ht,pairing_sub,pairing_left ht]
  rw [action_eq ht] at hc
  refine (family_cs _ _).trans ((mul_le_mul_of_nonneg_right hc
    (sum_nonneg fun _ _ => mass_nonneg _)).trans ?_)
  simp only [mass_sub,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,
    Complex.re_sum,ha,hb]
  exact le_of_eq (by ring)

lemma action_neg (T : Mat X) (A : X → Matrix I J ℂ) :
    action (-T) A = action T A := by
  simp [action]

end LogRank.PPT.Weighted
