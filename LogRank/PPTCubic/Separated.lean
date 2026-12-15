module
public import LogRank.PPTCubic.Packet
public import LogRank.PPTCubic.Inverse
public import LogRank.PPTCubic.Charge

/-!
# The squared radius multiplies the information cost in a projective chart
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Cubic
open Packing Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y I : Type} [Fintype X] [Fintype I]
  {u : X → I → ℝ} {T : Mat (I × I)} {B R : ℝ}

omit [Fintype X] in
lemma Witness.precomp (h : Witness u T B) (a : Y → X) : Witness (u ∘ a) T B :=
  ⟨fun x => h.unit (a x),h.herm,h.pt_eq,h.middle,fun x => h.fix (a x),fun x => h.bound (a x)⟩

omit [Fintype X] in
lemma Witness.cyclic (h : Witness u T B) (c : I → ℝ) (i j k : I) :
    sectionAt T c (i,j) k = sectionAt T c (j,k) i := by
  rw [← sectionAt_symm h.pt_eq c j i k,sectionAt_apply,sectionAt_apply]
  refine sum_congr rfl fun l _ => congrArg (· * (c l:ℂ)) ?_
  rw [← h.herm.apply (i,j) (l,k),← h.herm.apply (j,i) (l,k),swap_last h.middle h.pt_eq l k i j]

omit [Fintype X] in
lemma Witness.form (h : Witness u T B) (x y : X) :
    Packing.form T (ray (u x)) (ray (u y)) = (∑ i, u x i * u y i)^2 := by
  rw [form_ray h.middle,h.fix,square_inner,Complex.ofReal_re]

omit [Fintype X] in
lemma Witness.secant (h : Witness u T B) (x y : X) :
    Packing.form T (ray (u x) - ray (u y)) (ray (u x) - ray (u y)) =
      2 * gap (u x) (u y) := by
  rw [form_sub,h.form,h.form,h.form,h.form,(h.unit x).inner,(h.unit y).inner,gap]
  rw [show ∑ i, u y i * u x i = ∑ i, u x i * u y i by simp only [mul_comm]]
  ring

/-- The first separated batch uses the full test, measured only on its occupied slices. -/
theorem large (h : Witness u T B) (hp : 0 < B)
    (hd : ∀ x y, x ≠ y → 1/16 ≤ gap (u x) (u y)) :
    log (Fintype.card X) ≤ 2^18 * B^2 * log (Fintype.card I)^2 := by
  have hh := charge (fun x => pure (h.unit x)) h.herm h.pt_eq hp
    (fun x => score_direction _ h.herm (h.bound x)) (show (0:ℝ) < 1/8 by norm_num)
  refine (hh ?_).trans_eq (by ring)
  intro x y hxy
  change 1/8 ≤ Packing.form T (ray (u x) - ray (u y)) (ray (u x) - ray (u y))
  rw [h.secant]
  linarith only [hd x y hxy]

omit [Fintype X] in
lemma score_to_secant {J : Type} [Fintype J] {P : Mat (J × J)}
    (w : X → I → ℝ) (ρ : X → State J) (t : ℝ)
    (he : ∀ x y, score P (ρ x) (ρ y) = t * (∑ i, w x i * w y i) / 8)
    (x y : X) : Packing.form P ((ρ x).A - (ρ y).A) ((ρ x).A - (ρ y).A) =
      t * (∑ i, (w x i - w y i)^2) / 8 := by
  rw [form_sub]
  unfold score at he
  unfold Packing.form
  rw [he,he,he,he]
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,← Finset.mul_sum,
    ← sq,show ∑ i, w y i * w x i = ∑ i, w x i * w y i by simp only [mul_comm]]
  ring

/-- Inside one chart the inverse cubic map amplifies the secant by 1/R. -/
theorem small (h : Witness u T B) (hp : 0 < B) (hR : 0 < R) (hr : R ≤ 1/2)
    {c : I → ℝ} (hc : UnitVec c) (hf : T *ᵥ square c = square c)
    (hb : ∀ x, gap (u x) c ≤ R^2)
    (hd : ∀ x y, x ≠ y → R^2/16 ≤ gap (u x) (u y))
    (hc' : Bounded (sectionAt T c) B) :
    log (Fintype.card X) ≤ 2^32 * B^2 * R^2 * log (Fintype.card (Option I))^2 := by
  let w (x : X) := scaled c (u x) R
  have hw (x) : ∑ i, w x i ^ 2 ≤ 1 := scaled_unit hc (h.unit x) hR hr (hb x)
  let ρ x := packet (hw x)
  let D := sectionAt T c
  have he (x y) : score (gate D) (ρ x) (ρ y) =
      (1/(2*R)) * (∑ i, w x i * w y i) / 8 :=
    gate_score (sectionAt_symm h.pt_eq c) (h.cyclic c) _ _
      (inverse_scaled h.herm h.middle h.pt_eq hc hf (h.fix y) (angle_ne hR hr (hb y)) R)
  have hh := charge ρ (gate_herm D) (gate_pt (sectionAt_symm h.pt_eq c)) hp
    (fun x => score_bound (gate_herm D) (gate_bound hc') (ρ x))
    (show 0 < 1/(1024*R) by positivity)
  refine (hh ?_).trans_eq ?_
  · intro x y hxy
    rw [score_to_secant w ρ _ he]
    have hs := scaled_gap hc (h.unit x) (h.unit y) hR hr (hb x) (hb y) (hd x y hxy)
    exact (le_of_eq (by ring : 1/(1024*R) = (1/(2*R))*(1/64)/8)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) (by norm_num))
  · field_simp
    ring

end LogRank.PPT.Cubic
