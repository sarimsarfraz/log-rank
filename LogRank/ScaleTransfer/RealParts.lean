module

public import LogRank.ScaleTransfer.Division

/-!
# Complex tests of real data

Conjugation preserves each finite gauge used here. A bound on complex
product tests of a vector therefore holds separately for its real and
imaginary coordinates.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H G : Type} [Fintype H] [Fintype G] {r s : ℝ}

def reVec (x : H → ℂ) : H → ℝ := fun i => (x i).re

def imVec (x : H → ℂ) : H → ℝ := fun i => (x i).im

omit [Fintype H] in
lemma lift_smul (a : ℝ) (v : H → ℝ) : lift (a • v) = (a:ℂ) • lift v := by
  funext i
  simp [lift]

omit [Fintype H] in
lemma lift_add (v w : H → ℝ) : lift (v+w) = lift v + lift w := by
  funext i
  simp [lift]

omit [Fintype H] in
lemma lift_sub (v w : H → ℝ) : lift (v-w) = lift v - lift w := by
  funext i
  simp [lift]

omit [Fintype H] in
lemma lift_zero : lift (0 : H → ℝ) = 0 := by funext i; simp [lift]

omit [Fintype H] in
lemma lift_parts (x : H → ℂ) : lift (reVec x) + Complex.I • lift (imVec x) = x := by
  funext i
  simp only [reVec,imVec,lift,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [mul_comm,Complex.re_add_im]

omit [Fintype H] in
lemma lift_re (x : H → ℂ) : lift (reVec x) = (1/2:ℂ) • (x + star x) := by
  funext i
  simp only [lift,reVec,Pi.smul_apply,Pi.add_apply,Pi.star_apply,smul_eq_mul,
    Complex.star_def,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

omit [Fintype H] in
lemma lift_im (x : H → ℂ) : lift (imVec x) = (-Complex.I/2) • (x - star x) := by
  funext i
  simp only [lift,imVec,Pi.smul_apply,Pi.sub_apply,Pi.star_apply,smul_eq_mul,
    Complex.star_def,Complex.sub_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [show -Complex.I / 2 * (2 * ((x i).im:ℂ) * Complex.I) =
      -Complex.I^2 * ((x i).im:ℂ) by ring,Complex.I_sq]
  ring

lemma reVec_norm (x : H → ℂ) : vnorm (reVec x) ≤ cnorm x := by
  apply le_of_sq_le_sq _ (cnorm_nn _)
  rw [cnorm_parts]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma imVec_norm (x : H → ℂ) : vnorm (imVec x) ≤ cnorm x := by
  apply le_of_sq_le_sq _ (cnorm_nn _)
  rw [cnorm_parts]
  exact le_add_of_nonneg_left (sq_nonneg _)

omit [Fintype G] in
lemma opC_re (A : Matrix G H ℝ) (v : H → ℂ) :
    reVec (opC A v) = A *ᵥ reVec v := mul_re _ _

omit [Fintype G] in
lemma opC_im (A : Matrix G H ℝ) (v : H → ℂ) :
    imVec (opC A v) = A *ᵥ imVec v := mul_im _ _

omit [Fintype G] in
lemma opC_star (A : Matrix G H ℝ) (v : H → ℂ) :
    opC A (star v) = star (opC A v) := by
  funext i
  simp only [opC,mulVec,dotProduct,Pi.star_apply,Matrix.map_apply,
    star_sum,star_mul',Complex.star_def,Complex.conj_ofReal]

omit [Fintype G] in
lemma opC_sub (A : Matrix G H ℝ) (x y : H → ℂ) :
    opC A (x-y) = opC A x - opC A y := mulVec_sub _ _ _

lemma admC_star {N : Gauge H} {v : H → ℂ} (h : N.admC v) : N.admC (star v) := by
  refine ⟨by rw [cnorm_star]; exact h.1,?_⟩
  intro j
  change cnorm (opC (N.B j) (star v)) ≤ 1
  rw [opC_star,cnorm_star]
  exact h.2 _

lemma admC_lift {N : Gauge H} {v : H → ℝ} (h : N.adm v) : N.admC (lift v) := by
  refine ⟨by rw [cnorm_lift]; exact h.1,?_⟩
  intro j
  rw [mul_lift,cnorm_lift]
  exact h.2 _

omit [Fintype H] in
lemma pw_smul (a : ℂ) (v : H → ℂ) (n : ℕ) :
    pw n (a • v) = a^n • pw n v := by
  funext i
  simp [pw,prod_mul_distrib]

omit [Fintype H] in
lemma powR_smul (a : ℝ) (v : H → ℝ) (n : ℕ) :
    powR n (a • v) = a^n • powR n v := by
  funext i
  simp [powR,prod_mul_distrib]

variable {J : Type} [Fintype J] {W : J → Type} [∀ j, Fintype (W j)]
  {N : Gauge (∀ i, W i)} {x y : (∀ i, W i) → ℂ}

omit [∀ j, Fintype (W j)] in
lemma star_product (w : ∀ i, W i → ℂ) :
    star (product w) = product (fun i => star (w i)) := by
  funext a
  simp only [product,Pi.star_apply,Complex.star_def,map_prod]

omit [∀ j, Fintype (W j)] in
lemma lift_product (w : ∀ i, W i → ℝ) :
    lift (product w) = product (fun i => lift (w i)) := by
  funext a
  simp only [product,lift,Complex.ofReal_prod]

lemma Tests.conjugate (h : Tests N x r) : Tests N (star x) r := by
  intro w hw
  have he := admC_star hw
  rw [star_product] at he
  have hu := h _ he
  rwa [← star_product,star_dotProduct,norm_star,dotProduct_comm] at hu

lemma Tests.mono (h : Tests N x r) (h' : r ≤ s) : Tests N x s :=
  fun _ hw => (h _ hw).trans h'

lemma Tests.scale (h : Tests N x r) (a : ℂ) : Tests N (a • x) (‖a‖ * r) := by
  intro w hw
  rw [dotProduct_smul,smul_eq_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (h _ hw) (norm_nonneg _)

lemma Tests.add (h : Tests N x r) (h' : Tests N y s) : Tests N (x+y) (r+s) := by
  intro w hw
  rw [dotProduct_add]
  exact (norm_add_le _ _).trans (add_le_add (h _ hw) (h' _ hw))

lemma Tests.sub (h : Tests N x r) (h' : Tests N y s) : Tests N (x-y) (r+s) := by
  intro w hw
  rw [dotProduct_sub]
  exact (norm_sub_le _ _).trans (add_le_add (h _ hw) (h' _ hw))

lemma Tests.re (h : Tests N x r) : Tests N (lift (reVec x)) r := by
  rw [lift_re]
  refine ((h.add h.conjugate).scale _).mono ?_
  norm_num
  linarith

lemma Tests.im (h : Tests N x r) : Tests N (lift (imVec x)) r := by
  rw [lift_im]
  refine ((h.sub h.conjugate).scale _).mono ?_
  norm_num
  linarith

end LogRank.ScaleTransfer.Coord
