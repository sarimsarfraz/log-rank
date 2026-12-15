module
public import LogRank.ScaleModel.Linear

/-! Homogenizing a Taylor polynomial without losing the bounds at its evaluation point. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


variable {U H Z V : Type} [Fintype U] [Fintype H] [Fintype Z] [Fintype V]
  {p q n : ℕ} {R D : ℝ}

abbrev Family (U H Z : Type) := ∀ i : ℕ, Coeff i U H Z

def homogenize (q : ℕ) (A : Family U H Z) (r : ℝ) (u : U → ℝ) : Matrix Z H ℝ :=
  ∑ i ∈ range (q+1), r^(q-i) • atPower (A i) u

def translate (q : ℕ) (A : Family U H Z) (x : U → ℝ) : Family U H Z :=
  fun j => ∑ i ∈ range (q+1), jet (A i) x j

omit [Fintype Z] in
lemma homogenize_at (q : ℕ) (A : Family U H Z) (x : U → ℝ) :
    homogenize q A 1 x = ∑ i ∈ range (q+1), atPower (A i) x := by
  simp only [homogenize, one_pow, one_smul]

omit [Fintype Z] in
lemma weighted_shift (A : Coeff p U H Z) (hp : p ≤ q) (x v : U → ℝ) (r : ℝ) :
    r^(q-p) • atPower A (r • x + v) =
      ∑ j ∈ range (q+1), r^(q-j) • atPower (jet A x j) v := by
  rw [atPower_taylor, Finset.smul_sum]
  refine Eq.trans ?_ (sum_subset (range_mono (Nat.succ_le_succ hp)) ?_)
  · refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [jet_smul_arg, atPower_coef_smul, smul_smul, ← pow_add, show q-p+(p-i)=q-i by omega]
  · intro i _ hi
    simp only [mem_range, not_lt] at hi
    simp [jet_large _ _ hi, atPower, slice]

omit [Fintype Z] in
lemma homogenize_shift (q : ℕ) (A : Family U H Z) (x v : U → ℝ) (r : ℝ) :
    homogenize q A r (r • x + v) = homogenize q (translate q A x) r v := by
  simp only [homogenize, translate, atPower_sum, Finset.smul_sum]
  rw [sum_comm (s := range (q+1)) (t := range (q+1))]
  exact sum_congr rfl fun i hi => weighted_shift _ (Nat.le_of_lt_succ (mem_range.mp hi)) _ _ _

/-- A homogeneous coefficient in one more dimension recovers all terms through degree q. -/
lemma homogenize_rep (q : ℕ) (A : Family U H Z) (C : Matrix U V ℝ)
    (ℓ : V → ℝ) (x : U → ℝ) :
    ∃ B : Coeff q V H Z, ∀ v,
      atPower B v = homogenize q A (ℓ ⬝ᵥ v) (direction C ℓ x *ᵥ v) := by
  let r := fun i => vnorm ℓ ^ (q-i) * (fnorm (A i) * fnorm (direction C ℓ x)^i)
  have h : Rep q (fun v => homogenize q A (ℓ ⬝ᵥ v) (direction C ℓ x *ᵥ v))
      (∑ i ∈ range (q+1), r i) := by
    unfold homogenize
    refine Rep.sum (F := fun i v => (ℓ ⬝ᵥ v)^(q-i) • atPower (A i) (direction C ℓ x *ᵥ v))
      (r := r) ?_
    intro i hi
    exact (((Op.frob (A i)).rep.pre (Op.frob (direction C ℓ x))).scalePower
      le_rfl (Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hi))))
  obtain ⟨B,_,hB⟩ := h
  exact ⟨B,hB⟩

omit [Fintype U] in
lemma direction_change (C : Matrix U V ℝ) (ℓ : V → ℝ) (x y : U → ℝ) (v : V → ℝ) :
    direction C ℓ y *ᵥ v = (ℓ ⬝ᵥ v) • (x-y) + direction C ℓ x *ᵥ v := by
  rw [direction_apply, direction_apply, smul_sub]
  abel

omit [Fintype Z] in
lemma homogenize_recenter {A : Family U H Z} {C : Matrix U V ℝ}
    {ℓ : V → ℝ} {y : U → ℝ} {B : Coeff q V H Z}
    (hB : ∀ v, atPower B v = homogenize q A (ℓ ⬝ᵥ v) (direction C ℓ y *ᵥ v))
    (x : U → ℝ) (v : V → ℝ) :
    atPower B v = homogenize q (translate q A (x-y)) (ℓ ⬝ᵥ v) (direction C ℓ x *ᵥ v) := by
  rw [hB, direction_change C ℓ x, homogenize_shift]


lemma scalar_expansion (q i : ℕ) (t a : ℝ) :
    (1+t*a)^(q-i) * t^i = ∑ j ∈ range (q+1),
      t^(j+i) * ((q-i).choose j * a^j) := by
  rw [add_comm, add_pow, Finset.sum_mul]
  refine Eq.trans ?_ (sum_subset (range_mono (Nat.succ_le_succ (Nat.sub_le q i))) ?_)
  · refine sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_pow, pow_add]
    ring
  · intro j _ hj
    simp only [mem_range, not_lt] at hj
    simp [Nat.choose_eq_zero_of_lt hj]

omit [Fintype Z] in
lemma homogenize_line {A : Family U H Z} {C : Matrix U V ℝ}
    {ℓ v : V → ℝ} {B : Coeff q V H Z}
    (hB : ∀ z, atPower B z = homogenize q A (ℓ ⬝ᵥ z) (C *ᵥ z))
    (hv : ℓ ⬝ᵥ v = 1) (hC : C *ᵥ v = 0) (w : V → ℝ) (t : ℝ) :
    atPower B (v + t • w) =
      ∑ ij ∈ range (q+1) ×ˢ range (q+1), t^(ij.2+ij.1) •
        (((q-ij.1).choose ij.2:ℝ) • ((ℓ ⬝ᵥ w)^ij.2 • atPower (A ij.1) (C *ᵥ w))) := by
  rw [hB, dotProduct_add, dotProduct_smul, smul_eq_mul, hv, Matrix.mulVec_add,
    hC, zero_add, Matrix.mulVec_smul, homogenize, Finset.sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [atPower_smul, smul_smul, scalar_expansion, Finset.sum_smul]
  exact sum_congr rfl fun j _ => by simp only [smul_smul]

lemma homogenize_caps {A : Family U H Z} {C : Matrix U V ℝ}
    {ℓ v : V → ℝ} {B : Coeff q V H Z}
    (hB : ∀ z, atPower B z = homogenize q A (ℓ ⬝ᵥ z) (C *ᵥ z))
    (hv : ℓ ⬝ᵥ v = 1) (hC : C *ᵥ v = 0)
    (hl : vnorm ℓ ≤ 2) (hc : Op C 4)
    (hr : 0 ≤ R) (hd : 1 ≤ D) (ha : ∀ i, i ≤ q → Op (A i) (R*D^i)) :
    Caps B v (((q:ℝ)+1)^2 * (2^q*R)) (4*D) := by
  intro k hk
  let s := range (q+1) ×ˢ range (q+1)
  have fees : (s.card : ℝ) = ((q:ℝ)+1)^2 := by simp [s, sq]
  rw [← fees, mul_assoc]
  apply jet_estimate_count (s := s) (d := fun ij => ij.2+ij.1)
    (F := fun ij w => ((q-ij.1).choose ij.2:ℝ) •
      ((ℓ ⬝ᵥ w)^ij.2 • atPower (A ij.1) (C *ᵥ w)))
    (homogenize_line hB hv hC) hk (by positivity)
  rintro ⟨i,j⟩ hij rfl
  have hi : i ≤ q := by simpa using (mem_product.mp hij).1
  apply ((((ha i hi).rep.pre hc).scalePower hl (rfl : j+i=j+i)).scale
    (show 0 ≤ ((q-i).choose j : ℝ) by positivity)).mono
  have hm : ((q-i).choose j:ℝ) ≤ 2^q :=
    (choose_bound _ _).trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
  have hp : (2:ℝ)^j ≤ (4*D)^j :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [hd]) j
  change _ ≤ 2^q * R * (4*D)^(j+i)
  calc
    _ ≤ 2^q * ((4*D)^j * (R*D^i*4^i)) := by gcongr
    _ = _ := by rw [pow_add, mul_pow]; ring

lemma homogenize_bound {A : Family U H Z} {C : Matrix U V ℝ}
    {ℓ v : V → ℝ} {B : Coeff q V H Z} {y : U → ℝ}
    (hB : ∀ z, atPower B z = homogenize q A (ℓ ⬝ᵥ z) (direction C ℓ y *ᵥ z))
    (hv : ℓ ⬝ᵥ v = 1) (hC : vnorm (C *ᵥ v) ≤ 1)
    (hl : vnorm ℓ ≤ 2) (hc : Op C 2)
    (hr : 0 ≤ R) (hd : 1 ≤ D)
    (ha : ∀ i, i ≤ q → Op (translate q A (C *ᵥ v-y) i) (R*D^i)) :
    Caps B v (((q:ℝ)+1)^2 * (2^q*R)) (4*D) := by
  exact homogenize_caps (homogenize_recenter hB (C *ᵥ v)) hv
    (by rw [direction_apply, hv, one_smul, sub_self])
    hl (direction_op hc hl hC) hr hd ha

end LogRank.ScaleModel
