module
public import LogRank.PPTWedge.Swap
public import LogRank.PPTWedge.Phases
public import Mathlib.Analysis.Matrix.Order

/-! A positive product decomposition of the even projector and its local compressions. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {A B D I J : Type} [DecidableEq D]

def pin (a : D) : Mat D :=
  vecMulVec (fun i => if a = i then 1 else 0) (fun i => if a = i then 1 else 0)

lemma pin_psd (a : D) : (pin a).PosSemidef := by
  let v : D → ℂ := fun i => if a = i then 1 else 0
  have hv : star v = v := by
    funext i
    by_cases h : a = i <;> simp [v, h]
  exact show (vecMulVec v v).PosSemidef by simpa only [hv] using posSemidef_vecMulVec_self_star v

variable [Fintype D]

lemma pin_sum (i j k l : D) : ∑ a, pin a i j * pin a k l =
    if i = j ∧ i = k ∧ i = l then 1 else 0 := by
  rw [sum_eq_single i]
  · simp [pin, vecMulVec_apply, ite_and, mul_ite]
    split_ifs <;> rfl
  · intro a _ ha
    simp [pin, vecMulVec_apply, ha]
  · simp

def weight (D : Type) [DecidableEq D] [Fintype D] : ℝ :=
  (Fintype.card (D → Root) : ℝ)⁻¹

lemma plus_diag (i j k l : D) :
    weight D • (∑ z : D → Root, ray z i j * ray z k l) + (∑ a, pin a i j * pin a k l) =
      (if i = j ∧ k = l then 1 else 0) + (if k = j ∧ i = l then 1 else 0) := by
  have hn : (Fintype.card (D → Root) : ℂ) ≠ 0 := by positivity
  rw [fourth, pin_sum, Complex.real_smul, weight, Complex.ofReal_inv, Complex.ofReal_natCast]
  split_ifs <;> simp only [inv_mul_cancel₀ hn, mul_zero, add_zero, zero_add] <;> grind

variable [DecidableEq I] [DecidableEq J]

lemma decomposition : (1 + exchange D I J) =
    weight D • (∑ z : D → Root, (ray z ⊗ₖ (1 : Mat I)) ⊗ₖ (ray z ⊗ₖ (1 : Mat J))) +
      ∑ a, (pin a ⊗ₖ (1 : Mat I)) ⊗ₖ (pin a ⊗ₖ (1 : Mat J)) := by
  ext ⟨⟨i,a⟩,⟨k,c⟩⟩ ⟨⟨j,b⟩,⟨l,d⟩⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, kronecker_apply,
    Matrix.one_apply, exchange, of_apply, cross, Prod.mk.injEq]
  by_cases h : a = b
  · subst b
    by_cases h' : c = d
    · subst d
      simpa using (plus_diag i j k l).symm
    · simp [h']
  · simp [h]

lemma even_separable : SepPositive (evenPart D I J) := by
  let Z := (D → Root) ⊕ D
  let f : Z → Mat D := Sum.elim ray pin
  let w : Z → ℝ := Sum.elim (fun _ => weight D) (fun _ => 1)
  have hf (z : Z) : (f z).PosSemidef := by
    cases z with
    | inl u => exact ray_psd u
    | inr a => exact pin_psd a
  have hw (z : Z) : 0 ≤ w z := by
    cases z <;> simp [w, weight]
  refine ⟨Z, inferInstance, fun z => (1 / 2 : ℝ) • w z • (f z ⊗ₖ (1 : Mat I)),
    fun z => f z ⊗ₖ (1 : Mat J), fun z => ?_, ?_⟩
  · exact ⟨(((hf z).kronecker PosSemidef.one).smul (hw z)).smul (by norm_num),
      (hf z).kronecker PosSemidef.one⟩
  · rw [evenPart, decomposition, Fintype.sum_sum_type]
    simp [w, f, smul_kronecker, smul_add, Finset.smul_sum]

variable [Fintype I] [Fintype J]

lemma effect_separable (L : Matrix (D × I) A ℂ) (R : Matrix (D × J) B ℂ) :
    SepPositive (effect L R) := by
  obtain ⟨Z, _, P, Q, hpq, he⟩ := even_separable (D := D) (I := I) (J := J)
  refine ⟨Z, inferInstance, fun z => Lᴴ * P z * L, fun z => Rᴴ * Q z * R, fun z =>
    ⟨(hpq z).1.conjTranspose_mul_mul_same L, (hpq z).2.conjTranspose_mul_mul_same R⟩, ?_⟩
  rw [effect, he, Matrix.mul_sum, Matrix.sum_mul]
  simp only [conjTranspose_kronecker, ← mul_kronecker_mul]

end LogRank.PPT.Wedge
