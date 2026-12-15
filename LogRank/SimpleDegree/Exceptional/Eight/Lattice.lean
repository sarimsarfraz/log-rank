module
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-! Type E₈ in doubled coordinates, with the integral root pairing. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional.Eight
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups


abbrev Index := Fin 8
abbrev Coord := Index → ℤ

/-- Doubling the coordinates makes every entry integral. Roots have
ordinary squared length two, hence squared length eight in this model. -/
def IsRoot (x : Coord) : Prop :=
  (∀ i, 2 ∣ x i - x 0) ∧ 4 ∣ ∑ i, x i ∧ x ⬝ᵥ x = 8

def Root := {x : Coord // IsRoot x}

namespace Root

def coord (x : Root) : Coord := x.val

@[ext] lemma ext {x y : Root} (h : ∀ i, x.coord i = y.coord i) : x = y :=
  Subtype.ext (funext h)

lemma parity (x : Root) (i : Index) : 2 ∣ x.coord i - x.coord 0 := x.property.1 i
lemma sum_four (x : Root) : 4 ∣ ∑ i, x.coord i := x.property.2.1
lemma norm (x : Root) : x.coord ⬝ᵥ x.coord = 8 := x.property.2.2

instance : Neg Root where
  neg x := ⟨-x.coord, by
    refine ⟨fun i => ?_,?_,?_⟩
    · simp only [Pi.neg_apply]
      have := x.parity i
      omega
    · simpa only [Pi.neg_apply,sum_neg_distrib,dvd_neg] using x.sum_four
    · simp [neg_dotProduct,dotProduct_neg,norm]⟩

@[simp] lemma neg_coord (x : Root) : (-x).coord = -x.coord := rfl
@[simp] lemma neg_neg (x : Root) : - -x = x := by ext i; simp

instance : DecidableEq Root := Classical.decEq _

def weight (x y : Root) : ℤ := x.coord ⬝ᵥ y.coord / 4

lemma dot_four (x y : Root) : 4 ∣ x.coord ⬝ᵥ y.coord := by
  have h : 4 ∣ ∑ i, (x.coord i - x.coord 0) * (y.coord i - y.coord 0) :=
    dvd_sum fun i _ => mul_dvd_mul (x.parity i) (y.parity i)
  have he : (∑ i, (x.coord i - x.coord 0) * (y.coord i - y.coord 0)) =
      x.coord ⬝ᵥ y.coord - x.coord 0 * (∑ i, y.coord i) -
        (∑ i, x.coord i) * y.coord 0 + 8 * (x.coord 0 * y.coord 0) := by
    simp only [dotProduct,Fin.sum_univ_eight]
    ring
  rw [he] at h
  have ha : 4 ∣ x.coord 0 * ∑ i, y.coord i := dvd_mul_of_dvd_right y.sum_four _
  have hb : 4 ∣ (∑ i, x.coord i) * y.coord 0 := dvd_mul_of_dvd_left x.sum_four _
  omega

lemma dot_eq (x y : Root) : x.coord ⬝ᵥ y.coord = 4 * weight x y :=
  (Int.mul_ediv_cancel' (dot_four x y)).symm

lemma weight_comm (x y : Root) : weight x y = weight y x := by
  unfold weight
  rw [dotProduct_comm]

@[simp] lemma weight_self (x : Root) : weight x x = 2 := by
  rw [weight,norm]
  rfl

@[simp] lemma weight_neg (x y : Root) : weight x (-y) = -weight x y := by
  have h := dot_eq x (-y)
  rw [neg_coord,dotProduct_neg,dot_eq] at h
  omega

@[simp] lemma neg_weight (x y : Root) : weight (-x) y = -weight x y := by
  rw [weight_comm,weight_neg,weight_comm]


lemma sub_norm (x y : Root) :
    (x.coord-y.coord) ⬝ᵥ (x.coord-y.coord) = 16 - 8 * weight x y := by
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,norm,norm,
    dotProduct_comm y.coord x.coord,dot_eq]
  ring

lemma weight_lt_two {x y : Root} (h : y ≠ x) : weight x y < 2 := by
  by_contra! hn
  have he : (x.coord-y.coord) ⬝ᵥ (x.coord-y.coord) = 0 := by
    apply le_antisymm
    · rw [sub_norm]
      omega
    exact sum_nonneg fun _ _ => mul_self_nonneg _
  apply h
  apply ext
  intro i
  have hz := (sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)).mp he i (mem_univ i)
  exact (sub_eq_zero.mp (mul_self_eq_zero.mp hz)).symm

lemma weight_range {x y : Root} (hp : y ≠ x) (hm : y ≠ -x) :
    weight x y = -1 ∨ weight x y = 0 ∨ weight x y = 1 := by
  have h₁ := weight_lt_two hp
  have h₂ := weight_lt_two hm
  rw [neg_weight] at h₂
  omega

theorem ne_neg (x : Root) : x ≠ -x := by
  intro h
  have he : weight x x = weight x (-x) := congrArg (weight x) h
  simp at he

/-- Orthogonal reflection at a root, in the doubled coordinates. -/
def reflect (x y : Root) : Root :=
  ⟨y.coord - weight x y • x.coord,by
    refine ⟨fun i => ?_,?_,?_⟩
    · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      rw [show y.coord i - weight x y * x.coord i - (y.coord 0 - weight x y * x.coord 0) =
        (y.coord i-y.coord 0) - weight x y * (x.coord i-x.coord 0) by ring]
      exact dvd_sub (y.parity i) (dvd_mul_of_dvd_right (x.parity i) _)
    · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sum_sub_distrib,← mul_sum]
      exact dvd_sub y.sum_four (dvd_mul_of_dvd_right x.sum_four _)
    · simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
        norm,dotProduct_comm y.coord x.coord,dot_eq]
      ring⟩

lemma reflect_coord (x y : Root) :
    (reflect x y).coord = y.coord - weight x y • x.coord := rfl

lemma weight_reflect (x y z : Root) :
    weight z (reflect x y) = weight z y - weight x y * weight z x := by
  have h := dot_eq z (reflect x y)
  rw [reflect_coord,dotProduct_sub,dotProduct_smul,smul_eq_mul,dot_eq,dot_eq] at h
  linarith

@[simp] lemma weight_reflect_self (x y : Root) :
    weight x (reflect x y) = -weight x y := by
  rw [weight_reflect,weight_self]
  ring

@[simp] lemma reflect_reflect (x y : Root) : reflect x (reflect x y) = y := by
  ext i
  rw [reflect_coord,reflect_coord,weight_reflect_self]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

@[simp] lemma neg_reflect (x y : Root) : reflect (-x) y = reflect x y := by
  ext i
  rw [reflect_coord,reflect_coord,neg_weight,neg_coord]
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
  ring

end Root
end LogRank.Exceptional.Eight
