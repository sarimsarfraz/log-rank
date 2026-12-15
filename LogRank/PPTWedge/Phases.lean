module
public import LogRank.PPTWedge.Spec

/-!
# A finite fourth moment

Each coordinate is independently one of the four fourth roots of unity.
Rotating a single coordinate eliminates all the unbalanced monomials.
-/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


abbrev Root := Bool × Bool

def value : Root → ℂ
  | (false, false) => 1
  | (false, true) => Complex.I
  | (true, true) => -1
  | (true, false) => -Complex.I

def turn : Equiv.Perm Root where
  toFun p := (p.2, !p.1)
  invFun p := (!p.2, p.1)
  left_inv := by rintro ⟨a,b⟩; simp
  right_inv := by rintro ⟨a,b⟩; simp

lemma value_turn (u : Root) : value (turn u) = Complex.I * value u := by
  rcases u with ⟨(_|_),(_|_)⟩ <;> simp [value, turn]

lemma value_sq (u : Root) : value u * conj (value u) = 1 := by
  rcases u with ⟨(_|_),(_|_)⟩ <;> simp [value]

variable {D : Type} [DecidableEq D]

def rotate (i : D) : Equiv.Perm (D → Root) :=
  Equiv.piCongrRight (fun j => if j = i then turn else Equiv.refl _)

lemma rotate_self (i : D) (z : D → Root) : rotate i z i = turn (z i) := by
  simp [rotate]

lemma rotate_ne {i j : D} (h : i ≠ j) (z : D → Root) : rotate i z j = z j := by
  simp [rotate, h.symm]

def ray (z : D → Root) : Mat D := vecMulVec (value ∘ z) (star (value ∘ z))

omit [DecidableEq D] in
lemma ray_psd (z : D → Root) : (ray z).PosSemidef :=
  posSemidef_vecMulVec_self_star _

omit [DecidableEq D] in
lemma ray_apply (z : D → Root) (i j : D) : ray z i j = value (z i) * conj (value (z j)) := rfl

omit [DecidableEq D] in
lemma ray_diag (z : D → Root) (i : D) : ray z i i = 1 := value_sq _

omit [DecidableEq D] in
lemma ray_corner (z : D → Root) (i j k : D) : ray z i j * ray z k i = ray z k j := by
  simp only [ray_apply]
  calc
    _ = value (z i) * conj (value (z i)) * (value (z k) * conj (value (z j))) := by ring
    _ = _ := by rw [value_sq, one_mul]

variable [Fintype D]

omit [DecidableEq D] in
lemma vanish {U : Type} [Fintype U] (f : U → ℂ) (e : Equiv.Perm U) {c : ℂ} (hc : c ≠ 1)
    (hf : ∀ z, f (e z) = c * f z) : ∑ z, f z = 0 := by
  have h := Equiv.sum_comp e f
  simp only [hf, ← Finset.mul_sum] at h
  exact (mul_eq_zero.mp (show (c - 1) * ∑ z, f z = 0 by rw [sub_mul, h, one_mul, sub_self])).resolve_left
    (sub_ne_zero.mpr hc)

lemma second (i j : D) :
    ∑ z : D → Root, ray z i j = if i = j then (Fintype.card (D → Root) : ℂ) else 0 := by
  by_cases h : i = j
  · subst j
    simp [ray_diag]
  rw [ite_eq_right h]
  refine vanish _ (rotate i) (c := Complex.I) (by intro h; simpa using congrArg Complex.re h) fun z => ?_
  rw [ray_apply, ray_apply, rotate_self, rotate_ne h, value_turn, mul_assoc]

lemma fourth_zero (i j k l : D) (hj : i ≠ j) (hl : i ≠ l) :
    ∑ z : D → Root, ray z i j * ray z k l = 0 := by
  by_cases h : i = k
  · subst k
    refine vanish _ (rotate i) (c := -1) (by norm_num) fun z => ?_
    simp only [ray_apply, rotate_self, rotate_ne hj, rotate_ne hl, value_turn]
    calc
      _ = Complex.I * Complex.I *
        (value (z i) * conj (value (z j)) * (value (z i) * conj (value (z l)))) := by ring
      _ = _ := by rw [Complex.I_mul_I]
  · refine vanish _ (rotate i) (c := Complex.I) (by intro h; simpa using congrArg Complex.re h) fun z => ?_
    simp only [ray_apply, rotate_self, rotate_ne hj, rotate_ne hl, rotate_ne h, value_turn]
    ring

lemma fourth (i j k l : D) :
    ∑ z : D → Root, ray z i j * ray z k l =
      if (i = j ∧ k = l) ∨ (i = l ∧ k = j) then (Fintype.card (D → Root) : ℂ) else 0 := by
  by_cases hj : i = j
  · subst j
    simp only [ray_diag, one_mul, second]
    split_ifs <;> grind
  by_cases hl : i = l
  · subst l
    simp [ray_corner, second, hj]
  · simp [fourth_zero i j k l hj hl, hj, hl]

end LogRank.PPT.Wedge
