module
public import LogRank.ScaleStep.Order

/-! Multiplicative estimates measured relative to a fixed coefficient or dimension. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleStep
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleNumbers

variable {b : Step} {s : Stage} {G X V F H U R B P S d e t z a x y u v : ℝ}
  {n m p q : ℕ}

/-- Upper bound on x relative to a reference value y. -/
structure Scaled (x a y : ℝ) : Prop where
  nn : 0 ≤ y
  le : x ≤ exp a * y

namespace Scaled

lemma trivial (hy : 0 ≤ y) : Scaled y 0 y := ⟨hy,by simp⟩

lemma of_le (h : x ≤ y) (hy : 0 ≤ y) : Scaled x 0 y := ⟨hy,by simpa using h⟩

lemma const (h : Major x u) (hy : 1 ≤ y) : Scaled x u y :=
  ⟨zero_le_one.trans hy,h.le.trans (le_mul_of_one_le_right (exp_pos _).le hy)⟩

lemma exact_mul (u : ℝ) (hy : 0 ≤ y) : Scaled (exp u*y) u y := ⟨hy,le_rfl⟩

lemma mono (h : Scaled x u y) (hu : u ≤ v) : Scaled x v y :=
  ⟨h.nn,h.le.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hu) h.nn)⟩

lemma larger (h : Scaled x u y) (hy : y ≤ z) : Scaled x u z :=
  ⟨h.nn.trans hy,h.le.trans (mul_le_mul_of_nonneg_left hy (exp_pos _).le)⟩

lemma trans (h : Scaled x u y) (g : Scaled y v z) : Scaled x (u+v) z := by
  refine ⟨g.nn,?_⟩
  rw [exp_add,mul_assoc]
  exact h.le.trans (mul_le_mul_of_nonneg_left g.le (exp_pos _).le)

lemma major (h : Scaled x u y) (hx : 0 ≤ x) (g : Major y v) : Major x (u+v) :=
  ((Major.exp_self _).mul g).smaller hx h.le

lemma left (h : Scaled x u y) (g : Major z v) : Scaled (z*x) (v+u) y := by
  refine ⟨h.nn,?_⟩
  rw [exp_add,mul_assoc]
  exact (mul_le_mul_of_nonneg_left h.le g.nn).trans
    (mul_le_mul_of_nonneg_right g.le (mul_nonneg (exp_pos _).le h.nn))

lemma right (h : Scaled x u y) (g : Major z v) : Scaled (x*z) (v+u) y := by
  rw [mul_comm]
  exact h.left g

lemma add (h : Scaled x u y) (g : Scaled z u y) : Scaled (x+z) (u+1) y := by
  refine ⟨h.nn,?_⟩
  apply le_trans (add_le_add h.le g.le)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right
    (((Major.exp_self _).add_same (Major.exp_self _)).le) h.nn

lemma up (hx : 0 ≤ x) (hu : 0 ≤ u) : x ≤ exp u*x :=
  le_mul_of_one_le_left hx (one_le_exp_iff.mpr hu)

end Scaled

end LogRank.ScaleStep
