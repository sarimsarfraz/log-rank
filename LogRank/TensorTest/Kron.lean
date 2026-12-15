module

public import LogRank.TensorTest.Transport

/-! Tensor products in orthonormal coordinates. The spanning lemma uses
only joint realization of pairs of source features. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.TensorTest

variable {I J S : Type}

def kron (x : EuclideanSpace ℂ I) (y : EuclideanSpace ℂ J) : EuclideanSpace ℂ (I × J) :=
  WithLp.toLp 2 (fun p => x p.1 * y p.2)

@[simp] lemma kron_apply (x : EuclideanSpace ℂ I) (y : EuclideanSpace ℂ J) (i : I) (j : J) :
    kron x y (i, j) = x i * y j := rfl

@[simp] lemma kron_zero_left (y : EuclideanSpace ℂ J) : kron (0 : EuclideanSpace ℂ I) y = 0 := by
  apply PiLp.ext
  rintro ⟨i, j⟩
  simp

@[simp] lemma kron_zero_right (x : EuclideanSpace ℂ I) : kron x (0 : EuclideanSpace ℂ J) = 0 := by
  apply PiLp.ext
  rintro ⟨i, j⟩
  simp

lemma kron_add_left (x x' : EuclideanSpace ℂ I) (y : EuclideanSpace ℂ J) :
    kron (x + x') y = kron x y + kron x' y := by
  apply PiLp.ext
  rintro ⟨i, j⟩
  simp [add_mul]

lemma kron_add_right (x : EuclideanSpace ℂ I) (y y' : EuclideanSpace ℂ J) :
    kron x (y + y') = kron x y + kron x y' := by
  apply PiLp.ext
  rintro ⟨i, j⟩
  simp [mul_add]

lemma kron_smul_left (c : ℂ) (x : EuclideanSpace ℂ I) (y : EuclideanSpace ℂ J) :
    kron (c • x) y = c • kron x y := by
  apply PiLp.ext
  rintro ⟨i, j⟩
  simp [mul_assoc]

lemma kron_smul_right (c : ℂ) (x : EuclideanSpace ℂ I) (y : EuclideanSpace ℂ J) :
    kron x (c • y) = c • kron x y := by
  apply PiLp.ext
  rintro ⟨i, j⟩
  simp [mul_left_comm]

variable [Fintype I] [Fintype J]

lemma inner_kron (x : EuclideanSpace ℂ I) (y : EuclideanSpace ℂ J)
    (x' : EuclideanSpace ℂ I) (y' : EuclideanSpace ℂ J) :
    inner ℂ (kron x y) (kron x' y') = inner ℂ x x' * inner ℂ y y' := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, kron_apply,
    RCLike.inner_apply, map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma norm_kron (x : EuclideanSpace ℂ I) (y : EuclideanSpace ℂ J) :
    ‖kron x y‖ = ‖x‖ * ‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  simp only [mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, kron_apply,
    norm_mul, sum_mul, mul_sum]
  rw [sum_comm]

private lemma kron_basis (i : I) (j : J) :
    kron (EuclideanSpace.basisFun I ℂ i) (EuclideanSpace.basisFun J ℂ j) =
      EuclideanSpace.basisFun (I × J) ℂ (i, j) := by
  apply PiLp.ext
  rintro ⟨a, b⟩
  by_cases ha : a = i <;> by_cases hb : b = j <;>
    simp [EuclideanSpace.basisFun_apply, ha, hb]

variable {x : S → EuclideanSpace ℂ I} {y : S → EuclideanSpace ℂ J}

/-- Any family containing all simple tensors of spanning vectors spans
the product. No nonemptiness assumptions on the coordinate sets or the
index of either family are needed. -/
lemma Spans.of_tensors {T R : Type} {w : T → EuclideanSpace ℂ J}
    {z : R → EuclideanSpace ℂ (I × J)} (hx : Spans x) (hw : Spans w)
    (h : ∀ s t, ∃ u, z u = kron (x s) (w t)) : Spans z := by
  let L := Submodule.span ℂ (Set.range z)
  have h₁ (s : S) (t : T) : kron (x s) (w t) ∈ L := Submodule.subset_span (h s t)
  have h₂ (s : S) (v : EuclideanSpace ℂ J) : kron (x s) v ∈ L := by
    refine hw.induction (p := fun v => kron (x s) v ∈ L)
      (h₁ s) (by simp) ?_ ?_ v
    · intro a b ha hb
      rw [kron_add_right]
      exact L.add_mem ha hb
    intro c a ha
    rw [kron_smul_right]
    exact L.smul_mem c ha
  have h₃ (u : EuclideanSpace ℂ I) (v : EuclideanSpace ℂ J) : kron u v ∈ L := by
    refine hx.induction (p := fun u => kron u v ∈ L)
      (fun s => h₂ s v) (by simp) ?_ ?_ u
    · intro a b ha hb
      rw [kron_add_left]
      exact L.add_mem ha hb
    intro c a ha
    rw [kron_smul_left]
    exact L.smul_mem c ha
  apply Submodule.eq_top_iff'.mpr
  intro w
  rw [← (EuclideanSpace.basisFun (I × J) ℂ).sum_repr w]
  apply L.sum_mem
  rintro ⟨i, j⟩ _
  apply L.smul_mem
  rw [← kron_basis]
  exact h₃ _ _

/-- If the two source families span and their values can be attained
jointly then the paired tensor family spans the whole product. -/
lemma Spans.kron (hx : Spans x) (hy : Spans y)
    (hxy : ∀ s t, ∃ u, x u = x s ∧ y u = y t) :
    Spans (fun s => TensorTest.kron (x s) (y s)) := by
  refine hx.of_tensors hy ?_
  intro s t
  obtain ⟨u, hu, hv⟩ := hxy s t
  exact ⟨u, congrArg₂ TensorTest.kron hu hv⟩

lemma Spans.kron_independent {T : Type} {w : T → EuclideanSpace ℂ J}
    (hx : Spans x) (hw : Spans w) :
    Spans (fun p : S × T => TensorTest.kron (x p.1) (w p.2)) :=
  hx.of_tensors hw (fun s t => ⟨(s, t), rfl⟩)

end LogRank.TensorTest
