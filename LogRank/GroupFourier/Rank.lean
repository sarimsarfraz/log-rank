module

public import LogRank.GroupFourier.Orthogonal

/-!
# A diagonal compression inside the translation matrix

One nonzero matrix entry for each active label suffices to extract
a diagonal matrix of size the sum of the active degrees. Its diagonal
entries are nonzero multiples of the selected Fourier entries.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Matrix Classical
open Finset
namespace LogRank.GroupEntropy.Table

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)

def raw (f : G → ℂ) (a : A) (i j : Fin (P.dim a)) : ℂ :=
  ∑ g, f g * conj ((P.rep a).mat g i j)

theorem hat_raw (a : A) (f : G → ℂ) (i j : Fin (P.dim a)) :
    P.hat a f (j,i) = (P.dim a : ℂ)^2 / Fintype.card G *
      (P.raw f a i j / P.rootDim a) := by
  simp only [hat_coord,feat_apply,raw,mul_div_assoc',sum_div]

lemma active_raw {a : A} {f : G → ℂ} (ha : a ∈ P.active f) :
    ∃ i j, P.raw f a i j ≠ 0 := by
  by_contra! h
  apply (P.mem_active f a).mp ha
  ext ⟨j,i⟩
  rw [hat_raw,h,zero_div,mul_zero]
  rfl

lemma translated_raw (f : G → ℂ) (a : A) (i l : Fin (P.dim a)) (y : G) :
    (∑ x, conj ((P.rep a).mat x i l) * f (x * y)) =
      ∑ j, P.raw f a i j * (P.rep a).mat y l j := by
  rw [← Equiv.sum_comp (Equiv.mulRight y⁻¹)]
  simp only [Equiv.coe_mulRight, inv_mul_cancel_right, map_mul, URep.inv,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, map_sum, map_mul,
    starRingEnd_self_apply,raw,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma diagonal_test (f : G → ℂ) (a : A) (i j l m : Fin (P.dim a)) :
    (∑ y, (∑ x, conj ((P.rep a).mat x i l) * f (x * y)) *
      conj ((P.rep a).mat y m j)) =
    if l = m then P.raw f a i j * (Fintype.card G / (P.dim a : ℂ)) else 0 := by
  simp_rw [translated_raw,sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, P.entry_orth]
  by_cases h : l = m
  · simp [h,mul_ite]
  · simp [h]

lemma off_diagonal_test (f : G → ℂ) {a b : A} (h : a ≠ b) (i l : Fin (P.dim a))
    (j m : Fin (P.dim b)) :
    (∑ y, (∑ x, conj ((P.rep a).mat x i l) * f (x * y)) *
      conj ((P.rep b).mat y m j)) = 0 := by
  simp_rw [translated_raw,sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum,P.entry_orth_ne h,mul_zero,sum_const_zero]

def translation (f : G → ℂ) : Matrix G G ℂ := Matrix.of fun x y => f (x*y)

theorem degree_le_rank (f : G → ℂ) :
    ∑ a ∈ P.active f, P.dim a ≤ (translation f).rank := by
  let S := P.active f
  let I := (a : S) × Fin (P.dim a)
  choose i j hij using fun a : S => P.active_raw a.property
  let L : Matrix I G ℂ :=
    Matrix.of fun t x => conj ((P.rep t.1).mat x (i t.1) t.2)
  let R : Matrix G I ℂ :=
    Matrix.of fun y t => conj ((P.rep t.1).mat y t.2 (j t.1))
  let D (t : I) := P.raw f t.1 (i t.1) (j t.1) * (Fintype.card G / (P.dim t.1 : ℂ))
  have hd (t : I) : D t ≠ 0 := mul_ne_zero (hij t.1)
    (div_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (P.dim_ne _))
  have he : L * translation f * R = Matrix.diagonal D := by
    ext ⟨a,l⟩ ⟨b,m⟩
    simp only [Matrix.mul_apply, L, R, translation, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst b
      rw [diagonal_test]
      by_cases hl : l = m
      · subst m; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right hl]
        split
        next h => exact (hl (eq_of_heq (Sigma.mk.inj h).2)).elim
        rfl
    · have hn : (a:A) ≠ b := fun h => hab (Subtype.ext h)
      rw [off_diagonal_test _ f hn, ite_eq_right (fun h => hab (Sigma.mk.inj h).1)]
  have hr : (Matrix.diagonal D).rank ≤ (translation f).rank := by
    rw [← he]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hcard : Fintype.card I = ∑ a ∈ S, P.dim a := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact (sum_subtype S (fun _ => Iff.rfl) P.dim).symm
  rw [Matrix.rank_diagonal, Fintype.card_subtype] at hr
  rw [filter_true_of_mem (fun x _ => hd x),card_univ,hcard] at hr
  exact hr

theorem degree_le_real_rank (f : G → Bool) :
    ∑ a ∈ P.active (value f), P.dim a ≤ (productMatrix f).rank := by
  rw [← LogRank.rank_complexify]
  exact P.degree_le_rank (value f)

theorem magnitude_le_rank (f : G → Bool) :
    P.magnitude (value f) ≤ (productMatrix f).rank := by
  refine (P.magnitude_le f).trans ?_
  exact_mod_cast P.degree_le_real_rank f

end LogRank.GroupEntropy.Table
