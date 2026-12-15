module

public import LogRank.ActualSymplectic.Kernel

/-!
# A noncentral kernel identifies all nonzero directions
-/

@[expose] public section
noncomputable section
namespace LogRank.ActualSymplectic
open Matrix Subgroup Finset
open scoped Classical Matrix commutatorElement

variable {n F : Type} [Fintype n] [DecidableEq n] [Field F]

variable {Q : Type} [Group Q] (p : symplecticGroup n F →* Q)

/-- If a kernel element moves x off x's perpendicular space, the image of
every transvection with direction x commutes with all generator images.
A shear along x moves the image direction into any chosen perpendicular
space, while leaving the original direction fixed. -/
lemma image_commutes {g : symplecticGroup n F} (hg : p g = 1)
    {x : Vec n F} (hx : B (act g x) x ≠ 0)
    (a : F) (y : Vec n F) (b : F) : Commute (p (T x a)) (p (T y b)) := by
  by_cases hy : B y x = 0
  · exact (T_commute hy a b).map p
  let c := -B y (act g x) / (B (act g x) x * B y x)
  let t := T x c
  have hz : B y (act t (act g x)) = 0 := by
    rw [act_T,B_add',B_smul',mul_assoc,div_mul_cancel₀ _ (mul_ne_zero hx hy),add_neg_cancel]
  have he : p (T (act t (act g x)) a) = p (T x a) := by
    rw [← T_conj,map_mul,map_mul,image_move p hg,← map_mul,← map_mul,T_conj,T_fixed c (B_self x)]
  rw [← he]
  exact (T_commute hz a b).map p

variable [Finite F]

theorem equal_images (h : ¬ p.ker ≤ center (symplecticGroup n F))
    {y z : Vec n F} (hy : y ≠ 0) (hz : z ≠ 0) (a : F) : p (T y a) = p (T z a) := by
  obtain ⟨g,hg,x,hx⟩ : ∃ g : symplecticGroup n F, p g = 1 ∧ ∃ x, B (act g x) x ≠ 0 := by
    by_contra! he
    exact h (kernel_central p he)
  have h0 : x ≠ 0 := fun he => hx (by rw [he,B_zero'])
  have hh (v : Vec n F) (hv : v ≠ 0) : p (T v a) = p (T x a) := by
    obtain ⟨t,rfl⟩ := transitive h0 hv
    rw [← T_conj,map_mul,map_mul,map_inv,
      (commute_all p _ (image_commutes p hg hx a) t).symm.eq,mul_inv_cancel_right]
  exact (hh y hy).trans (hh z hz).symm


/-- Over fields of order at least four, rescaling the direction gives
all coefficients of a transvection in a noncentral kernel. -/
theorem collapse_field (h : ¬ p.ker ≤ center (symplecticGroup n F))
    (hq : 4 ≤ Nat.card F) (x : Vec n F) (a : F) : p (T x a) = 1 := by
  by_cases hx : x = 0
  · have he : T x a = 1 := act_ext fun _ => by simp [hx,act_T]
    rw [he,map_one]
  let _ := Fintype.ofFinite F
  have ht : ({0,1,-1} : Finset F).card < (univ : Finset F).card := by
    rw [Nat.card_eq_fintype_card] at hq
    rw [card_univ]
    exact lt_of_le_of_lt (card_insert_le _ _) (by
      have h' := card_insert_le (1:F) {(-1:F)}
      rw [card_singleton] at h'
      omega)
  obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card ht
  have hh : c ≠ 0 ∧ c ≠ 1 ∧ c ≠ -1 := by simpa using hc
  have hs : c^2-1 ≠ 0 := sub_ne_zero.mpr (fun h =>
    (sq_eq_one_iff.mp h).elim hh.2.1 hh.2.2)
  let b := a / (c^2 - 1)
  have he := equal_images p h (smul_ne_zero hh.1 hx) hx b
  rw [T_rescale] at he
  have hT : T x (c^2*b) * (T x b)⁻¹ = T x a := by
    rw [T_inv,T_mul,← sub_eq_add_neg,← sub_one_mul]
    exact congrArg (T x) (mul_div_cancel₀ _ hs)
  rw [← hT,map_mul,map_inv,he,mul_inv_cancel]

end LogRank.ActualSymplectic
