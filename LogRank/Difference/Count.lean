module
public import LogRank.DifferenceSpec
public import LogRank.GroupEntropy.Images
public import LogRank.TwoThirds.Interpolation

/-! The character on a set of differences has rank at most the square of the degree. -/
@[expose] public section
noncomputable section
namespace LogRank.Difference
open Real Finset Subgroup GroupEntropy TwoThirds
open scoped Classical Matrix

variable {G S I : Type} [Group G] [Group S]

variable {ι : Type} [Fintype ι] [DecidableEq ι] (U : URep S ι) {X T : Finset S}

lemma factors (x : I → S) :
    Factors (fun i j => U.chi ((x i)⁻¹*x j)) (Fintype.card ι ^ 2) := by
  refine ⟨ι × ι,inferInstance,by rw [sq,Fintype.card_prod],
    fun p i => U.mat (x i)⁻¹ p.1 p.2,fun p j => U.mat (x j) p.2 p.1,?_⟩
  intro i j
  simp only [URep.chi,map_mul,Fintype.sum_prod_type,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]

lemma values (h : DifferenceCover X T) (x y : X) (hne : x ≠ y) :
    U.chi ((x:S)⁻¹ * y) ∈ T.image U.chi := by
  obtain ⟨t,ht,hc⟩ := h.2 x x.property y y.property (fun he => hne (Subtype.ext he))
  obtain ⟨z,rfl⟩ := isConj_iff.mp hc
  exact mem_image.mpr ⟨_,ht,U.chi_conj _ _⟩

lemma misses (h : DifferenceCover X T) (hu : Function.Injective U.mat) :
    U.chi 1 ∉ T.image U.chi := by
  intro he
  obtain ⟨t,ht,hh⟩ := mem_image.mp he
  have he' : t = 1 := (map_eq_one_iff _ hu).mp ((U.chi_id_iff t).mp hh)
  exact h.1 (he' ▸ ht)

theorem count (h : DifferenceCover X T) (hu : Function.Injective U.mat) :
    X.card ≤ (Fintype.card ι ^ 2 + 1)^T.card := by
  have he := ((factors U (fun x : X => x.val)).interpolate (U.chi 1) (T.image U.chi)).rank_le
  have hm : Matrix.of (fun x y : X => ∏ z ∈ T.image U.chi,
      (U.chi 1 - z)⁻¹ * (U.chi ((x:S)⁻¹*y) - z)) = 1 := by
    ext x y
    rw [Matrix.of_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst y
      rw [ite_eq_left rfl,inv_mul_cancel]
      exact prod_eq_one (fun z hz => inv_mul_cancel₀ (sub_ne_zero.mpr
        (fun h' => misses U h hu (h'.symm ▸ hz))))
    rw [ite_eq_right hxy]
    exact prod_eq_zero (values U h x y hxy) (by simp)
  rw [hm,Matrix.rank_one,Fintype.card_coe] at he
  exact he.trans (Nat.pow_le_pow_right (by omega) card_image_le)

end LogRank.Difference
