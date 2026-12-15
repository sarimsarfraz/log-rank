module
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Isotropic vectors over finite fields

A dimension-three argument valid also in characteristic two.
The set of squares is larger than half the field, since the two
possible roots coincide at zero.
-/

@[expose] public section
noncomputable section
namespace LogRank.ClassicalDegree
open Module QuadraticMap
open scoped Classical

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]


section Squares
open Finset

lemma squares_large [Fintype F] : Fintype.card F < 2 * (univ.image (fun x : F => x^2)).card := by
  let S := univ.image (fun x : F => x^2)
  let f := Function.invFun (fun x : F => x^2)
  have hf (x : F) : f (x^2)^2 = x^2 := Function.invFun_eq ⟨x,rfl⟩
  let P := S.image f
  let N := S.image (fun z => - f z)
  have hu : P ∪ N = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    have h : x^2 ∈ S := mem_image.mpr ⟨x,mem_univ _,rfl⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hf x) with hx|hx
    · exact mem_union_left _ (mem_image.mpr ⟨x^2,h,hx⟩)
    exact mem_union_right _ (mem_image.mpr ⟨x^2,h,by rw [hx,neg_neg]⟩)
  have hi : 0 < (P ∩ N).card := by
    have hz : f (0^2) = 0 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hf 0) with h|h <;> simpa using h
    have h : (0:F)^2 ∈ S := mem_image.mpr ⟨0,mem_univ _,rfl⟩
    exact card_pos.mpr ⟨0,mem_inter.mpr ⟨mem_image.mpr ⟨0^2,h,hz⟩,
      mem_image.mpr ⟨0^2,h,by rw [hz,neg_zero]⟩⟩⟩
  have hp : P.card ≤ S.card := card_image_le
  have hn : N.card ≤ S.card := card_image_le
  have hc := card_union_add_card_inter P N
  rw [hu,card_univ] at hc
  change _ < 2 * S.card
  omega

lemma two_squares [Finite F] {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (z : F) :
    ∃ a b : F, a^2 * x + b^2 * y = z := by
  let _ := Fintype.ofFinite F
  let S := univ.image (fun w : F => w^2)
  let P := S.image (fun w => w*x)
  let N := S.image (fun w => z-w*y)
  have hp : P.card = S.card :=
    card_image_of_injective _ fun _ _ h => mul_right_cancel₀ hx h
  have hn : N.card = S.card :=
    card_image_of_injective _ fun _ _ h => mul_right_cancel₀ hy (sub_right_injective h)
  have hi : ¬Disjoint P N := by
    intro h
    have hc := card_le_univ (P ∪ N)
    rw [card_union_of_disjoint h,hp,hn,← two_mul] at hc
    exact not_lt_of_ge hc squares_large
  obtain ⟨u,hu,hv⟩ := not_disjoint_iff.mp hi
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
  obtain ⟨a,_,rfl⟩ := mem_image.mp hp
  obtain ⟨q,hq,h⟩ := mem_image.mp hv
  obtain ⟨b,_,rfl⟩ := mem_image.mp hq
  exact ⟨a,b,eq_sub_iff_add_eq.mp h.symm⟩

lemma char_two_square [Finite F] (h : (2:F) = 0) (z : F) : ∃ x : F, x^2 = z := by
  refine (Finite.injective_iff_surjective (f := fun x : F => x^2)).mp ?_ z
  intro x y he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h'|h'
  · exact h'
  rw [h',neg_eq_iff_add_eq_zero,← two_mul,h,zero_mul]

end Squares

variable [FiniteDimensional F V] [Finite F]

theorem isotropic (Q : QuadraticForm F V) (hd : 3 ≤ finrank F V) :
    ∃ x, x ≠ 0 ∧ Q x = 0 := by
  rw [← not_anisotropic_iff_exists]
  intro ha
  let _ : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank F V)
  obtain ⟨x,hx⟩ := exists_ne (0:V)
  have hn : ¬ (Q.polarBilin x).ker ≤ Submodule.span F {x} := by
    intro h
    have h₁ := Submodule.finrank_mono h
    have h₂ := (Q.polarBilin x).finrank_range_add_finrank_ker
    have h₃ := (Q.polarBilin x).range.finrank_le
    rw [finrank_self] at h₃
    rw [finrank_span_singleton hx] at h₁
    omega
  obtain ⟨y,hy,hxy⟩ := Set.not_subset.mp hn
  have hy' : y ≠ 0 := by rintro rfl; exact hxy (Submodule.zero_mem _)
  have hxy' : polar Q x y = 0 := hy
  have hqx : Q x ≠ 0 := fun h => hx (ha _ h)
  have hqy : Q y ≠ 0 := fun h => hy' (ha _ h)
  by_cases hc : (2:F) = 0
  · obtain ⟨a,h⟩ := char_two_square hc (-Q y / Q x)
    have hz : a • x + y = 0 := by
      apply ha
      rw [QuadraticMap.map_add Q,Q.map_smul,polar_smul_left,hxy',smul_zero,add_zero,
        smul_eq_mul,← pow_two,h,div_mul_cancel₀ _ hqx,neg_add_cancel]
    exact hxy (Submodule.mem_span_singleton.mpr ⟨-a,by rw [neg_smul,neg_eq_iff_add_eq_zero]; exact hz⟩)
  let f := (Q.polarBilin x).prod (Q.polarBilin y)
  have hker : f.ker ≠ ⊥ := by
    intro h
    have hh := f.finrank_range_add_finrank_ker
    have hu := f.range.finrank_le
    rw [Submodule.finrank_eq_zero.mpr h] at hh
    rw [finrank_prod,finrank_self] at hu
    omega
  obtain ⟨z,hz,hz'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hxz : polar Q x z = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hz)
  have hyz : polar Q y z = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hz)
  obtain ⟨a,b,he⟩ := two_squares hqx hqy (-Q z)
  have hzv : (a • x + b • y) + z = 0 := by
    apply ha
    rw [QuadraticMap.map_add Q,QuadraticMap.map_add Q,Q.map_smul,Q.map_smul,
      polar_add_left,polar_smul_left,polar_smul_right,polar_smul_left,polar_smul_left,
      hxy',hxz,hyz]
    simpa [pow_two] using eq_neg_iff_add_eq_zero.mp he
  have hqz : Q z ≠ 0 := fun h => hz' (ha _ h)
  have hp := congrArg (Q.polarBilin z) hzv
  rw [map_add,map_add,map_smul,map_smul,map_zero,polarBilin_apply_apply,polarBilin_apply_apply,
    polarBilin_apply_apply,polar_comm Q z x,polar_comm Q z y,hxz,hyz,polar_self,smul_zero,smul_zero,
    zero_add,zero_add,two_nsmul,← two_mul] at hp
  exact mul_ne_zero hc hqz hp

end LogRank.ClassicalDegree
