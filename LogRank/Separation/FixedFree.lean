module
public import LogRank.Separation.Indexed
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-! An abelian subgroup with a fixed-point-free group of automorphisms. -/
@[expose] public section
noncomputable section
namespace LogRank.Separation
open Real Finset Subgroup
open scoped Classical Matrix

variable {G S I : Type} [Group G] [Group S]

variable {H : Subgroup S} [IsMulCommutative H]

omit [IsMulCommutative H] in
/-- If a nonidentity element a fixes only the identity of H,
every member of H is the displacement of some h. -/
lemma displacement [Finite S] (a : normalizer (H:Set S))
    (ha : ∀ h ∈ H, (a:S)*h = h*a → h = 1) (z : H) :
    ∃ h : H, H.normalizerMonoidHom a h = h*z := by
  let σ := H.normalizerMonoidHom a
  let δ : H → H := fun h => h⁻¹*σ h
  have hh (x : H) (hx : σ x = x) : x = 1 := by
    have he : (a:S)*(x:S)*(a:S)⁻¹ = (x:S) := congrArg Subtype.val hx
    exact Subtype.ext (ha x x.property (mul_inv_eq_iff_eq_mul.mp he))
  have hi : Function.Injective δ := by
    intro x y he
    have ht : σ (x*y⁻¹) = x*y⁻¹ := by
      have hx : σ x = x * δ x := (mul_inv_cancel_left _ _).symm
      have hy : σ y = y * δ y := (mul_inv_cancel_left _ _).symm
      rw [map_mul,map_inv,hx,hy,he,mul_inv_rev,mul_assoc,← mul_assoc (δ y),
        mul_inv_cancel,one_mul]
    exact mul_inv_eq_one.mp (hh _ ht)
  obtain ⟨h,hh⟩ := Finite.surjective_of_injective hi z
  exact ⟨h,(inv_mul_eq_iff_eq_mul.mp hh)⟩

theorem fixed_free [Finite S] [Nontrivial H] (A : Subgroup S)
    (hn : A ≤ normalizer (H:Set S)) (hf : ∀ a ∈ A, a ≠ 1 → ∀ h ∈ H, a*h = h*a → h = 1)
    (hc : log (Nat.card S:ℝ) ≤ 10^6 * log (2*(Nat.card A:ℝ))^2) :
    ManySeparated S := by
  obtain ⟨z,hz⟩ := exists_ne (1:H)
  refine indexed H z z.property (fun h => hz (Subtype.ext h)) (fun x : A => x.val) ?_ hc
  intro i j hij
  let a := inclusion hn (j⁻¹*i)
  have ha : (a:S) ≠ 1 :=
    fun h => hij ((inv_mul_eq_one.mp (show j⁻¹*i = 1 from Subtype.ext h)).symm)
  obtain ⟨h,he⟩ := displacement a (hf _ (j⁻¹*i).property ha) z
  have h' : (j:S)⁻¹*i*h*((j:S)⁻¹*i)⁻¹ = (h:S)*z := congrArg Subtype.val he
  refine ⟨(i:S)*h*(i:S)⁻¹,h,h.property,inv_mul_cancel_right _ _,?_⟩
  rw [← h']
  group

end LogRank.Separation
