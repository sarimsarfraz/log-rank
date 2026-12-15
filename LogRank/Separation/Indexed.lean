module
public import LogRank.SeparationSpec

/-! Passing from a family of separating tests to a set of distinct elements. -/
@[expose] public section
noncomputable section
namespace LogRank.Separation
open Real Finset Subgroup
open scoped Classical Matrix

variable {G S I : Type} [Group G] [Group S]

theorem indexed [Finite I] [Nonempty I] (H : Subgroup S) [IsMulCommutative H] (z : S)
    (hz : z ∈ H) (hne : z ≠ 1) (g : I → S)
    (ht : ∀ i j, i ≠ j → ∃ t : S, ∃ h ∈ H,
      t * g i = g i * h ∧ t * g j = g j * (h * z))
    (hc : log (Nat.card S:ℝ) ≤ 10^6 * log (2*(Nat.card I:ℝ))^2) : ManySeparated S := by
  let _ := Fintype.ofFinite I
  have hi : Function.Injective g := by
    intro i j he
    by_contra h
    obtain ⟨t,u,_,hx,hy⟩ := ht i j h
    rw [he,hy] at hx
    exact hne (mul_eq_left.mp (mul_left_cancel hx))
  refine ⟨H,inferInstance,z,univ.image g,hz,hne,univ_nonempty.image g,?_,?_⟩
  · intro x hx y hy hxy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    obtain ⟨t,u,hu,hx,hy⟩ := ht i j (fun he => hxy (congrArg g he))
    exact ⟨u,hu,by rw [← hx,← hy,mul_inv_cancel_right,mul_inv_cancel_right]⟩
  rw [card_image_of_injective _ hi,card_univ,← Nat.card_eq_fintype_card]
  exact hc

end LogRank.Separation
