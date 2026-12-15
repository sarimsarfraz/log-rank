module
public import LogRank.Interaction.Orbit.Dual
public import Mathlib.GroupTheory.Index

/-!
# The annihilator of a stable family of characters

We compute the exact index by summing the evaluation pairing in
the two orders. Neither side requires a choice of extension.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction
open Finset Real
open scoped Classical

variable {Q V : Type} [Group Q] [AddCommGroup V]
    (H : AddSubgroup (AddChar V ℂ))

def evaluation : V →+ AddChar H ℂ where
  toFun x := (AddChar.doubleDualEmb x).compAddMonoidHom H.subtype
  map_zero' := by ext; exact AddChar.map_zero_eq_one _
  map_add' x y := by ext; exact AddChar.map_add_eq_mul _ _ _

@[simp] theorem evaluation_apply (x : V) (χ : H) : evaluation H x χ = χ.val x := rfl

def annihilator : AddSubgroup V := (evaluation H).ker

@[simp] theorem mem_annihilator (x : V) :
    x ∈ annihilator H ↔ ∀ χ ∈ H, χ x = 1 := by
  rw [annihilator,AddMonoidHom.mem_ker]
  constructor
  · intro he χ hχ
    change evaluation H x ⟨χ,hχ⟩ = 1
    rw [he,AddChar.zero_apply]
  exact fun h => AddChar.ext _ _ fun χ => h χ χ.property

theorem annihilator_stable {ρ : Q →* AddMonoid.End V}
    (h : Stable (dualAction ρ) H) : Stable ρ (annihilator H) := by
  intro g x hx
  rw [mem_annihilator] at hx ⊢
  intro χ hχ
  simpa using hx _ (h g⁻¹ _ hχ)

variable [Fintype V]

theorem annihilator_card :
    Nat.card (annihilator H) * Nat.card H = Nat.card V := by
  have he (x : V) : ∑ χ : H, χ.val x =
      if x ∈ annihilator H then (Fintype.card H : ℂ) else 0 := by
    have h := AddChar.sum_eq_ite (evaluation H x)
    simp only [evaluation_apply] at h
    rw [h,annihilator,AddMonoidHom.mem_ker]
  have hx (χ : H) : ∑ x : V, χ.val x =
      if χ = 0 then (Fintype.card V : ℂ) else 0 := by
    rw [AddChar.sum_eq_ite]
    simp [show χ.val = 0 ↔ χ = 0 from ⟨fun h => Subtype.ext h,fun h => by rw [h]; rfl⟩]
  have h : (Fintype.card (annihilator H) : ℂ) * Fintype.card H = Fintype.card V := by
    calc
      _ = ∑ x : V, ∑ χ : H, χ.val x := by
        simp_rw [he]
        rw [← sum_filter]
        rw [sum_const,nsmul_eq_mul,
          ← Fintype.card_subtype (fun x => x ∈ annihilator H)]
      _ = _ := by rw [sum_comm]; simp_rw [hx]; simp
  simp only [Nat.card_eq_fintype_card]
  exact_mod_cast h

theorem annihilator_index : (annihilator H).index = Nat.card H :=
  Nat.eq_of_mul_eq_mul_left Nat.card_pos
    ((annihilator H).card_mul_index.trans (annihilator_card H).symm)

end LogRank.Interaction
