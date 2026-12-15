module

public import LogRank.Interaction.Transport.Types

/-!
# One subgroup test per orbit

Transitivity for the stabilizer at one endpoint passes to every
translate, since the set of noise types is invariant.
-/
@[expose] public section
noncomputable section
namespace LogRank.Interaction
open GroupEntropy Finset
open scoped Classical

variable {G V A : Type} [Group G] [AddCommGroup V] (ρ : G →* AddMonoid.End V)
  (σ : G →* Equiv.Perm A)

def fixes (x : V) : Subgroup G where
  carrier := {g | ρ g x = x}
  one_mem' := act_one ρ x
  mul_mem' {g h} hg hh := (act_mul ρ g h x).trans ((congrArg (ρ g) hh).trans hg)
  inv_mem' {g} hg := (congrArg (ρ g⁻¹) hg.symm).trans (act_inv ρ g x)

@[simp] theorem mem_fixes (x : V) (g : G) : g ∈ fixes ρ x ↔ ρ g x = x := Iff.rfl

theorem fixes_index {X : Finset V} {x : V} (hX : ∀ g, ρ g x ∈ X) :
    (fixes ρ x).index ≤ X.card := by
  let f (i : G ⧸ fixes ρ x) : ↥X := ⟨ρ i.out x,hX _⟩
  have hi : Function.Injective f := by
    intro i j hij
    have h : ρ i.out x = ρ j.out x := congrArg Subtype.val hij
    have hm : i.out⁻¹ * j.out ∈ fixes ρ x := by
      rw [mem_fixes,act_mul,← h,act_inv]
    exact (Quotient.out_eq i).symm.trans ((QuotientGroup.eq.mpr hm).trans (Quotient.out_eq j))
  rw [Subgroup.index_eq_card]
  simpa only [Nat.card_eq_fintype_card (α := ↥X),Fintype.card_coe] using
    Nat.card_le_card_of_injective f hi

theorem TransitiveAt.translate {S : Finset A} {x : V}
    (h : TransitiveAt ρ σ S x) (hi : ∀ g a, σ g a ∈ S ↔ a ∈ S) (g : G) :
    TransitiveAt ρ σ S (ρ g x) := by
  intro a ha b hb
  obtain ⟨k,hk,hs⟩ := h _ ((hi g⁻¹ a).mpr ha) _ ((hi g⁻¹ b).mpr hb)
  refine ⟨g*k*g⁻¹,?_,?_⟩
  · rw [act_mul,act_inv,act_mul,hk]
  · rw [map_mul,Equiv.Perm.mul_apply,map_mul,Equiv.Perm.mul_apply,hs,
      ← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one]
    rfl

end LogRank.Interaction
