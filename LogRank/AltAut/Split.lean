module
public import LogRank.AltAut.Odd
public import LogRank.AltAut.Permuted

/-! Automorphism complements for alternating powers, compatible with all normal quotients. -/
@[expose] public section
noncomputable section
namespace LogRank.AltAut
open Equiv Equiv.Perm Finset
open scoped Classical Pointwise

open Subgroup MulAction
open scoped Nat commutatorElement

variable {α I : Type} [Fintype α] [DecidableEq α]


/-- Permutations of the factors combined with a fixed choice of odd
conjugation or the identity on each factor. -/
def W (α I : Type) [Fintype α] [DecidableEq α] :
    Subgroup (MulAut (I → alternatingGroup α)) := permuted (two α) I

theorem single_action [DecidableEq I] {w : MulAut (I → alternatingGroup α)}
    (hw : w ∈ W α I) (i : I) :
    ∃ j, ∃ e : MulAut (alternatingGroup α), (e = 1 ∨ e = odd α) ∧
      ∀ t : alternatingGroup α, w (Pi.mulSingle i t) = Pi.mulSingle j (e t) := by
  obtain ⟨j,e,he,ht⟩ := single (C := two α) hw i
  exact ⟨j,e,he,ht⟩

variable [Finite I]

theorem split (hn : 7 ≤ Fintype.card α) (a : MulAut (I → alternatingGroup α)) :
    ∃ g, ∃ w ∈ W α I, a = MulAut.conj g * w := by
  have hn' : 5 ≤ Nat.card α := by rw [Nat.card_eq_fintype_card]; omega
  have := alternatingGroup.isSimpleGroup hn'
  exact permuted_split (commutator_alternatingGroup_eq_top hn') (two_split hn) a

/-- An element inducing the same automorphism as a member of W on
a quotient is trivial in the quotient. -/
theorem quotient (hn : 7 ≤ Fintype.card α) {w : MulAut (I → alternatingGroup α)}
    (hw : w ∈ W α I) (K : Subgroup (I → alternatingGroup α)) [K.Normal]
    (g : I → alternatingGroup α) (he : ∀ x, w x * (g*x*g⁻¹)⁻¹ ∈ K) : g ∈ K := by
  have hn' : 5 ≤ Nat.card α := by rw [Nat.card_eq_fintype_card]; omega
  have := alternatingGroup.isSimpleGroup hn'
  exact permuted_quotient (commutator_alternatingGroup_eq_top hn') (two_disjoint hn) hw K g he

theorem disjoint (hn : 7 ≤ Fintype.card α) (g : I → alternatingGroup α)
    (h : MulAut.conj g ∈ W α I) : g = 1 := by
  exact mem_bot.mp (quotient hn h ⊥ g (fun x => by simp [MulAut.conj_apply]))

end LogRank.AltAut
