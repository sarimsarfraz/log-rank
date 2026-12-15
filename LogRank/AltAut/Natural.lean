module
public import LogRank.AltAut.Point

/-! Conjugation by permutations describes the full automorphism group. -/
@[expose] public section
noncomputable section
namespace LogRank.AltAut
open Equiv Equiv.Perm Finset
open scoped Classical Pointwise

open Subgroup MulAction
open scoped Nat commutatorElement

variable {α : Type} [Fintype α] [DecidableEq α]


theorem natural_injective (hn : 7 ≤ Fintype.card α) :
    Function.Injective (MulAut.conjNormal (H := alternatingGroup α)) := by
  have h₂ : IsMultiplyPretransitive (alternatingGroup α) α 2 := by
    have := alternatingGroup.isMultiplyPretransitive α
    apply isMultiplyPretransitive_of_le (n := Nat.card α - 2) _ (Nat.sub_le _ _)
    rw [Nat.card_eq_fintype_card]
    omega
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro p hp
  have h := MonoidHom.mem_ker.mp hp
  refine mem_bot.mpr (Equiv.ext fun x => ?_)
  change p x = x
  by_contra he
  obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card (s := {x,p x}) (t := univ) (by
    rw [card_univ]
    have hh := card_insert_le x {p x}
    rw [card_singleton] at hh
    omega)
  simp only [mem_insert,mem_singleton,not_or] at hb
  obtain ⟨g,hx,hb'⟩ := is_two_pretransitive_iff.mp h₂ (Ne.symm he) (Ne.symm hb.1)
  have hc : p * (g : Perm α) * p⁻¹ = g := by
    rw [← MulAut.conjNormal_apply, h, MulAut.one_apply]
  have heq := congrArg (fun q : Perm α => q x) (mul_inv_eq_iff_eq_mul.mp hc)
  change p ((g : Perm α) x) = (g : Perm α) (p x) at heq
  change (g : Perm α) x = x at hx
  change (g : Perm α) (p x) = b at hb'
  rw [hx,hb'] at heq
  exact hb.2 heq.symm

def natural (hn : 7 ≤ Fintype.card α) :
    Perm α ≃* MulAut (alternatingGroup α) :=
  MulEquiv.ofBijective _ ⟨natural_injective hn,natural_surjective hn⟩

end LogRank.AltAut
