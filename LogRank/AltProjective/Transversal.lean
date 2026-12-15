module

public import LogRank.AltProjective.Section

/-!
# Transversals with bounded support
-/

@[expose] public section
noncomputable section
namespace LogRank.AltProjective
open Finset Subgroup Equiv Equiv.Perm
open scoped Classical Pointwise commutatorElement

variable {α : Type} [Fintype α] [DecidableEq α] {s t : Finset α}
variable {E : Type} [Group E] {π : E →* alternatingGroup α} {a : α} {B : Finset α}
  {R : α → E} {g : alternatingGroup α}

lemma AA_apply_mem (hg : g ∈ AA s) (ha : a ∈ s) : g • a ∈ s := by
  change (g : Perm α) a ∈ s
  by_cases he : (g : Perm α) a = a
  · exact he.symm ▸ ha
  exact mem_AA.mp hg (apply_mem_support.mpr (mem_support.mpr he))

lemma AA_erase (hg : g ∈ AA s) (h : g • a = a) : g ∈ AA (s.erase a) :=
  mem_AA.mpr (subset_erase.mpr ⟨mem_AA.mp hg,fun ha => mem_support.mp ha h⟩)

lemma AA_send (h : 3 ≤ s.card) {x : α} (ha : a ∈ s) (hx : x ∈ s) :
    ∃ g ∈ AA s, g • a = x := by
  let _ := alternatingGroup.isPretransitive_of_three_le_card s (by simpa using h)
  obtain ⟨p,hp⟩ := MulAction.exists_smul_eq (alternatingGroup s) (⟨a,ha⟩ : s) (⟨x,hx⟩ : s)
  refine ⟨alternatingGroup.ofSubtype s p, ⟨p,rfl⟩,?_⟩
  change Perm.ofSubtype (p : Perm s) a = x
  rw [Equiv.Perm.ofSubtype_apply_of_mem _ ha]
  exact congrArg Subtype.val hp

/-- Choose a lift sending a to x. Its projection is allowed to move only
a, x and the fixed auxiliary set B. -/
structure Transversal (π : E →* alternatingGroup α) (a : α) (B : Finset α) (R : α → E) :
    Prop where
  local_mem : ∀ x, R x ∈ derived π (AA (insert a (insert x B)))
  sends : ∀ x, π (R x) • a = x

lemma Cover.transversal (c : Cover π) (a : α) (hb : 5 ≤ B.card) :
    ∃ R, Transversal π a B R := by
  have hv (x : α) : ∃ y ∈ derived π (AA (insert a (insert x B))), π y • a = x := by
    have h₀ : 5 ≤ (insert a (insert x B)).card :=
      hb.trans (card_le_card ((subset_insert x B).trans (subset_insert _ _)))
    obtain ⟨g,hg,he⟩ := AA_send (le_trans (by decide) h₀) (mem_insert_self a _)
      (mem_insert_of_mem (mem_insert_self x B))
    obtain ⟨y,hy,hπ⟩ := c.above (AA_perfect h₀) hg
    exact ⟨y,hy,by rw [hπ,he]⟩
  choose R hm he using hv
  exact ⟨R,hm,he⟩

lemma Transversal.mem (t : Transversal π a B R) (ha : a ∈ s) (hb : B ⊆ s)
    {x : α} (hx : x ∈ s) : R x ∈ derived π (AA s) :=
  derived_mono π (AA_mono (insert_subset_iff.mpr ⟨ha,insert_subset_iff.mpr ⟨hx,hb⟩⟩))
    (t.local_mem x)

lemma Transversal.image_mem (t : Transversal π a B R) (ha : a ∈ s) (hb : B ⊆ s)
    {x : α} (hx : x ∈ s) : π (R x) ∈ AA s :=
  derived_le π (AA s) (t.mem ha hb hx)

lemma Transversal.stabilizer (t : Transversal π a B R) (ha : a ∈ s) (hb : B ⊆ s)
    (hg : g ∈ AA s) : (π (R (g • a)))⁻¹ * g ∈ AA (s.erase a) := by
  refine AA_erase (mul_mem (inv_mem (t.image_mem ha hb (AA_apply_mem hg ha))) hg) ?_
  rw [mul_smul,inv_smul_eq_iff,t.sends]

lemma Transversal.correction (t : Transversal π a B R) (ha : a ∈ s) (hb : B ⊆ s)
    {x : α} (hx : x ∈ s) (hg : g ∈ AA s) :
    (π (R (g • x)))⁻¹ * g * π (R x) ∈ AA (s.erase a) := by
  have hi := t.image_mem ha hb hx
  have hj := t.image_mem ha hb (AA_apply_mem hg hx)
  refine AA_erase (mul_mem (mul_mem (inv_mem hj) hg) hi) ?_
  rw [mul_smul,t.sends,mul_smul,inv_smul_eq_iff,t.sends]

end LogRank.AltProjective
