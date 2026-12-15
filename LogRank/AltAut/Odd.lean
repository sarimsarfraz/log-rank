module
public import LogRank.AltAut.Natural

/-! Splitting off odd conjugation in each alternating group. -/
@[expose] public section
noncomputable section
namespace LogRank.AltAut
open Equiv Equiv.Perm Finset
open scoped Classical Pointwise

open Subgroup MulAction
open scoped Nat commutatorElement

variable {α : Type} [Fintype α] [DecidableEq α]


theorem inner_index (hn : 7 ≤ Fintype.card α) :
    (MulAut.conj (G := alternatingGroup α)).range.index = 2 := by
  let _ : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hh : (natural hn).toMonoidHom.comp (alternatingGroup α).subtype =
      MulAut.conj (G := alternatingGroup α) :=
    MonoidHom.ext fun _ => MulAut.conjNormal_val
  rw [← hh, MonoidHom.range_comp,range_subtype]
  exact ((alternatingGroup α).index_map_equiv (natural hn)).trans
    alternatingGroup.index_eq_two

theorem exists_switch (α : Type) [Fintype α] [DecidableEq α] :
    ∃ p : Perm α, p * p = 1 ∧ (7 ≤ Fintype.card α → sign p = -1) := by
  by_cases h : 7 ≤ Fintype.card α
  · let _ : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x,y,hxy⟩ := exists_pair_ne α
    exact ⟨swap x y,swap_mul_self x y,fun _ => sign_swap hxy⟩
  exact ⟨1,one_mul _,fun hn => (h hn).elim⟩

def switch (α : Type) [Fintype α] [DecidableEq α] : Perm α := (exists_switch α).choose

lemma switch_switch (α : Type) [Fintype α] [DecidableEq α] :
    switch α * switch α = 1 := (exists_switch α).choose_spec.1

lemma switch_sign (hn : 7 ≤ Fintype.card α) :
    sign (switch α) = -1 := (exists_switch α).choose_spec.2 hn

def odd (α : Type) [Fintype α] [DecidableEq α] : MulAut (alternatingGroup α) :=
  MulAut.conjNormal (switch α)

lemma odd_odd (α : Type) [Fintype α] [DecidableEq α] : odd α * odd α = 1 := by
  rw [odd,← map_mul,switch_switch,map_one]

def two (α : Type) [Fintype α] [DecidableEq α] : Subgroup (MulAut (alternatingGroup α)) where
  carrier := {e | e = 1 ∨ e = odd α}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl|rfl) (rfl|rfl) <;> simp [odd_odd]
  inv_mem' := by
    rintro a (rfl|rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_right (odd_odd α))

theorem two_split (hn : 7 ≤ Fintype.card α) (a : MulAut (alternatingGroup α)) :
    ∃ g : alternatingGroup α, ∃ w ∈ two α, a = MulAut.conj g * w := by
  obtain ⟨p,rfl⟩ := natural_surjective hn a
  rcases Int.units_eq_one_or (sign p) with hp|hp
  · refine ⟨⟨p,mem_alternatingGroup.mpr hp⟩,1,one_mem _,?_⟩
    rw [mul_one,← MulAut.conjNormal_val]
  have hh : p * switch α ∈ alternatingGroup α := by
    rw [mem_alternatingGroup,map_mul,hp,switch_sign hn,neg_mul_neg,one_mul]
  refine ⟨⟨p * switch α,hh⟩,odd α,Or.inr rfl,?_⟩
  rw [← MulAut.conjNormal_val,odd,← map_mul]
  simp only [mul_assoc,switch_switch,mul_one]

theorem two_disjoint (hn : 7 ≤ Fintype.card α) (g : alternatingGroup α)
    (h : MulAut.conj g ∈ two α) : g = 1 := by
  rw [← MulAut.conjNormal_val] at h
  rcases h with he|he
  · exact Subtype.ext ((map_eq_one_iff _ (natural_injective hn)).mp he)
  have heq : (g : Perm α) = switch α := natural_injective hn he
  have hs := mem_alternatingGroup.mp g.property
  rw [heq,switch_sign hn] at hs
  norm_num at hs

end LogRank.AltAut
