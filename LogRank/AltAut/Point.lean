module
public import LogRank.AltAut.Index

/-! Automorphisms in degree at least seven preserve point stabilizers. -/
@[expose] public section
noncomputable section
namespace LogRank.AltAut
open Equiv Equiv.Perm Finset
open scoped Classical Pointwise

open Subgroup MulAction
open scoped Nat commutatorElement

variable {α : Type} [Fintype α] [DecidableEq α]

open AltProjective

lemma pretransitive (hn : 7 ≤ Fintype.card α) :
    IsPretransitive (alternatingGroup α) α :=
  alternatingGroup.isPretransitive_of_three_le_card α
    (by rw [Nat.card_eq_fintype_card]; omega)

lemma point_stabilizer (x : α) :
    AA ({x} : Finset α)ᶜ = stabilizer (alternatingGroup α) x := by
  ext g
  rw [mem_AA,mem_stabilizer_iff]
  change _ ↔ (g : Perm α) x = x
  rw [← notMem_support]
  constructor
  · intro h hx
    exact mem_compl.mp (h hx) (mem_singleton_self _)
  intro h y hy
  rw [mem_compl,mem_singleton]
  exact fun he => h (he ▸ hy)

theorem stabilizer_point (hn : 7 ≤ Fintype.card α) (e : MulAut (alternatingGroup α)) (x : α) :
    ∃ y : α, ∀ g : alternatingGroup α, g • x = x → e g • y = y := by
  let H := (stabilizer (alternatingGroup α) x).map e.toMonoidHom
  let _ := pretransitive hn
  let _ : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hi : H.index = Fintype.card α := by
    exact ((stabilizer _ x).index_map_equiv e).trans
      ((index_stabilizer_of_transitive _ x).trans Nat.card_eq_fintype_card)
  have ht : ¬ IsPretransitive (H.map (alternatingGroup α).subtype) α := by
    intro h
    have h₁ : ThreeGenerated (H.map (alternatingGroup α).subtype) := by
      unfold H
      rw [← point_stabilizer]
      exact three_image _ hn e
    have he : (⊤ : Subgroup (alternatingGroup α)) ≤ H := by
      rw [← map_le_map_iff_of_injective (alternatingGroup α).subtype_injective,Subgroup.map_top,
        range_subtype]
      exact h₁.alternating h
    rw [index_eq_one.mpr (top_unique he)] at hi
    omega
  obtain ⟨y,hy⟩ := intransitive_fixed hn hi.le ht
  exact ⟨y,fun g hg => hy _ ⟨g,mem_stabilizer_iff.mpr hg,rfl⟩⟩

theorem point_equivariant (hn : 7 ≤ Fintype.card α) (e : MulAut (alternatingGroup α)) :
    ∃ f : Perm α, ∀ (g : alternatingGroup α) x, f (g • x) = e g • f x := by
  let _ := pretransitive hn
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
  obtain ⟨b,hb⟩ := stabilizer_point hn e a
  choose p hp using (fun x => exists_smul_eq (alternatingGroup α) a x)
  let f := fun x => e (p x) • b
  have he (g : alternatingGroup α) (x : α) : f (g • x) = e g • f x := by
    have hm : ((p (g • x))⁻¹*(g*p x)) • a = a := by
      rw [mul_smul,mul_smul,hp,inv_smul_eq_iff,hp]
    have hh := hb _ hm
    rw [map_mul,map_inv,map_mul,mul_smul,mul_smul,inv_smul_eq_iff] at hh
    exact hh.symm
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨g,hg⟩ := exists_smul_eq (alternatingGroup α) (f a) y
    exact ⟨e.symm g • a,by rw [he,e.apply_symm_apply,hg]⟩
  exact ⟨Equiv.ofBijective f hs.bijective_of_finite,he⟩

theorem natural_surjective (hn : 7 ≤ Fintype.card α) :
    Function.Surjective (MulAut.conjNormal (H := alternatingGroup α)) := by
  intro e
  obtain ⟨f,hf⟩ := point_equivariant hn e
  refine ⟨f,?_⟩
  ext g : 1
  apply Subtype.ext
  rw [MulAut.conjNormal_apply]
  apply mul_inv_eq_iff_eq_mul.mpr
  exact Equiv.ext fun x => hf g x

end LogRank.AltAut
