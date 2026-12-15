module
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! Disjoint blocks of points and simultaneous conjugacy by an even permutation. -/
@[expose] public section
noncomputable section
namespace LogRank.AltTuple
open Equiv Equiv.Perm Finset
open scoped Classical Pointwise

variable {I X : Type}

theorem blocks_indexed (I X : Type) [Fintype I] [Fintype X] {k : ℕ}
    (h : k*Fintype.card I ≤ Fintype.card X) :
    ∃ B : I → Finset X, (∀ i, (B i).card = k) ∧
      Pairwise (fun i j => _root_.Disjoint (B i) (B j)) := by
  have hc : Fintype.card (Fin k × I) ≤ Fintype.card X := by
    rwa [Fintype.card_prod,Fintype.card_fin]
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  let g : I → (Fin k ↪ X) := fun i => ⟨fun t => f (t,i),fun _ _ h =>
    congrArg Prod.fst (f.injective h)⟩
  refine ⟨fun i => univ.map (g i),fun i => by rw [card_map,card_univ,Fintype.card_fin],?_⟩
  intro i j hij
  refine Finset.disjoint_left.mpr ?_
  intro a ha hb
  obtain ⟨s,_,rfl⟩ := mem_map.mp ha
  obtain ⟨t,_,he⟩ := mem_map.mp hb
  exact hij (congrArg Prod.snd (f.injective he.symm))

theorem blocks (X : Type) [Fintype X] {k n : ℕ}
    (h : k*n ≤ Fintype.card X) :
    ∃ B : Fin n → Finset X, (∀ i, (B i).card = k) ∧
      Pairwise (fun i j => _root_.Disjoint (B i) (B j)) :=
  blocks_indexed (Fin n) X (by rwa [Fintype.card_fin])

variable {B C : I → Finset X}

lemma union_injective (hB : Pairwise (fun i j => _root_.Disjoint (B i) (B j))) :
    Function.Injective (fun a : Σ i, B i => (a.2:X)) := by
  rintro ⟨i,x,hx⟩ ⟨j,y,hy⟩ (e : x=y)
  subst y
  have h : i = j := by_contra fun hn => Finset.disjoint_left.mp (hB hn) hx hy
  subst j
  rfl

lemma extend_blocks [Fintype I]
    (hB : Pairwise (fun i j => _root_.Disjoint (B i) (B j)))
    (hC : Pairwise (fun i j => _root_.Disjoint (C i) (C j)))
    (hc : ∀ i, (B i).card = (C i).card) :
    ∃ g : Perm X, ∀ i, ∀ x ∈ B i, g x ∈ C i := by
  let f : ∀ i, B i ≃ C i := fun i => Fintype.equivOfCardEq
    (by rw [Fintype.card_coe,Fintype.card_coe,hc])
  let e := Equiv.sigmaCongrRight f
  obtain ⟨g,hg⟩ := Perm.exists_extending_pair _ _
    (union_injective hB) ((union_injective hC).comp e.injective)
  refine ⟨g,fun i x hx => ?_⟩
  change g (⟨x,hx⟩ : B i).val ∈ C i
  have hh : g x = (f i ⟨x,hx⟩).val := hg ⟨i,x,hx⟩
  rw [hh]
  exact (f i ⟨x,hx⟩).property

theorem conj_blocks [Fintype I] [Fintype X] [DecidableEq X]
    (hB : Pairwise (fun i j => _root_.Disjoint (B i) (B j)))
    (hC : Pairwise (fun i j => _root_.Disjoint (C i) (C j)))
    (hc : ∀ i, (B i).card = (C i).card) (hk : ∀ i, 2 ≤ (B i).card) :
    ∃ g : alternatingGroup X, ∀ i, g • B i = C i := by
  rcases isEmpty_or_nonempty I with h | hi
  · exact ⟨1,isEmptyElim⟩
  obtain ⟨i⟩ := hi
  obtain ⟨g,hg⟩ := extend_blocks hB hC hc
  suffices ∃ p : alternatingGroup X, ∀ j, ∀ x ∈ B j, (p : Perm X) x ∈ C j by
    obtain ⟨p,hp⟩ := this
    refine ⟨p,fun j => Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_smul_finset.mp hx
      exact hp j y hy
    rw [Finset.card_smul_finset,hc]
  rcases Int.units_eq_one_or g.sign with h | h
  · exact ⟨⟨g,mem_alternatingGroup.mpr h⟩,hg⟩
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (hk i)
  have hs : g * swap a b ∈ alternatingGroup X := by
    rw [mem_alternatingGroup,map_mul,sign_swap hab,h,neg_mul_neg,one_mul]
  refine ⟨⟨_,hs⟩,fun j x hx => hg j _ ?_⟩
  rw [swap_apply_def]
  by_cases hj : j=i
  · subst j
    split_ifs <;> assumption
  have ha' : x ≠ a := fun he => Finset.disjoint_left.mp (hB hj) hx (he.symm ▸ ha)
  have hb' : x ≠ b := fun he => Finset.disjoint_left.mp (hB hj) hx (he.symm ▸ hb)
  rwa [ite_eq_right ha',ite_eq_right hb']

end LogRank.AltTuple
