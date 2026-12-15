module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card

/-! A map with a one-element shortfall has exactly two removable arguments. -/
@[expose] public section
noncomputable section
namespace LogRank.Brouwer
open Finset
open scoped Classical


variable {A B : Type} [DecidableEq A] [DecidableEq B]
  {S : Finset A} {T : Finset B} {f : A → B} {x y : A}

def removals (S : Finset A) (f : A → B) (T : Finset B) :=
  S.filter fun x => (S.erase x).image f = T

@[simp] lemma mem_removals :
    x ∈ removals S f T ↔ x ∈ S ∧ (S.erase x).image f = T := by
  simp [removals]

lemma remove_duplicate (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (heq : f x = f y) :
    x ∈ removals S f (S.image f) := by
  refine mem_removals.mpr ⟨hx,Subset.antisymm (image_mono f (erase_subset _ _)) ?_⟩
  intro b hb
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  by_cases h : a = x
  · exact mem_image.mpr ⟨y,mem_erase.mpr ⟨hne.symm,hy⟩,heq.symm.trans (congrArg f h.symm)⟩
  exact mem_image_of_mem _ (mem_erase.mpr ⟨h,ha⟩)

lemma erase_inj (hc : T.card + 1 = S.card) (hx : x ∈ removals S f T) :
    Set.InjOn f ↑(S.erase x) := by
  obtain ⟨hx,he⟩ := mem_removals.mp hx
  apply card_image_iff.mp
  rw [he]
  exact Nat.add_right_cancel (hc.trans (card_erase_add_one hx).symm)

theorem two_removals (hc : (S.image f).card + 1 = S.card) :
    (removals S f (S.image f)).card = 2 := by
  obtain ⟨x,hx,y,hy,hn,he⟩ := exists_ne_map_eq_of_card_image_lt
    (show (S.image f).card < S.card by omega)
  refine card_eq_two.mpr ⟨x,y,hn,?_⟩
  ext z
  rw [mem_insert,mem_singleton]
  refine ⟨fun hz => ?_,?_⟩
  · by_contra! h
    exact hn (erase_inj hc hz (mem_erase.mpr ⟨h.1.symm,hx⟩)
      (mem_erase.mpr ⟨h.2.symm,hy⟩) he)
  rintro (rfl|rfl)
  · exact remove_duplicate hx hy hn he
  exact remove_duplicate hy hx hn.symm he.symm

end LogRank.Brouwer
