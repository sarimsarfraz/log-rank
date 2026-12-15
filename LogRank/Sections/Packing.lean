module
public import LogRank.Interaction.Refine.Generator
public import Mathlib.GroupTheory.Commutator.Basic

/-!
# Independent factors acting on cosets

Pack twice as many distinct left cosets each time a new factor cannot
be absorbed into M by the previously selected factors. A maximal packing
and a complementary packing together count every noncommuting factor.
-/
@[expose] public section
noncomputable section
namespace LogRank.Sections
open Subgroup Finset Real
open scoped Classical commutatorElement

variable {G H Q : Type} [Group G] [Group H] [Group Q] {B : ℝ}

variable {M L A : Subgroup G} {s t : Finset (Subgroup G)}

def Joined (s : Finset (Subgroup G)) : Subgroup G := s.sup id

lemma le_joined (h : L ∈ s) : L ≤ Joined s := Finset.le_sup (f := id) h

lemma joined_le (h : ∀ K ∈ s, K ≤ A) : Joined s ≤ A := Finset.sup_le h

lemma joined_mono (h : s ⊆ t) : Joined s ≤ Joined t :=
  joined_le fun _ hK => le_joined (h hK)

def Packed (M : Subgroup G) (s : Finset (Subgroup G)) : Prop :=
  ∃ W : Finset G, 2^s.card ≤ W.card ∧ (∀ x ∈ W, x ∈ Joined s) ∧
    Set.InjOn (QuotientGroup.mk (s := M)) (↑W)

lemma packed_empty (M : Subgroup G) : Packed M ∅ :=
  ⟨{1}, by simp, by simp, by simp⟩

lemma Packed.size [Finite G] (h : Packed M s) : (s.card:ℝ) ≤ 2 * log (M.index:ℝ) := by
  obtain ⟨W,hW,_,hi⟩ := h
  have hn : W.card ≤ M.index := by
    rw [index_eq_card]
    have h' := Nat.card_le_card_of_injective
      (fun x : W => QuotientGroup.mk (s := M) x.val)
      (fun a b e => Subtype.ext (hi a.property b.property e))
    rwa [show Nat.card W = W.card by rw [Nat.card_eq_fintype_card,Fintype.card_coe]] at h'
  exact Interaction.Refine.log_generator_count (hW.trans hn)

theorem Packed.insert (h : Packed M s) (hl : L ∉ s) (hc : Joined s ≤ centralizer L)
    {x : G} (hx : x ∈ L) (hn : ∀ t ∈ Joined s, x*t ∉ M) :
    Packed M (insert L s) := by
  obtain ⟨W,hW,hw,hi⟩ := h
  have ht (w : G) (h : w ∈ W) (v : G) (h' : v ∈ W) :
      QuotientGroup.mk (s := M) w ≠ QuotientGroup.mk (x*v) := by
    intro he
    have hm := QuotientGroup.eq.mp he
    have hh := mem_centralizer_iff.mp (hc ((Joined s).inv_mem (hw w h))) x hx
    rw [← mul_assoc,← hh,mul_assoc] at hm
    exact hn _ ((Joined s).mul_mem ((Joined s).inv_mem (hw w h)) (hw v h')) hm
  let T := W.image (fun v => x*v)
  have hd : Disjoint W T := by
    refine Finset.disjoint_left.mpr fun w hw' hwt => ?_
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hwt
    exact ht _ hw' _ hv rfl
  have he : T.card = W.card := card_image_of_injOn
    (fun _ _ _ _ e => mul_left_cancel e)
  refine ⟨W ∪ T,?_,?_,?_⟩
  · rw [card_insert_of_notMem hl,pow_succ,card_union_of_disjoint hd,he]
    omega
  · have hu := joined_mono (subset_insert L s)
    intro u h
    rcases mem_union.mp h with h|h
    · exact hu (hw u h)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact mul_mem (le_joined (mem_insert_self _ _) hx) (hu (hw v hv))
  intro u hu v hv h
  rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv
  · exact hi hu hv h
  · obtain ⟨v,hv',rfl⟩ := mem_image.mp hv
    exact False.elim (ht u hu v hv' h)
  · obtain ⟨u,hu',rfl⟩ := mem_image.mp hu
    exact False.elim (ht v hv u hu' h.symm)
  obtain ⟨v,hv',rfl⟩ := mem_image.mp hv
  obtain ⟨u,hu',rfl⟩ := mem_image.mp hu
  have hh := QuotientGroup.eq.mp h
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left] at hh
  exact congrArg (x * ·) (hi hu' hv' (QuotientGroup.eq.mpr hh))

end LogRank.Sections
