module
public import LogRank.Brouwer.Extensions
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Powerset

/-! Counting full cells and faces missing a single color. -/
@[expose] public section
noncomputable section
namespace LogRank.Brouwer.Orders
open Finset
open scoped Classical

variable {I W L : Type} [LinearOrder L] {s : Orders I W L}
  {X Y : Finset W} {v w : W} {i j : I}
variable [DecidableEq W] [DecidableEq I] [Fintype I] [Fintype W]
  {f : W → I}

def faces (s : Orders I W L) (f : W → I) (i : I) : Finset (Finset W) :=
  univ.filter fun X => s.Dominant X ∧ X.card+1 = Fintype.card I ∧ X.image f = univ.erase i

def cells (s : Orders I W L) (f : W → I) (i : I) : Finset (Finset W) :=
  univ.filter fun X => s.Dominant X ∧ X.card = Fintype.card I ∧ X.image f = univ.erase i

omit [DecidableEq W] in
@[simp] lemma mem_faces : X ∈ s.faces f i ↔
    s.Dominant X ∧ X.card+1 = Fintype.card I ∧ X.image f = univ.erase i :=
  by simp [faces]

omit [DecidableEq W] in
@[simp] lemma mem_cells : X ∈ s.cells f i ↔
    s.Dominant X ∧ X.card = Fintype.card I ∧ X.image f = univ.erase i :=
  by simp [cells]

lemma exterior_face (hc : ∀ i, f (s.d i) = i) (i : I) :
    s.exterior i ∈ s.faces f i := by
  refine mem_faces.mpr ⟨s.exterior_dom i,?_,?_⟩
  · rw [exterior,card_image_of_injective _ s.distinct,card_erase_add_one (mem_univ _),card_univ]
  rw [exterior,image_image,show f ∘ s.d = id from funext hc,image_id]

omit [Fintype W] in
lemma real_or_exterior (hc : ∀ i, f (s.d i) = i) (he : X.image f = univ.erase i)
    (hne : X ≠ s.exterior i) : ∃ v ∈ X, s.RealPoint v := by
  by_contra! h
  apply hne
  have hd (v : W) (hv : v ∈ X) : s.d (f v) = v := by
    have hh := h v hv
    unfold RealPoint at hh
    push Not at hh
    obtain ⟨j,rfl⟩ := hh
    rw [hc]
  rw [exterior,← he,image_image]
  exact (image_congr (g := id) (fun v hv => hd v hv)).trans image_id
    |>.symm

lemma odd_count (hc : ∀ i, f (s.d i) = i) (i : I) :
    ∑ X ∈ s.faces f i, (s.extensions X).card =
      ((s.faces f i).erase (s.exterior i)).card * 2 + 1 := by
  rw [← sum_erase_add _ _ (exterior_face hc i),one_extension]
  congr 1
  calc
    _ = ∑ _X ∈ (s.faces f i).erase (s.exterior i), (2:ℕ) := by
      apply sum_congr rfl
      intro X hX
      obtain ⟨hne,hh⟩ := mem_erase.mp hX
      obtain ⟨h,hc',he⟩ := mem_faces.mp hh
      obtain ⟨v,hv,hr⟩ := real_or_exterior hc he hne
      exact two_extensions h hc' hv hr
    _ = _ := by rw [sum_const]; rfl

lemma even_count (s : Orders I W L) (f : W → I) (i : I) :
    ∑ Y ∈ s.cells f i, (removals Y f (Y.image f)).card = (s.cells f i).card * 2 := by
  calc
    _ = ∑ _Y ∈ s.cells f i, (2:ℕ) := by
      apply sum_congr rfl
      intro Y hY
      obtain ⟨_,hh,he⟩ := mem_cells.mp hY
      apply two_removals
      rw [he,card_erase_add_one (mem_univ _),card_univ,hh]
    _ = _ := by rw [sum_const]; rfl

end LogRank.Brouwer.Orders
