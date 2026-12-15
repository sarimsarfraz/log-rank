module
public import LogRank.Brouwer.Redundant

/-! Finite orders with one auxiliary boundary point in each coordinate. -/
@[expose] public section
noncomputable section
namespace LogRank.Brouwer
open Finset
open scoped Classical


structure Orders (I W L : Type) [LinearOrder L] where
  score : I → W → L
  inj : ∀ i, Function.Injective (score i)
  d : I → W
  distinct : Function.Injective d
  low : ∀ i w, score i (d i) ≤ score i w
  high : ∀ i j, i ≠ j → ∀ w, (∀ k, d k ≠ w) → score i w < score i (d j)
  point : ∃ w, ∀ i, d i ≠ w

namespace Orders
variable {I W L : Type} [LinearOrder L] {s : Orders I W L}
  {X Y : Finset W} {v w : W} {i j : I}

def RealPoint (s : Orders I W L) (w : W) : Prop := ∀ i, s.d i ≠ w

def Dominant (s : Orders I W L) (X : Finset W) : Prop :=
  ∀ w, ∃ i, ∀ x ∈ X, s.score i w ≤ s.score i x

def owner (s : Orders I W L) (X : Finset W) (i : I) : W :=
  if h : X.Nonempty then (exists_min_image X (s.score i) h).choose else s.d i

lemma owner_mem (s : Orders I W L) (h : X.Nonempty) (i : I) : s.owner X i ∈ X := by
  rw [owner,dite_eq_left h]
  exact (exists_min_image X (s.score i) h).choose_spec.1

lemma score_le (s : Orders I W L) (hw : w ∈ X) (i : I) :
    s.score i (s.owner X i) ≤ s.score i w := by
  have hn : X.Nonempty := ⟨w,hw⟩
  rw [owner,dite_eq_left hn]
  exact (exists_min_image X (s.score i) hn).choose_spec.2 _ hw

lemma owner_eq (hw : w ∈ X) (h : ∀ x ∈ X, s.score i w ≤ s.score i x) :
    s.owner X i = w :=
  s.inj i ((s.score_le hw i).antisymm (h _ (s.owner_mem ⟨_,hw⟩ _)))

lemma owner_boundary (hi : s.d i ∈ X) : s.owner X i = s.d i :=
  owner_eq hi (fun w _ => s.low i w)

lemma Dominant.mono (h : s.Dominant X) (hY : Y ⊆ X) : s.Dominant Y := by
  intro w
  obtain ⟨i,hi⟩ := h w
  exact ⟨i,fun x hx => hi x (hY hx)⟩

lemma Dominant.owns (h : s.Dominant X) (hw : w ∈ X) : ∃ i, s.owner X i = w := by
  obtain ⟨i,hi⟩ := h w
  exact ⟨i,owner_eq hw hi⟩

lemma Dominant.min (h : s.Dominant X) (hx : X.Nonempty) (w : W) :
    ∃ i, s.score i w ≤ s.score i (s.owner X i) := by
  obtain ⟨i,hi⟩ := h w
  exact ⟨i,hi _ (s.owner_mem hx _)⟩

lemma Dominant.missing (h : s.Dominant X) : ∃ i, s.d i ∉ X := by
  obtain ⟨v,hv⟩ := s.point
  obtain ⟨i,hi⟩ := h v
  exact ⟨i,fun hd => hv i (s.inj i ((s.low i _).antisymm (hi _ hd)))⟩

variable [Fintype I] [DecidableEq W]

lemma Dominant.image (h : s.Dominant X) (hx : X.Nonempty) :
    univ.image (s.owner X) = X := by
  ext w
  simp only [mem_image,mem_univ,true_and]
  exact ⟨fun ⟨i,hi⟩ => hi ▸ s.owner_mem hx i,h.owns⟩

omit [DecidableEq W] in
lemma Dominant.injective (h : s.Dominant X) (hx : X.Nonempty)
    (he : X.card = Fintype.card I) : Function.Injective (s.owner X) := by
  have hh : Set.InjOn (s.owner X) ↑(univ : Finset I) :=
    card_image_iff.mp (by rw [h.image hx,he,card_univ])
  exact fun _ _ h' => hh (mem_univ _) (mem_univ _) h'

end Orders

end LogRank.Brouwer
