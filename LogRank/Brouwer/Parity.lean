module
public import LogRank.Brouwer.Faces

/-! An incidence bijection forces a dominant cell with every color. -/
@[expose] public section
noncomputable section
namespace LogRank.Brouwer.Orders
open Finset
open scoped Classical

variable {I W L : Type} [LinearOrder L] {s : Orders I W L}
  {X Y : Finset W} {v w : W} {i j : I}
variable [DecidableEq W] [DecidableEq I] [Fintype I] [Fintype W]
  {f : W → I}

theorem colored [Nonempty I] (hc : ∀ i, f (s.d i) = i) :
    ∃ X, s.Dominant X ∧ X.card = Fintype.card I ∧ X.image f = univ := by
  by_contra! hn
  obtain ⟨i⟩ := ‹Nonempty I›
  have hcard : ((s.faces f i).sigma (fun X => s.extensions X)).card =
      ((s.cells f i).sigma (fun Y => removals Y f (Y.image f))).card := by
    refine card_bij' (fun a _ => ⟨insert a.2 a.1,a.2⟩)
      (fun a _ => ⟨a.1.erase a.2,a.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨X,w⟩ h
      obtain ⟨hX,hw⟩ := mem_sigma.mp h
      obtain ⟨_,h₁,h₂⟩ := mem_faces.mp hX
      obtain ⟨ho,hD⟩ := mem_extensions.mp hw
      have hs : (insert w X).card = Fintype.card I := (card_insert_of_notMem ho).trans h₁
      have hi : (insert w X).image f = univ.erase i := by
        by_cases he : f w = i
        · exact (hn _ hD hs (by rw [image_insert,h₂,he,insert_erase (mem_univ _)] )).elim
        rw [image_insert,h₂,insert_eq_of_mem (mem_erase.mpr ⟨he,mem_univ _⟩)]
      exact mem_sigma.mpr ⟨mem_cells.mpr ⟨hD,hs,hi⟩,mem_removals.mpr
        ⟨mem_insert_self ..,by dsimp; rw [erase_insert ho,hi,h₂]⟩⟩
    · rintro ⟨Y,w⟩ h
      obtain ⟨hY,hw⟩ := mem_sigma.mp h
      obtain ⟨hD,h₁,h₂⟩ := mem_cells.mp hY
      obtain ⟨ho,he⟩ := mem_removals.mp hw
      exact mem_sigma.mpr ⟨mem_faces.mpr ⟨hD.mono (erase_subset ..),
        (card_erase_add_one ho).trans h₁,he.trans h₂⟩,
        mem_extensions.mpr ⟨notMem_erase _ _,by dsimp; rwa [insert_erase ho]⟩⟩
    · rintro ⟨X,w⟩ h
      have hw : w ∉ X := (mem_extensions.mp (mem_sigma.mp h).2).1
      dsimp
      rw [erase_insert hw]
    rintro ⟨Y,w⟩ h
    have hw : w ∈ Y := (mem_removals.mp (mem_sigma.mp h).2).1
    dsimp
    rw [insert_erase hw]
  rw [card_sigma,card_sigma,odd_count hc,even_count] at hcard
  omega

omit [DecidableEq W] [Fintype W] in
lemma real_in_colored (hc : ∀ i, f (s.d i) = i) (he : X.image f = univ)
    (hi : s.d i ∉ X) : ∃ w ∈ X, s.RealPoint w ∧ f w = i := by
  obtain ⟨w,hw,hf⟩ := mem_image.mp (show i ∈ X.image f by rw [he]; simp)
  refine ⟨w,hw,?_,hf⟩
  rintro j rfl
  rw [hc] at hf
  exact hi (hf ▸ hw)

lemma real_exists [Nonempty I] (hc : ∀ i, f (s.d i) = i) :
    ∃ X : Finset W, (∃ w ∈ X, s.RealPoint w) ∧
      ∀ w, s.RealPoint w → ∃ i, (∃ x ∈ X, s.RealPoint x ∧ f x = i) ∧
        ∀ x ∈ X, s.score i w ≤ s.score i x := by
  obtain ⟨X,hX,_,he⟩ := colored hc
  obtain ⟨i,hi⟩ := hX.missing
  obtain ⟨v,hv,hv',_⟩ := real_in_colored hc he hi
  refine ⟨X,⟨v,hv,hv'⟩,fun w hw => ?_⟩
  obtain ⟨j,hj⟩ := hX w
  exact ⟨j,real_in_colored hc he (fun hd => hw j (s.inj j ((s.low j _).antisymm (hj _ hd)))),hj⟩

end LogRank.Brouwer.Orders
