module
public import LogRank.PPTView.Site
public import LogRank.PPTView.Window

/-! The entropy potential of a symmetric extension as a function of its length. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Mirror
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Real

variable {A B C D I J K X S R : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [Fintype K] [Fintype X] [Fintype S] [Fintype R]

variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq I]
  [DecidableEq J] [DecidableEq K] [DecidableEq X] [DecidableEq S] [DecidableEq R]

open Site

variable {k : ℕ} {G : State (A × (Fin k → B))}

def height (G : State (A × (Fin k → B))) (i : ℕ) : ℝ :=
  if h : i ≤ k then potential (marginal G (Fin.castLEEmb h)) else 0

lemma height_eq (hs : Symmetric G) {i : ℕ} (e : Fin i ↪ Fin k) :
    height G i = potential (marginal G e) := by
  have hi : i ≤ k := by simpa using Fintype.card_le_of_embedding e
  rw [height,dite_eq_left hi,hs.eq _ e]

lemma height_limit (hs : Symmetric G) : height G k = potential G := by
  rw [height_eq hs (Function.Embedding.refl _),marginal_refl]

lemma height_drop (hs : Symmetric G) {i : ℕ} (e : Fin (i+1) ↪ Fin k) (j : Fin (i+1)) :
    potential (drop (marginal G e) j) = height G i := by
  have hcard : Fintype.card (Fin i) = Fintype.card (Site.Except j) := by
    unfold Site.Except
    rw [Fintype.card_subtype_compl (fun x => x = j),Fintype.card_subtype_eq]
    simp
  let f := Fintype.equivOfCardEq hcard
  rw [← potential_equiv _ f,drop_eq,marginal_comp,marginal_comp,height_eq hs]

lemma height_increment (hs : Symmetric G) {i : ℕ} (e : Fin (i+1) ↪ Fin k) (j : Fin (i+1)) :
    conditional (marginal G e) (atSite A B j) = height G (i+1) - height G i := by
  rw [conditional_site,height_drop hs,height_eq hs e]
/-- In particular there is no need to select one distinguished site in the
entropy argument. The same terminal length works for every site. -/
theorem select (hk : 0 < k) (hs : Symmetric G) :
    ∃ (l : ℕ) (e : Fin l ↪ Fin k), 3*k ≤ 4*l ∧ 0 < l ∧
      ∀ i : Fin l, conditional (marginal G e) (atSite A B i) ≤ 8*log (Fintype.card A:ℝ)/k := by
  have ha : 1 ≤ (Fintype.card A:ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr G.leftMarg.nonempty
  have hu : height G k ≤ log (Fintype.card A:ℝ) := by
    rw [height_limit hs]
    exact potential_upper G
  have hl : -log (Fintype.card A:ℝ) ≤ height G (3*k/4) := by
    rw [height_eq hs (Fin.castLEEmb (show 3*k/4 ≤ k by omega))]
    exact potential_lower _
  obtain ⟨i,hi,hj,h⟩ := window hk _ (log_nonneg ha) hu hl
  refine ⟨i+1,Fin.castLEEmb hi,hj,Nat.succ_pos _,fun j => ?_⟩
  rwa [height_increment hs]

end LogRank.PPT.Mirror
