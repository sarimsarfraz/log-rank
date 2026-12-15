module
public import LogRank.PPTLayers.Extract

/-! The separately exchangeable de Finetti limit under a closed constraint. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Sites
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A X T U : Type} {B R S : X → Type}
    [Fintype A] [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]
    [∀ j, Fintype (B j)] [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]
    [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]


theorem limit_any {F : Set (Mat (System A B R))} (hf : IsClosed F)
    (h : ∀ n : ℕ, ∃ (S : X → Type) (_ : ∀ j, Fintype (S j)) (_ : ∀ j, DecidableEq (S j))
      (G : State (System A B S)) (e : ∀ j, R j ↪ S j),
      (∀ j, n ≤ Fintype.card (S j)) ∧ Symmetric G ∧ (marginal G e).A ∈ F) :
    ∃ M ∈ convexHull ℝ (powers A B R), M ∈ F := by
  have he (n : ℕ) : (Site.fiber A (Layer B) (Sigma R) n ∩
      (reduce (chooseLayers A B R)) ⁻¹' F).Nonempty := by
    let L := Sigma R ⊕ Fin n
    obtain ⟨S,_,_,G,e,hs,hG,hm⟩ := h (Fintype.card L)
    let g (j : X) : L ↪ S j := Classical.choice (Function.Embedding.nonempty_of_card_le (hs j))
    let H := marginal G g
    let f := Site.front (Sigma R) n
    refine ⟨_,Site.mem_fiber.mpr ⟨_,(hG.marginal g).bundle,rfl⟩,
      show ((Site.marginal (bundle H) f).retain (chooseLayers A B R)).A ∈ F from ?_⟩
    rw [bundle_marginal,bundle_choose]
    unfold H
    rw [marginal_comp,marginal_comp,hG.eq _ e]
    exact hm
  obtain ⟨M,hM,hf⟩ := Site.limit_many (hf.preimage (continuous_reduce _)) he
  exact ⟨_,extract_hull hM,hf⟩

theorem limit {F : Set (Mat (System A B R))} (hf : IsClosed F)
    (h : ∀ n : ℕ, ∃ (k : X → ℕ) (G : State (System A B (fun j => Fin (k j))))
      (e : ∀ j, R j ↪ Fin (k j)), (∀ j, n ≤ k j) ∧ Symmetric G ∧ (marginal G e).A ∈ F) :
    ∃ M ∈ convexHull ℝ (powers A B R), M ∈ F := by
  apply limit_any hf
  intro n
  obtain ⟨k,G,e,hk,hs,hm⟩ := h n
  exact ⟨fun j => Fin (k j),inferInstance,inferInstance,G,e,
    fun j => by simpa only [Fintype.card_fin] using hk j,hs,hm⟩

end LogRank.PPT.Sites
