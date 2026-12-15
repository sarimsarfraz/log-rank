module
public import LogRank.PPTSites.Products

/-! Compactness of products of identical states and their finite convex hull. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C D I J K L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]


namespace Sites

variable {X : Type} {B S R U : X → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (B j)] [∀ j, Fintype (S j)]
    [∀ j, DecidableEq (S j)] [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]
    [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)]

omit [DecidableEq X] [∀ j, DecidableEq (S j)]
lemma powers_compact : IsCompact (powers A B S) := by
  let f (p : Mat A × (∀ j, Mat (B j))) : Mat (System A B S) :=
    Matrix.of fun x y => p.1 x.1 y.1 * ∏ j, ∏ s, p.2 j (x.2 j s) (y.2 j s)
  have he : powers A B S =
      f '' (densities A ×ˢ Set.univ.pi (fun j => densities (B j))) := by
    ext M
    constructor
    · rintro ⟨⟨α,β⟩,rfl⟩
      exact ⟨⟨α.A,fun j => (β j).A⟩,⟨α.mem,fun j _ => (β j).mem⟩,rfl⟩
    · rintro ⟨⟨P,Q⟩,⟨⟨hp,ht⟩,hq⟩,rfl⟩
      exact ⟨⟨⟨P,hp,ht⟩,fun j => ⟨Q j,(hq j (Set.mem_univ j)).1,
        (hq j (Set.mem_univ j)).2⟩⟩,rfl⟩
  rw [he]
  apply ((densities_compact _).prod (isCompact_univ_pi fun j => densities_compact (B j))).image
  apply continuous_matrix
  exact fun i j => (continuous_fst.matrix_elem _ _).mul
    (continuous_finsetProd _ fun k _ => continuous_finsetProd _ fun _ _ =>
      ((continuous_apply k).comp continuous_snd).matrix_elem _ _)

lemma separable_compact : IsCompact (convexHull ℝ (powers A B S)) :=
  compact_convexHull powers_compact

end Sites
end LogRank.PPT
