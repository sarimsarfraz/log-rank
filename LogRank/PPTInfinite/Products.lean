module
public import LogRank.PPTInfinite.Swap
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-! Every matrix admitting arbitrary symmetric extensions belongs to the finite product hull. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Site
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B : Type} [Fintype A] [Fintype B]
    {R S U : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U]


open scoped Matrix.Norms.Frobenius

def powers (A B R : Type) [Fintype A] [Fintype B] [Fintype R] :=
  Set.range (fun p : State A × State B => power R p.1 p.2)

omit [DecidableEq R] in
lemma powers_compact : IsCompact (powers A B R) := by
  let f (p : Mat A × Mat B) : Mat (A × (R → B)) :=
    Matrix.of fun x y => p.1 x.1 y.1 * ∏ i, p.2 (x.2 i) (y.2 i)
  have he : powers A B R = f '' (densities A ×ˢ densities B) := by
    ext M
    constructor
    · rintro ⟨⟨α,β⟩,rfl⟩
      exact ⟨⟨α.A,β.A⟩,⟨α.mem,β.mem⟩,rfl⟩
    · rintro ⟨⟨P,Q⟩,⟨⟨hp,ht⟩,⟨hq,hu⟩⟩,rfl⟩
      exact ⟨⟨⟨P,hp,ht⟩,⟨Q,hq,hu⟩⟩,rfl⟩
  rw [he]
  apply ((densities_compact _).prod (densities_compact _)).image
  apply continuous_matrix
  exact fun i j => (continuous_fst.matrix_elem _ _).mul
    (continuous_finsetProd _ fun _ _ => continuous_snd.matrix_elem _ _)

lemma tower_state {M : Mat (A × (R → B))} (h : M ∈ tower A B R) :
    ∃ G : State (A × (R → B)), G.A = M ∧ Symmetric G := by
  obtain ⟨G,hG,rfl⟩ := mem_fiber.mp (Set.mem_iInter.mp h 0)
  exact ⟨_,rfl,hG.marginal _⟩

lemma extreme_product : (tower A B R).extremePoints ℝ ⊆ powers A B R := by
  intro M h
  obtain ⟨ρ,hρ,_⟩ := tower_state h.1
  obtain ⟨P,hP,hM⟩ := tower_extra h.1
  obtain ⟨G,rfl,hG⟩ := tower_state hP
  have hm : (G.pull (adjoin A B R)).leftMarg.A = M := by
    rw [adjoin_left]
    exact hM
  have hi := independent h (probe_cone hP) hm
  exact ⟨⟨ρ.leftMarg,(G.pull (adjoin A B R)).rightMarg⟩,(factor_all hG hi ρ hρ).symm⟩

theorem deFinetti : tower A B R ⊆ convexHull ℝ (powers A B R) := by
  have : LocallyConvexSpace ℝ (Mat (A × (R → B))) := NormedSpace.toLocallyConvexSpace
  exact extreme_subset_hull tower_compact tower_convex powers_compact extreme_product

theorem limit_many {F : Set (Mat (A × (R → B)))} (hf : IsClosed F)
    (h : ∀ n : ℕ, (fiber A B R n ∩ F).Nonempty) :
    ∃ M ∈ convexHull ℝ (powers A B R), M ∈ F := by
  obtain ⟨M,ht,hf⟩ := tower_limit hf h
  exact ⟨M,deFinetti ht,hf⟩

end LogRank.PPT.Site
