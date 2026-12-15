module
public import LogRank.PPTInfinite.Products

/-! Bipartite de Finetti in the presence of any closed condition on the marginal. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Site
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B : Type} [Fintype A] [Fintype B]
    {R S U : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U]


def products (A B : Type) [Fintype A] [Fintype B] :=
  Set.range (fun p : State A × State B => p.1.A ⊗ₖ p.2.A)

lemma reduce_one (α : State A) (β : State B) :
    reduce (atSite A B ()) (power Unit α β) = α.A ⊗ₖ β.A := by
  have : IsEmpty (Except ()) := ⟨fun x => x.property (Subsingleton.elim _ _)⟩
  ext ⟨a,b⟩ ⟨a',b'⟩
  rw [reduce_apply,Fintype.sum_unique,power,of_apply,Fintype.prod_unique]
  simp [atSite,kroneckerMap_apply,Equiv.funSplitAt]

lemma products_image : products A B = reduce (atSite A B ()) '' powers A B Unit := by
  ext M
  constructor
  · rintro ⟨⟨α,β⟩,rfl⟩
    exact ⟨_,⟨⟨α,β⟩,rfl⟩,reduce_one α β⟩
  · rintro ⟨_,⟨⟨α,β⟩,rfl⟩,rfl⟩
    exact ⟨⟨α,β⟩,(reduce_one α β).symm⟩

lemma products_compact : IsCompact (products A B) := by
  rw [products_image]
  exact powers_compact.image (continuous_reduce _)

lemma separable_compact : IsCompact (convexHull ℝ (products A B)) :=
  compact_convexHull products_compact

theorem limit {F : Set (Mat (A × B))} (hf : IsClosed F)
    (h : ∀ n : ℕ, ∃ (k : ℕ) (i : Fin k) (G : State (A × (Fin k → B))),
      n ≤ k ∧ Symmetric G ∧ (one G i).A ∈ F) :
    ∃ M ∈ convexHull ℝ (Set.range (fun p : State A × State B => p.1.A ⊗ₖ p.2.A)), M ∈ F := by
  have he (n : ℕ) : (fiber A B Unit n ∩ (reduce (atSite A B ())) ⁻¹' F).Nonempty := by
    obtain ⟨k,i,G,hk,hs,hm⟩ := h (n+1)
    let e : Unit ↪ Fin k := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
    refine ⟨_,hs.mem_fiber e (by simp only [Fintype.card_unit,Fintype.card_fin]; omega),
      show (one (marginal G e) ()).A ∈ F from ?_⟩
    rw [one_marginal]
    exact hm
  obtain ⟨M,hM,hf⟩ := limit_many (hf.preimage (continuous_reduce _)) he
  refine ⟨reduce (atSite A B ()) M,?_,hf⟩
  change _ ∈ convexHull ℝ (products A B)
  have hl : IsLinearMap ℝ (reduce (atSite A B ())) := ⟨reduce_add _,reduce_smul _⟩
  rw [products_image,← hl.image_convexHull]
  exact ⟨M,hM,rfl⟩

end LogRank.PPT.Site
