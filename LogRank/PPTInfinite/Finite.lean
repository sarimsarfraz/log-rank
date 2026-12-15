module
public import LogRank.PPTSites.Symmetrize
public import LogRank.PPTSites.Hull

/-! The compact convex set of marginals of symmetric extensions of a given length. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Site
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B : Type} [Fintype A] [Fintype B]
    {R S U : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U]


def fixed (M : Mat (A × (S → B))) : Prop :=
  ∀ (σ : Equiv.Perm S) (x y : A × (S → B)), M (reorder σ x) (reorder σ y) = M x y

def space (A B S : Type) [Fintype A] [Fintype B] [Fintype S] [DecidableEq S] :=
  densities (A × (S → B)) ∩ {M | fixed M}

def front (R : Type) (n : ℕ) : R ↪ R ⊕ Fin n := ⟨Sum.inl,Sum.inl_injective⟩

def fiber (A B R : Type) [Fintype A] [Fintype B] [Fintype R] [DecidableEq R] (n : ℕ) :=
  reduce (split A B (front R n)) '' space A B (R ⊕ Fin n)

def tower (A B R : Type) [Fintype A] [Fintype B] [Fintype R] [DecidableEq R] :=
  ⋂ n, fiber A B R n

lemma space_compact : IsCompact (space A B S) := by
  apply (densities_compact _).inter_right
  have h : {M : Mat (A × (S → B)) | fixed M} =
      ⋂ (σ : Equiv.Perm S) (x : A × (S → B)) (y : A × (S → B)),
        {M : Mat (A × (S → B)) | M (reorder σ x) (reorder σ y) = M x y} := by
    ext
    simp only [Set.mem_iInter,Set.mem_ofPred_eq,fixed]
  rw [h]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (continuous_id.matrix_elem _ _) (continuous_id.matrix_elem _ _)

lemma fiber_compact (n : ℕ) : IsCompact (fiber A B R n) :=
  space_compact.image (continuous_reduce _)

lemma tower_compact : IsCompact (tower A B R) :=
  (fiber_compact 0).of_isClosed_subset (isClosed_iInter fun n => (fiber_compact n).isClosed)
    (Set.iInter_subset _ _)

lemma fiber_convex (n : ℕ) : Convex ℝ (fiber A B R n) := by
  rintro _ ⟨M,⟨hM,m⟩,rfl⟩ _ ⟨N,⟨hN,q⟩,rfl⟩ a b ha hb he
  refine ⟨a • M + b • N,⟨densities_convex _ hM hN ha hb he,?_⟩,?_⟩
  · intro σ x y
    simp only [Matrix.add_apply,Matrix.smul_apply,m σ x y,q σ x y]
  · rw [reduce_add,reduce_smul,reduce_smul]

lemma tower_convex : Convex ℝ (tower A B R) := convex_iInter fiber_convex

variable {M : Mat (A × (R → B))} {n : ℕ}

lemma mem_fiber :
    M ∈ fiber A B R n ↔ ∃ G : State (A × ((R ⊕ Fin n) → B)), Symmetric G ∧
      (marginal G (front R n)).A = M := by
  constructor
  · rintro ⟨H,⟨⟨hp,ht⟩,hs⟩,he⟩
    exact ⟨⟨H,hp,ht⟩,hs,he⟩
  · rintro ⟨G,hs,he⟩
    exact ⟨G.A,⟨G.mem,hs⟩,he⟩

lemma tower_density (h : M ∈ tower A B R) : M ∈ densities (A × (R → B)) := by
  obtain ⟨G,_,he⟩ := mem_fiber.mp (Set.mem_iInter.mp h 0)
  exact he ▸ (marginal G (front R 0)).mem

end LogRank.PPT.Site
