module
public import LogRank.PPTInfinite.Finite

/-! Nested symmetric extensions and a compatible state with one extra site. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Site
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B : Type} [Fintype A] [Fintype B]
    {R S U : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U]


variable {M : Mat (A × (R → B))} {n : ℕ}

theorem Symmetric.mem_fiber {G : State (A × (S → B))} (h : Symmetric G) (e : R ↪ S)
    (hc : Fintype.card R + n ≤ Fintype.card S) : (Site.marginal G e).A ∈ fiber A B R n := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := R ⊕ Fin n) (β := S)
    (by simpa only [Fintype.card_sum,Fintype.card_fin] using hc)
  apply Site.mem_fiber.mpr
  refine ⟨_,h.marginal f,?_⟩
  rw [marginal_comp,h.eq _ e]

lemma fiber_mono : Antitone (fiber A B R) := by
  intro m n hmn M h
  obtain ⟨G,hG,rfl⟩ := mem_fiber.mp h
  exact hG.mem_fiber (front R n)
    (by rw [Fintype.card_sum,Fintype.card_fin]; omega)

theorem tower_witness (h : M ∈ tower A B R) (e : R ↪ S) :
    ∃ G : State (A × (S → B)), Symmetric G ∧ (marginal G e).A = M := by
  let n := Fintype.card S
  obtain ⟨G,hG,rfl⟩ := mem_fiber.mp (Set.mem_iInter.mp h n)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := S) (β := R ⊕ Fin n)
    (by rw [Fintype.card_sum,Fintype.card_fin]; exact Nat.le_add_left _ _)
  refine ⟨_,hG.marginal f,?_⟩
  rw [marginal_comp,hG.eq _ (front R n)]

theorem tower_limit {F : Set (Mat (A × (R → B)))} (hf : IsClosed F)
    (h : ∀ n : ℕ, (fiber A B R n ∩ F).Nonempty) :
    ∃ M ∈ tower A B R, M ∈ F := by
  obtain ⟨M,hM⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => fiber A B R n ∩ F) (fun n => Set.inter_subset_inter (fiber_mono (Nat.le_succ n))
      Set.Subset.rfl) h ((fiber_compact _).inter_right hf)
        (fun n => (fiber_compact n).isClosed.inter hf)
  rw [Set.mem_iInter] at hM
  exact ⟨M,Set.mem_iInter.mpr fun n => (hM n).1,(hM 0).2⟩

def old (R : Type) : R ↪ Option R := ⟨some,Option.some_injective _⟩

lemma tower_extra (h : M ∈ tower A B R) :
    ∃ P ∈ tower A B (Option R), reduce (split A B (old R)) P = M := by
  refine tower_limit (F := {P | reduce (split A B (old R)) P = M})
    (isClosed_eq (continuous_reduce _) continuous_const) ?_
  intro n
  obtain ⟨G,hG,hM⟩ := mem_fiber.mp (Set.mem_iInter.mp h (n+1))
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := Option R) (β := R ⊕ Fin (n+1))
      (by rw [Fintype.card_option,Fintype.card_sum,Fintype.card_fin]; omega)
  refine ⟨_,hG.mem_fiber f (by rw [Fintype.card_option,Fintype.card_sum,Fintype.card_fin]; omega),
    show (marginal (marginal G f) (old R)).A = M from ?_⟩
  rw [marginal_comp,hG.eq _ (front R (n+1)),hM]

end LogRank.PPT.Site
