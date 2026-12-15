module
public import LogRank.ParkSamples.Main

/-! One quotient sparsifies every component with a bound on its logarithmic size. -/
@[expose] public section
noncomputable section
namespace LogRank.Park
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Marton

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Unlike sparsity of a weighted family, the conclusion applies separately
to each index in a given finite set. -/
theorem simultaneous {ι : Type} (P : ι → Law G) (s : Finset ι) (r : ℝ) :
    ∃ U : AddSubgroup G, r*size U ≤ ∑ i ∈ s, (P i).H ∧
      ∀ i ∈ s, ∀ W : AddSubgroup (G ⧸ U), hidden (proj U (P i)) W ≤ r*size W := by
  let := Fintype.ofInjective (fun U : AddSubgroup G => (U : Set G)) SetLike.coe_injective
  let f (U : AddSubgroup G) := r*size U + ∑ i ∈ s, (proj U (P i)).H
  obtain ⟨U,_,hu⟩ := Finset.exists_min_image univ f univ_nonempty
  refine ⟨U,?_,fun i hi W => ?_⟩
  · have h := hu ⊥ (mem_univ _)
    simp only [f,proj_bot,size_bot,mul_zero,zero_add] at h
    exact (le_add_of_nonneg_right (sum_nonneg (fun _ _ => H_nonneg _))).trans h
  · have h := hu (pre U W) (mem_univ _)
    simp only [f,size_pre,← proj_proj] at h
    refine (single_le_sum (f := fun j => hidden (proj U (P j)) W)
      (fun _ _ => hidden_nn _ _) hi).trans ?_
    simp only [hidden,sum_sub_distrib]
    linarith only [h]

lemma dyadic_cost (p : Law G) (n : ℕ) :
    (∑ i ∈ range (n+1), (p.walk (2^i)).H) ≤ 2*(2:ℝ)^n*p.H := by
  induction n with
  | zero =>
    simp only [Nat.zero_add,range_one,sum_singleton,pow_zero,walk_one]
    linarith only [p.H_nonneg]
  | succ n ih =>
    have h := p.H_walk_le (2^(n+1))
    push_cast at h
    rw [sum_range_succ,pow_succ (2:ℝ)]
    rw [pow_succ (2:ℝ)] at h
    linarith only [ih,h]

theorem common (p : Law G) (r : ℝ) (n : ℕ) :
    ∃ U : AddSubgroup G, r*size U ≤ 2*(2:ℝ)^n*p.H ∧
      ∀ i ≤ n, ∀ W : AddSubgroup (G ⧸ U),
        hidden (proj U (p.walk (2^i))) W ≤ r*size W := by
  obtain ⟨U,h,hs⟩ := simultaneous (fun i => p.walk (2^i)) (range (n+1)) r
  exact ⟨U,h.trans (dyadic_cost p n),fun i hi => hs i (mem_range.mpr (Nat.lt_succ_of_le hi))⟩

end LogRank.Park
