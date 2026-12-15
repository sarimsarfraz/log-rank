module
public import LogRank.MatchingScore.Tight

/-! Certificates for integer affine objectives, with three edges per unit of range. -/
@[expose] public section
noncomputable section
namespace LogRank.Matching.Raise
open Finset
open scoped Classical Pointwise

variable {V E : Type} [Fintype E] {G : Network V E} {M A : Finset E} {F : Finset (Finset E)}


variable [Fintype V] {f : Finset E → ℕ} {k : ℕ}

/-- If the prescribed matching is strictly above a known lower bound, three
more of its edges suffice to improve that bound by one. -/
theorem step (hpoly : ∀ x, Admissible G x ↔ x ∈ convexHull ℝ (points G))
    (hf : ∃ (a : ℝ) (c : E → ℝ), ∀ N, IsPerfect G N → (f N : ℝ) = a + ∑ e ∈ N, c e)
    (hm : IsPerfect G M) (ha : A ⊆ M)
    (hk : k < f M) (hl : ∀ N, IsPerfect G N → A ⊆ N → k ≤ f N) :
    ∃ T ⊆ M, T.card ≤ 3 ∧ ∀ N, IsPerfect G N → A ⊆ N → T ⊆ N → k+1 ≤ f N := by
  obtain ⟨a,c,hf⟩ := hf
  let F := univ.filter fun N => IsPerfect G N ∧ A ⊆ N ∧ f N = k
  have hh (N) : N ∈ F ↔ IsPerfect G N ∧ A ⊆ N ∧ f N = k := by simp [F]
  have hp (N) (hN : N ∈ F) := ((hh N).mp hN).1
  by_contra! hn
  have hc : ∀ T ⊆ M, T.card ≤ 3 → ∃ N ∈ F, T ⊆ N := by
    intro T ht h3
    obtain ⟨N,hN,hA,hT,hlt⟩ := hn T ht h3
    exact ⟨N,(hh N).mpr ⟨hN,hA,le_antisymm (Nat.le_of_lt_succ hlt) (hl N hN hA)⟩,hT⟩
  have hpos (N) (hN : IsPerfect G N) : 0 ≤ a + ∑ e ∈ N, c e := by
    rw [← hf N hN]
    positivity
  have hlow (N) (hN : IsPerfect G N) (hA : A ⊆ N) : (k:ℝ) ≤ a + ∑ e ∈ N, c e := by
    rw [← hf N hN]
    exact_mod_cast hl N hN hA
  have he := minimize hpoly hm hp hc (fun _ hx => penalty hpos hlow hx) (by
    intro N hN
    obtain ⟨h,hA,hk⟩ := (hh N).mp hN
    rw [penalized,inter_eq_left.mpr hA]
    have hscore := hf N h
    rw [hk] at hscore
    linarith)
  rw [penalized,inter_eq_left.mpr ha] at he
  have hlt : (k:ℝ) < f M := by exact_mod_cast hk
  linarith [hf M hm]

theorem lower (hpoly : ∀ x, Admissible G x ↔ x ∈ convexHull ℝ (points G))
    (hf : ∃ (a : ℝ) (c : E → ℝ), ∀ N, IsPerfect G N → (f N : ℝ) = a + ∑ e ∈ N, c e)
    (hm : IsPerfect G M) (hk : k ≤ f M) :
    ∃ A ⊆ M, A.card ≤ 3*k ∧ ∀ N, IsPerfect G N → A ⊆ N → k ≤ f N := by
  induction k with
  | zero => exact ⟨∅,empty_subset _,by simp,fun N _ _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨A,hA,hac,hl⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨T,hT,htc,ht⟩ := step hpoly hf hm hA hk hl
    refine ⟨A ∪ T,union_subset hA hT,(card_union_le _ _).trans (by omega),?_⟩
    intro N hN hAT
    exact ht N hN (subset_union_left.trans hAT) (subset_union_right.trans hAT)

end LogRank.Matching.Raise

namespace LogRank.Matching
open Finset
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] {G : Network V E}
  {M : Finset E} {b : ℕ} {f : Finset E → Fin (b + 1)}

/-- At most three times the public range suffices, by assigning one-sided
budgets proportional to the distances from the two endpoints. -/
theorem certificate_three (hpoly : ∀ x, Admissible G x ↔ x ∈ convexHull ℝ (points G))
    (hf : Score G f) (hm : IsPerfect G M) :
    ∃ A ⊆ M, A.card ≤ 3*b ∧ ∀ N, IsPerfect G N → A ⊆ N → f N = f M := by
  obtain ⟨A,hA,hac,ha⟩ := Raise.lower (f := fun N => (f N).val) hpoly hf hm le_rfl
  obtain ⟨a,c,hc⟩ := hf
  have h' (N) (hN : IsPerfect G N) :
      ((b - (f N).val : ℕ) : ℝ) = (b:ℝ) - a + ∑ e ∈ N, -c e := by
    rw [Nat.cast_sub (Nat.le_of_lt_succ (f N).isLt),hc N hN,sum_neg_distrib]
    ring
  obtain ⟨B,hB,hbc,hb⟩ := Raise.lower (f := fun N => b - (f N).val) hpoly
    ⟨(b:ℝ) - a,fun e => -c e,h'⟩ hm le_rfl
  refine ⟨A ∪ B,union_subset hA hB,(card_union_le _ _).trans (by omega),?_⟩
  intro N hN hAB
  have hl := ha N hN (subset_union_left.trans hAB)
  have hu := hb N hN (subset_union_right.trans hAB)
  exact Fin.ext (by omega)

/-- The certificate bound in the normalization of the matching-evaluation statement. -/
theorem certificate (hpoly : ∀ x, Admissible G x ↔ x ∈ convexHull ℝ (points G))
    (hf : Score G f) (hm : IsPerfect G M) :
    ∃ A ⊆ M, A.card ≤ 6*b ∧ ∀ N, IsPerfect G N → A ⊆ N → f N = f M := by
  obtain ⟨A,hA,hc,h⟩ := certificate_three hpoly hf hm
  exact ⟨A,hA,by omega,h⟩

end LogRank.Matching
