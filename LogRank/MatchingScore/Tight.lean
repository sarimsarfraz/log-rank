module
public import LogRank.MatchingScore.Convex
public import LogRank.Matching.Move

/-! Three edges detect every violation of a tight odd-cut constraint. -/
@[expose] public section
noncomputable section
namespace LogRank.Matching.Raise
open Finset
open scoped Classical Pointwise

variable {V E : Type} [Fintype E] {G : Network V E} {M A : Finset E} {F : Finset (Finset E)}


lemma tight (hn : F.Nonempty) {S : Finset E} {r : ℝ}
    (hl : ∀ N ∈ F, r ≤ ∑ e ∈ S, vec N e) (ht : (∑ e ∈ S, mean F e) = r) :
    ∀ N ∈ F, (∑ e ∈ S, vec N e) = r := by
  have h (x : E → ℝ) : x ⬝ᵥ vec S = ∑ e ∈ S, x e := by
    rw [dotProduct_comm,vec_dot]
  simp_rw [← h] at hl ht ⊢
  exact minimal_of_mean hn hl ht

/-- The set of one-, two- and three-edge traces suffices to detect membership
in the smallest face containing a family of perfect matchings. -/
theorem extrapolate [Fintype V]
    (hpoly : ∀ x, Admissible G x ↔ x ∈ convexHull ℝ (points G))
    (hM : IsPerfect G M) (hp : ∀ N ∈ F, IsPerfect G N)
    (hcover : ∀ T ⊆ M, T.card ≤ 3 → ∃ N ∈ F, T ⊆ N) :
    ∃ t : ℝ, 0 < t ∧ mean F + t • (mean F - vec M) ∈ convexHull ℝ (points G) := by
  obtain ⟨N,hN,_⟩ := hcover ∅ (empty_subset _) (by simp)
  have hn : F.Nonempty := ⟨N,hN⟩
  have hx := (hpoly _).mpr (mean_mem hn hp)
  simp_rw [← hpoly]
  refine move hx hM.admissible ?_ ?_
  · intro e he
    by_cases hm : e ∈ M
    · obtain ⟨P,hP,hs⟩ := hcover {e} (singleton_subset_iff.mpr hm) (by simp)
      have hv := tight hn (S := {e}) (r := 0)
        (fun Q hQ => by simpa using (hp Q hQ).admissible.nonneg e) (by simpa) P hP
      simp [vec,singleton_subset_iff.mp hs] at hv
    simp [vec,hm]
  intro S hs ht
  rw [vec_sum,hM.cut_one hs,Nat.cast_one]
  by_contra! h
  obtain ⟨T,hT,hc⟩ := exists_subset_card_eq (show 3 ≤ (M ∩ cut G S).card from h)
  obtain ⟨P,hP,htp⟩ := hcover T (hT.trans inter_subset_left) hc.le
  have h1 := tight hn (fun Q hQ => (hp Q hQ).admissible.odd S hs) ht P hP
  rw [vec_sum] at h1
  have hv : (P ∩ cut G S).card = 1 := by exact_mod_cast h1
  have hle := card_le_card (subset_inter htp (hT.trans inter_subset_right))
  omega

variable [Fintype V]

/-- If all matchings in F minimize a linear form, then a matching whose
three-edge traces all occur in F minimizes the form as well. -/
theorem minimize
    (hpoly : ∀ x, Admissible G x ↔ x ∈ convexHull ℝ (points G))
    (hM : IsPerfect G M) (hp : ∀ N ∈ F, IsPerfect G N)
    (hcover : ∀ T ⊆ M, T.card ≤ 3 → ∃ N ∈ F, T ⊆ N)
    {d : E → ℝ} {r : ℝ}
    (hl : ∀ x ∈ convexHull ℝ (points G), r ≤ x ⬝ᵥ d)
    (hmin : ∀ N ∈ F, vec N ⬝ᵥ d = r) :
    vec M ⬝ᵥ d = r := by
  obtain ⟨N,hN,_⟩ := hcover ∅ (empty_subset _) (by simp)
  obtain ⟨t,ht,hy⟩ := extrapolate hpoly hM hp hcover
  have hh := hl _ hy
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul, sub_dotProduct,
    mean_minimal ⟨N,hN⟩ hmin] at hh
  have hm := hl _ (subset_convexHull ℝ _ ⟨M,hM,rfl⟩)
  exact le_antisymm (by nlinarith) hm

end LogRank.Matching.Raise
