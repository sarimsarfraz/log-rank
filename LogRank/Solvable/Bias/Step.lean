module
public import LogRank.Solvable.Bias.Gap

/-!
# Increasing the absolute bias on a solvable group

Maximize the absolute conditional mean over all affordable subgroups
and cosets. Summing the endpoint inequality over all active blocks
gives a decrease by a full fraction 1/C of the gap to constancy.
-/

@[expose] public section
noncomputable section
namespace LogRank.Solvable
open GroupEntropy GroupEntropy.Table GroupBranch Bounded Finset
open scoped Classical

variable {G A : Type} [Group G] [Fintype G] [Fintype A]
  (P : Table G A) (f : G → Bool)

lemma max_mean {B : ℝ} (hb : 0 ≤ B) :
    ∃ H : Subgroup G, bits H.index ≤ B ∧ ∃ u : G,
      BoundedMeans f B |mean (GroupBranch.slice f H u)| := by
  let J : Finset (Subgroup G × G) := univ.filter fun q => bits q.1.index ≤ B
  have hn : J.Nonempty := ⟨(⊤,1), mem_filter.mpr ⟨mem_univ _, by simp [bits,hb]⟩⟩
  let Z (q : Subgroup G × G) := |mean (GroupBranch.slice f q.1 q.2)|
  obtain ⟨q,hq,hm⟩ := J.exists_max_image Z hn
  exact ⟨q.1, (mem_filter.mp hq).2, q.2, fun H hh g =>
    hm (H,g) (mem_filter.mpr ⟨mem_univ _, hh⟩)⟩

variable [Group.IsSolvable G] {r : ℕ}

lemma endpoint_bound (hr : (productMatrix f).rank ≤ r) {M : ℝ} (hM : M ≤ 1)
    (hm : BoundedMeans f (biasCost r) M) :
    gap f ≤ (M - |mean f|) * P.magnitude (value f) := by
  have h := sum_le_sum fun a ha => endpoint_block f P hr a ha hm
  rw [sum_comm, ← mul_sum, ← P.magnitude_active] at h
  simp_rw [← mul_sum, P.scalar_sum, sub_mul, ← sq, sign_sq] at h
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
    GroupBranch.mean_sum] at h
  have he : sign (side f) * M * (mean f * Fintype.card G) =
      M * |mean f| * Fintype.card G := by rw [← side_mean]; ring
  rw [he] at h
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < Fintype.card G)
  unfold gap
  linarith only [h, mul_le_mul_of_nonneg_right (mul_le_of_le_one_left
    (abs_nonneg (mean f)) hM) (Nat.cast_nonneg (α := ℝ) (Fintype.card G))]

theorem bias_step {C : ℝ} (hr : (productMatrix f).rank ≤ r) (hl : P.magnitude (value f) ≤ C) :
    ∃ H : Subgroup G, bits H.index ≤ biasCost r ∧ ∃ g : G,
      C * gap (GroupBranch.slice f H g) ≤ C * gap f - gap f := by
  obtain ⟨H,hH,g,hm⟩ := max_mean f (biasCost_nonneg r)
  have hb := endpoint_bound P f hr (mean_bound _) hm
  have hp : 0 < P.magnitude (value f) := zero_lt_one.trans_le (P.magnitude_one f)
  have hnn : 0 ≤ |mean (GroupBranch.slice f H g)| - |mean f| :=
    nonneg_of_mul_nonneg_left ((GroupBranch.gap_nn f).trans hb) hp
  have h := hb.trans (mul_le_mul_of_nonneg_left hl hnn)
  refine ⟨H,hH,g,?_⟩
  unfold gap at h ⊢
  linarith only [h]

end LogRank.Solvable
