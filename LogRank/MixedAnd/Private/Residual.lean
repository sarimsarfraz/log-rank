module
public import LogRank.MixedAnd.Residual

/-!
# Private residual coefficients and isolated labels

A support is isolated when it is the unique preimage of its
nonempty residual support. Each non-singleton fiber contributes at
most twice its excess to the number of non-isolated labels.
-/
@[expose] public section
noncomputable section
namespace LogRank.MixedAnd.Private
open Finset MixedSampling
open scoped Classical

variable {I : Type} [DecidableEq I]

def residual (S : Finset (Finset I)) (W : Finset I) :=
  supports S (fun u => u \ W)

def coeff (S : Finset (Finset I)) (W : Finset I) (c : Finset I → ℝ) (s : Finset I) :=
  ∑ u ∈ S with u \ W = s, c u

def Isolated (S : Finset (Finset I)) (W s : Finset I) : Prop :=
  (s \ W).Nonempty ∧ ∀ u ∈ S, u \ W = s \ W → u = s

lemma shifted (S : Finset (Finset I)) (c : Finset I → ℝ) (b : ℝ) (W Z : Finset I) :
    value S c b (W ∪ Z) =
      value (residual S W) (coeff S W c) (value S c b W) Z := by
  unfold value coeff residual
  rw [add_assoc,sum_fiberwise_eq_sum_filter S _ (fun u => u \ W) c]
  congr 1
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  have hi := mem_image_of_mem (fun s => s \ W) hs
  by_cases he : s ⊆ W
  · simp [he,he.trans (subset_union_left (s₂ := Z)),supports,sdiff_eq_empty_iff_subset.mpr he]
  have hn := Finset.nonempty_iff_ne_empty.mpr (mt sdiff_eq_empty_iff_subset.mp he)
  simp only [Node.subset_shift s W Z,supports,mem_filter,hi,hn,true_and,he,ite_false,zero_add]

lemma count_bad (S : Finset (Finset I)) (W : Finset I) :
    (S.filter fun s => ¬Isolated S W s).card + 2 * (residual S W).card ≤ 2 * S.card := by
  let f := fun s => if Isolated S W s then 2 else (1:ℕ)
  have h (z) (hz : z ∈ residual S W) : 2 ≤ ∑ s ∈ S with s \ W = z, f s := by
    obtain ⟨hi,hn⟩ := mem_filter.mp hz
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
    let E := S.filter fun u => u \ W = s \ W
    have hE : s ∈ E := mem_filter.mpr ⟨hs,rfl⟩
    by_cases h₁ : E.card ≤ 1
    · have hi : Isolated S W s := ⟨hn,fun u hu he =>
        card_le_one_iff.mp h₁ (mem_filter.mpr ⟨hu,he⟩) hE⟩
      refine le_trans (b := f s) (by simp [f,hi]) ?_
      exact single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hE
    refine le_trans (b := ∑ _ ∈ E, 1) (by simp; omega) ?_
    exact sum_le_sum fun _ _ => by unfold f; split <;> decide
  have hm : 2 * (residual S W).card ≤ ∑ s ∈ S, f s := by
    rw [mul_comm,← smul_eq_mul,← sum_const]
    refine (sum_le_sum h).trans ?_
    rw [sum_fiberwise_eq_sum_filter S _ (fun s => s \ W) f]
    exact sum_le_sum_of_subset (filter_subset ..)
  refine (Nat.add_le_add_left hm _).trans ?_
  rw [card_filter,← sum_add_distrib,mul_comm,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun s _ => by by_cases he : Isolated S W s <;> simp [he,f]

lemma change_from_term {S : Finset (Finset I)} {c : Finset I → ℝ}
    {s : Finset I} (hs : s ∈ S) (hn : c s ≠ 0) (b : ℝ) :
    ∃ u ⊆ s, value S c b u ≠ b := by
  let E := S.filter fun u => u ⊆ s ∧ c u ≠ 0
  have hm : s ∈ E := mem_filter.mpr ⟨hs,Subset.rfl,hn⟩
  obtain ⟨u,hu,h⟩ := exists_min_image E Finset.card ⟨s,hm⟩
  obtain ⟨hu,hus,hcu⟩ := mem_filter.mp hu
  refine ⟨u,hus,?_⟩
  have hv : (∑ z ∈ S with z ⊆ u, c z) = c u := by
    refine sum_eq_single_of_mem u (mem_filter.mpr ⟨hu,Subset.rfl⟩) ?_
    intro z hz hne
    obtain ⟨hz,hzu⟩ := mem_filter.mp hz
    by_contra he
    exact hne (eq_of_subset_of_card_le hzu (h z (mem_filter.mpr ⟨hz,hzu.trans hus,he⟩)))
  simpa only [value,hv,ne_eq,add_eq_left] using hcu

lemma isolated_change {S : Finset (Finset I)} {c : Finset I → ℝ}
    {Z W s : Finset I} (hs : s ∈ S) (hn : c s ≠ 0)
    (hz : Z ⊆ W) (he : s \ Z = s \ W) (hi : Isolated S W s) (b : ℝ) :
    ∃ u ⊆ s \ W, value S c b (Z ∪ u) ≠ value S c b Z := by
  have hs' : s \ W ∈ residual S Z := mem_filter.mpr ⟨mem_image.mpr ⟨s,hs,he⟩,hi.1⟩
  have hv : coeff S Z c (s \ W) = c s := by
    refine sum_eq_single_of_mem s (mem_filter.mpr ⟨hs,he⟩) ?_
    intro u hu hne
    obtain ⟨hu,he'⟩ := mem_filter.mp hu
    exfalso
    apply hne
    apply hi.2 u hu
    ext i
    by_cases hw : i ∈ W
    · simp [hw]
    have hz' : i ∉ Z := fun h => hw (hz h)
    simpa [hw,hz'] using (show i ∈ u \ Z ↔ i ∈ s \ W by rw [he'])
  obtain ⟨u,hu,hc⟩ := change_from_term hs' (hv.trans_ne hn) (value S c b Z)
  exact ⟨u,hu,by rw [shifted]; exact hc⟩

end LogRank.MixedAnd.Private
