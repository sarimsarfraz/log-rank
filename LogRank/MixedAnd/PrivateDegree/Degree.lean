module
public import LogRank.MixedAnd.PrivateDegree.Spec
public import LogRank.MixedSampling.Degree

/-!
# Product degree controls block sensitivity

Simultaneously switch independent sensitive blocks. A term supported
on d coordinates can see at most d switches. The endpoint derivative of
the Bernoulli mean bounds the total number of sensitive blocks by d².
-/

@[expose] public section
noncomputable section
namespace LogRank.PrivateDegree
open Finset MixedSampling Polynomial
open scoped Classical

variable {I J : Type} {T : I → Type} {d : ℕ}

private lemma mean_relevant [DecidableEq J] (P : J → Prop) [DecidablePred P]
    (A : Finset J) (f : Finset J → ℝ) (h : ∀ j, ¬ P j → ∀ L, f (insert j L) = f L) :
    (mean A f).natDegree ≤ (A.filter P).card := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp
  | @insert j A hj ih =>
    rw [mean_insert f hj]
    by_cases hp : P j
    · rw [filter_insert,ite_eq_left hp,card_insert_of_notMem
        (fun h => hj (mem_filter.mp h).1)]
      have h₁ := ih f h
      have h₂ := ih (fun L => f (insert j L)) (by
        intro i hi L
        rw [insert_comm,h i hi])
      exact Nat.le_of_lt_succ (branch_degree (Nat.lt_succ_of_le h₁) (Nat.lt_succ_of_le h₂))
    rw [show (fun L => f (insert j L)) = f from funext (h j hp),
      filter_insert,ite_eq_right hp,← add_mul,sub_add_cancel,one_mul]
    exact ih f h

private lemma touches [DecidableEq I] (A : Finset (Finset I)) (hs : Separated id A) (S : Finset I) :
    (A.filter fun s => ¬Disjoint s S).card ≤ S.card := by
  let B := A.filter fun s => ¬Disjoint s S
  have hex : ∀ s ∈ B, ∃ i ∈ s, i ∈ S :=
    fun _ h => not_disjoint_iff.mp (mem_filter.mp h).2
  rcases isEmpty_or_nonempty I with hI | hI
  · have hz : B = ∅ := eq_empty_iff_forall_notMem.mpr
      fun s h => isEmptyElim (hex s h).choose
    change B.card ≤ S.card
    simp [hz]
  choose! i hi hj using hex
  refine card_le_card_of_injOn i (fun s h => hj s h) ?_
  intro s h t h' he
  by_contra hn
  exact disjoint_left.mp (hs s (mem_filter.mp h).1 t (mem_filter.mp h').1 hn)
    (hi s h) (he.symm ▸ hi t h')

variable [Fintype I] [DecidableEq I] {f : (∀ i, T i) → Bool}

private def switch (z r : ∀ i, T i) (L : Finset (Finset I)) (i : I) :=
  if i ∈ L.biUnion id then r i else z i

private lemma switch_points (z : ∀ i, T i) (A : Finset (Finset I))
    (h : Packed f z univ A) : ∃ r, ∀ s ∈ A, f (switch z r {s}) ≠ f z := by
  have : Nonempty (∀ i, T i) := ⟨z⟩
  choose! t ht hn using fun s hs => (h.2 s hs).2
  let r (i : I) := if he : ∃ s ∈ A, i ∈ s then t he.choose i else z i
  refine ⟨r,fun s hs => ?_⟩
  have he : switch z r {s} = t s := by
    funext i
    by_cases hi : i ∈ s
    · have hw : ∃ s ∈ A, i ∈ s := ⟨s,hs,hi⟩
      have he : hw.choose = s := by
        by_contra hn
        exact disjoint_left.mp (h.1 _ hw.choose_spec.1 _ hs hn) hw.choose_spec.2 hi
      simp [switch,hi,r,dite_eq_left hw,he]
    have he : z i = t s i := not_ne_iff.mp (fun hh => hi (ht s hs (mem_change.mpr hh)))
    simp [switch,hi,he]
  rw [he]
  exact hn s hs

omit [Fintype I] in
private lemma mean_degree (hf : Degree f d) (z r : ∀ i, T i)
    (A : Finset (Finset I)) (hs : Separated id A) :
    (mean A (fun L => bit (f (switch z r L)))).natDegree ≤ d := by
  obtain ⟨m,g,hg,ht⟩ := hf
  have he : mean A (fun L => bit (f (switch z r L))) =
      ∑ j, mean A (fun L => g j (switch z r L)) := by
    simpa only [hg,one_mul,zero_add,map_zero,map_one]
      using mean_linear univ (fun _ => 1) 0 (fun j L => g j (switch z r L)) A
  rw [he]
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  obtain ⟨S,hS,hj⟩ := ht j
  refine le_trans (mean_relevant (fun s => ¬Disjoint s S) A _ ?_) ((touches A hs S).trans hS)
  intro s h L
  refine hj _ _ fun i hi => ?_
  have hn : i ∉ s := fun hi' => disjoint_left.mp (not_not.mp h) hi' hi
  simp [switch,biUnion_insert,hn]

/-- The square bound includes the constant and empty-product cases. -/
theorem Degree.sensitivity (hf : Degree f d) : BS f (d^2) := by
  intro z A h
  obtain ⟨r,hr⟩ := switch_points z A h
  refine MixedSampling.sensitivity A _ ?_ ?_ (mean_degree hf z r A h.1)
  · intro L _
    simp [bit]
  intro s hs he
  have hz : switch z r ∅ = z := by funext i; simp [switch]
  have hn := hr s hs
  rw [hz] at he
  cases h₁ : f (switch z r {s}) <;> cases h₂ : f z <;> simp [h₁,h₂,bit] at hn he

end LogRank.PrivateDegree
