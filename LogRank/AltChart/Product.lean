module
public import LogRank.AltChart.Single

/-! Combining all alternating coordinates, paying only for marked points. -/
@[expose] public section
noncomputable section
namespace LogRank.AltChart
open AltProjective Chief Coordinate Finset Subgroup Equiv
open scoped Classical Pointwise commutatorElement

variable {I α T G H : Type} [Fintype α] [DecidableEq α] [Group T] [Group G] [Group H]

def supported (s : Finset I) : Set (Alt I α) :=
  {g | ∀ i, i ∉ s → g i = 1}

lemma supported_insert {i : I} {s : Finset I} :
    supported (α := α) (insert i s) =
      ((coord (α := α) i).range : Set (Alt I α)) * supported s := by
  ext g
  constructor
  · intro hg
    refine ⟨coord i (g i),⟨g i,rfl⟩,(coord i (g i))⁻¹*g,?_,mul_inv_cancel_left _ _⟩
    intro j hj
    by_cases h : j = i
    · subst j
      simp [coord]
    simp [coord,h,hg j (by simp [h,hj])]
  rintro ⟨_,⟨x,rfl⟩,g,hg,rfl⟩ j hj
  have h := not_or.mp (mt mem_insert.mpr hj)
  simp [coord,h.1,hg j h.2]

variable [Finite T] {p : T →* Alt I α}

lemma supported_cover (hp : Function.Surjective p) (hm : 5 ≤ Fintype.card α) (s : Finset I) :
    Covers p (supported s) (fun S => 8 * Nat.clog 2 (Fintype.card α) * ∑ i ∈ s, (S i).card) := by
  induction s using Finset.induction_on with
  | empty =>
    have he : supported (α := α) (∅ : Finset I) = {1} := by
      ext g
      rw [Set.mem_singleton_iff,funext_iff]
      simp [supported]
    rw [he]
    exact Covers.one _ _
  | @insert i s hi ih =>
    rw [supported_insert]
    refine (single hp i hm).mul ih ?_ ?_
    · intro S g _
      rw [move,card_smul_finset]
    intro S
    rw [sum_insert hi,mul_add,add_comm]

variable [Fintype I]

def charge (S : Marks I α) : ℕ := 8 * Nat.clog 2 (Fintype.card α) * ∑ i, (S i).card

/-- A single choice of representatives works for every marking at once.
The domain is abelian even when the given extension is nonsplit. -/
theorem product (hp : Function.Surjective p) (hm : 5 ≤ Fintype.card α) :
    ∃ (Γ : Type) (_ : CommGroup Γ) (_ : Fintype Γ) (a : Γ → T),
      Function.Surjective (p ∘ a) ∧ Tracks p a charge := by
  obtain ⟨Γ,_,_,a,ha,h⟩ := supported_cover hp hm univ
  refine ⟨Γ,inferInstance,inferInstance,a,?_,h⟩
  rw [← Set.range_eq_univ,ha]
  exact Set.eq_univ_of_forall (fun g i hi => (hi (mem_univ _)).elim)

end LogRank.AltChart
