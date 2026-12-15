module
public import LogRank.Chief.Classify
public import LogRank.Chief.Cover

/-!
# Constructing a chief series and compatible lifts

Only the classification of nonabelian simple composition factors is
an input. Existence of the normal chain, its layer descriptions and
the automorphism complements follow from the preceding results.
-/

@[expose] public section
noncomputable section
namespace LogRank.Chief
open Subgroup
open scoped Classical commutatorElement

variable {G : Type} [Group G] [Finite G]

open Sections
variable {B b : ℝ} {q : ℕ}

private def step (A : {N : Subgroup G // N.Normal}) : {N : Subgroup G // N.Normal} :=
  if h : A.val = ⊤ then A
  else ⟨(Interval.successor A.property h).choose, (Interval.successor A.property h).choose_spec.upper⟩

private lemma step_spec (A : {N : Subgroup G // N.Normal}) :
    (A.val = ⊤ ∧ (step A).val = A.val) ∨ Interval A.val (step A).val := by
  unfold step
  split
  next h => exact Or.inl ⟨h,rfl⟩
  next h => exact Or.inr (Interval.successor A.property h).choose_spec

/-- A chief series, made constant after it reaches the top. -/
theorem chief_chain (G : Type) [Group G] [Finite G] :
    ∃ (N : ℕ → Subgroup G) (d : ℕ), N 0 = ⊥ ∧ N d = ⊤ ∧
      (∀ i < d, Interval (N i) (N (i+1))) ∧ (∀ i, d ≤ i → N i = ⊤) := by
  let A : ℕ → {N : Subgroup G // N.Normal} :=
    Nat.rec ⟨⊥,normal_bot⟩ (fun _ X => step X)
  let N : ℕ → Subgroup G := fun i => (A i).val
  have hs (i : ℕ) : (N i = ⊤ ∧ N (i+1) = N i) ∨ Interval (N i) (N (i+1)) :=
    step_spec (A i)
  have hm : Monotone N := monotone_nat_of_le_succ fun i =>
    (hs i).elim (fun h => h.2.ge) (fun h => h.proper.le)
  have hex : ∃ d, N d = ⊤ := by
    by_contra! h
    have hmono : StrictMono N := strictMono_nat_of_lt_succ fun i =>
      ((hs i).resolve_left (fun e => h i e.1)).proper
    have := Finite.of_injective N hmono.injective
    exact not_finite ℕ
  let d := Nat.find hex
  have hd : N d = ⊤ := Nat.find_spec hex
  exact ⟨N,d,rfl,hd,fun i hi =>
    (hs i).resolve_left (fun e => Nat.find_min hex hi e.1),
    fun _ hi => top_unique (hd ▸ hm hi)⟩

lemma chain_exists (hp : Profile G b) :
    ∃ A : Chain G, (∀ i, Standard (A.Q i) b) ∧
      (∀ i < A.depth, Interval (A.N i) (A.N (i+1))) := by
  obtain ⟨N,d,hb,ht,hs,he⟩ := chief_chain G
  have hm (i : ℕ) : ∃ R : Model (N i) (N (i+1)), Standard R.Q b := by
    rcases lt_or_ge i d with hi|hi
    · exact (hs i hi).classify hp
    rw [he i hi,he _ (hi.trans (Nat.le_succ i))]
    let p : (⊤ : Subgroup G) →* Unit := 1
    have h : Factor ⊤ ⊤ p :=
      ⟨le_rfl,normal_top,normal_top,fun _ => ⟨1,Subsingleton.elim _ _⟩,
        fun _ => iff_of_true (Subsingleton.elim _ _) (mem_top _)⟩
    exact h.model (Or.inl Small.solvable)
  choose R hR using hm
  exact ⟨{
    depth := d, N := N, bottom := hb, top := ht, Q := fun i => (R i).Q,
    p := fun i => (R i).p, layer := fun i => (R i).factor},hR,hs⟩

/-- The two parameters B and b control respectively the unselected
levels and the lower levels visible to each lifted subgroup. -/
theorem series_exists (hp : Profile G b) (h₁ : b ≤ B) (h₂ : (q:ℝ)^2 ≤ B) :
    ∃ S : Series G B, (∀ i < S.depth, Interval (S.N i) (S.N (i+1))) ∧
      (∀ i < S.depth, S.large i → LargePower (S.Q i) q) ∧
      (∀ j ≤ S.depth, S.Protected j b) := by
  obtain ⟨A,hA,hs⟩ := chain_exists hp
  let P : Plan A B b :=
    { large := fun i => ¬ Small (A.Q i) B
      small := fun _ _ h => not_not.mp h
      control := fun i _ => (hA i).elim
        (fun h => Or.inl ⟨not_not.mpr (h.mono h₁),h⟩) (fun h => Or.inr h.2) }
  refine ⟨P.series,hs,fun i _ hi => ?_,fun _ hj => P.protect hj⟩
  exact (((hA i).control h₁ h₂).resolve_left hi).1

end LogRank.Chief
