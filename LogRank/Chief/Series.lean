module
public import LogRank.Sections.Extension
public import LogRank.Chief.Minimal

/-!
# Normal series with split inner actions at the selected factors

Index i denotes the quotient of N(i+1) by N(i). A complement K i
permits adjusting arbitrary elements on their right by N(i+1).
On selected layers it intersects N(i+1) exactly in N(i).
The remaining quotients must satisfy the chosen bound on simple
sections. No splitting of N(i+1) over N(i) is assumed.

One may extend a finite series by setting N i and K i to the whole
group and Q i to the trivial group beyond its depth.
-/

@[expose] public section
noncomputable section
namespace LogRank.Chief
open Subgroup
open scoped Classical commutatorElement

variable {G : Type} [Group G] {B : ℝ}

structure Series (G : Type) [Group G] (B : ℝ) where
  depth : ℕ
  N : ℕ → Subgroup G
  monotone : Monotone N
  normal : ∀ i, (N i).Normal
  bottom : N 0 = ⊥
  top : N depth = ⊤
  Q : ℕ → Type
  [groupQ : ∀ i, Group (Q i)]
  p : ∀ i, N (i+1) →* Q i
  surjective : ∀ i, Function.Surjective (p i)
  ker : ∀ i (x : N (i+1)), p i x = 1 ↔ (x : G) ∈ N i
  large : ℕ → Prop
  small : ∀ i < depth, ¬ large i → Sections.Small (Q i) B
  K : ℕ → Subgroup G
  base : ∀ i, N i ≤ K i
  adjust : ∀ i (x : G), ∃ y ∈ N (i+1), x*y ∈ K i
  separate : ∀ i < depth, large i → N (i+1) ⊓ K i ≤ N i

attribute [instance] Series.groupQ Series.normal

namespace Series
variable (S : Series G B)

def prior (P : ℕ → Prop) (n : ℕ) : Subgroup G :=
  ⨅ j, ⨅ (_ : j < n), ⨅ (_ : P j), S.K j

lemma mem_prior {P : ℕ → Prop} {n : ℕ} {x : G} :
    x ∈ S.prior P n ↔ ∀ j < n, P j → x ∈ S.K j := by
  simp only [prior,mem_iInf]

/-- Common complement at all selected layers. -/
def C : Subgroup G := S.prior S.large S.depth

lemma mem_C {x : G} : x ∈ S.C ↔ ∀ j < S.depth, S.large j → x ∈ S.K j :=
  S.mem_prior

/-- Representatives for layer i will be chosen in this subgroup.
All *earlier* complementary actions are imposed, including those at
any earlier unselected factors. -/
def allowed (i : ℕ) : Subgroup G := S.N (i+1) ⊓ S.prior (fun _ => True) i

lemma allowed_le (i : ℕ) : S.allowed i ≤ S.N (i+1) := inf_le_left

/-- Correct the highest remaining constraint first. A later
correction lies in N i and so preserves membership in K i. -/
theorem adjust_below (P : ℕ → Prop) (n : ℕ) (x : G) :
    ∃ y ∈ S.N n, x*y ∈ S.prior P n := by
  induction n generalizing x with
  | zero => exact ⟨1,one_mem _,S.mem_prior.mpr fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    have ha : ∃ z ∈ S.N (n+1), P n → x*z ∈ S.K n := by
      by_cases h : P n
      · obtain ⟨z,hz,he⟩ := S.adjust n x
        exact ⟨z,hz,fun _ => he⟩
      exact ⟨1,one_mem _,fun hh => (h hh).elim⟩
    obtain ⟨z,hz,he⟩ := ha
    obtain ⟨y,hy,hp⟩ := ih (x*z)
    refine ⟨z*y,mul_mem hz (S.monotone (Nat.le_succ n) hy),?_⟩
    rw [← mul_assoc]
    apply S.mem_prior.mpr
    intro j hj hj'
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
    · exact S.mem_prior.mp hp j h hj'
    exact mul_mem (he hj') (S.base _ hy)

theorem covers_allowed (i : ℕ) : Covers (S.p i) (S.allowed i) := by
  intro q
  obtain ⟨x,hx⟩ := S.surjective i q
  obtain ⟨y,hy,h⟩ := S.adjust_below (fun _ => True) i x
  let z : S.N (i+1) := ⟨y,S.monotone (Nat.le_succ i) hy⟩
  refine ⟨x*z,⟨(x*z).property,h⟩,?_⟩
  rw [map_mul,hx,(S.ker i z).mpr hy,mul_one]

/-- A lower adjustment can put any representative of an unselected
factor in the common complement. -/
lemma adjust_small {i : ℕ} (hi : ¬ S.large i) {x : G} (hx : x ∈ S.N (i+1)) :
    ∃ y ∈ S.N i, x*y ∈ S.C := by
  obtain ⟨y,hy,h⟩ := S.adjust_below S.large i x
  refine ⟨y,hy,S.mem_C.mpr fun j _ hj => ?_⟩
  rcases lt_trichotomy j i with hji|rfl|hji
  · exact S.mem_prior.mp h _ hji hj
  · exact (hi hj).elim
  exact S.base j (mul_mem (S.monotone hji hx) (S.monotone hji.le hy))


variable [Finite G]

/-- Minimal lift of the ith quotient subject to the earlier constraints. -/
def T (i : ℕ) : Subgroup G :=
  (minimal_lift (S.allowed_le i) (S.covers_allowed i)).choose

lemma T_allowed (i : ℕ) : S.T i ≤ S.allowed i :=
  (minimal_lift (S.allowed_le i) (S.covers_allowed i)).choose_spec.1

lemma T_le (i : ℕ) : S.T i ≤ S.N (i+1) := (S.T_allowed i).trans (S.allowed_le i)

lemma T_prior {j i : ℕ} (h : j < i) : S.T i ≤ S.K j :=
  fun _ hx => S.mem_prior.mp (S.T_allowed i hx).2 j h trivial

lemma T_lift (i : ℕ) : Lift (S.p i) (S.T i) :=
  (minimal_lift (S.allowed_le i) (S.covers_allowed i)).choose_spec.2

def φ (i : ℕ) : S.T i →* S.Q i := (S.T_lift i).projection

lemma φ_apply (i : ℕ) (x : S.T i) : S.φ i x = S.p i ⟨x,S.T_le i x.property⟩ := rfl

lemma onto (i : ℕ) : Function.Surjective (S.φ i) := (S.T_lift i).onto

lemma φ_ker (i : ℕ) (x : S.T i) : S.φ i x = 1 ↔ (x:G) ∈ S.N i :=
  S.ker i ⟨x,S.T_le i x.property⟩

theorem nilpotent_ker (i : ℕ) : Group.IsNilpotent (S.φ i).ker :=
  (S.T_lift i).nilpotent_ker

end Series
end LogRank.Chief
