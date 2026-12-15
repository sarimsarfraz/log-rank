module

public import LogRank.AltSlots.Protected
public import LogRank.AltSlots.Avoid
public import LogRank.AltChart.Free

/-!
# Trivial first action over unmarked alternating factors
-/

@[expose] public section
noncomputable section
namespace LogRank.AltSlots
open GroupEntropy Interaction.Clifford Finset Module
open scoped Classical Matrix InnerProductSpace ComplexConjugate

open AltChart Real

variable {I α T : Type} [Fintype α] [DecidableEq α] [Group T]
  {b B B' : ℝ}

/-- The kernel of the action on the unmarked points embeds in the
kernel of the original projection. -/
lemma project_solvable {p : T →* Alt I α} (S : Marks I α) (hk : Group.IsSolvable p.ker) :
    Group.IsSolvable (project p S).ker := by
  let e := (away p S).subtype.comp (project p S).ker.subtype
  have he : Function.Injective e :=
    (away p S).subtype_injective.comp (project p S).ker.subtype_injective
  let f := e.codRestrict p.ker (fun x => (project_ker p S _).mp x.property)
  have hf : Function.Injective f := fun _ _ h => he (congrArg (fun y : p.ker => (y : T)) h)
  exact Group.isSolvable_of_isSolvable_injective hf

variable [Fintype I]

theorem avoids_away [Finite T] {p : T →* Alt I α} (S : Marks I α)
    (hp : Function.Surjective p) (hk : Group.IsSolvable p.ker)
    (hs : ∀ i, 5 ≤ (S i)ᶜ.card)
    (hb : ∀ i, B' < log (Nat.card (alternatingGroup ↥((S i)ᶜ)) : ℝ)) :
    Avoids (away p S) B' := by
  have : Group.IsPerfect (away p S) := Chief.residual_isPerfect _
  apply Avoids.cover (project_surjective p S hp hs) (project_solvable S hk)
  exact Avoids.pi fun i => Avoids.alternating (by rw [Fintype.card_coe]; exact hs i) (hb i)

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {r : ℕ}

/-- On the perfect subgroup above the unmarked alternating factors,
the action on the irreducible lower type is trivial. -/
theorem fixed_away (R : Chief.Series G B) (j : ℕ)
    (P : Table ((R.N j).subgroupOf (R.N (j+1))) A) (a : A) (S : Marks I α)
    (p : R.T j →* Alt I α) (hp : Function.Surjective p)
    (hk : ∀ x, p x = 1 ↔ (x:G) ∈ R.N j)
    (hi : (away p S).map (Subgroup.inclusion (R.T_le j)) ≤ inertia (action P) a)
    (hn : RelativeNormalizer.Bound r b B') (h : Chief.Profile G b)
    (hprot : R.Protected j B') (hd : P.dim a ≤ r)
    (hs : ∀ i, 5 ≤ (S i)ᶜ.card)
    (hb : ∀ i, B' < log (Nat.card (alternatingGroup ↥((S i)ᶜ)) : ℝ)) :
    Fixed P a ((away p S).map (Subgroup.inclusion (R.T_le j))) := by
  have hker : Group.IsSolvable p.ker := by
    have he : p.ker = (R.φ j).ker := by
      ext x
      rw [MonoidHom.mem_ker,MonoidHom.mem_ker,hk,R.φ_ker]
    rw [he]
    have := R.nilpotent_ker j
    infer_instance
  apply fixed_of_protected R j P a _ hn h hd hprot
    ((avoids_away S hp hker hs hb).map _) _ hi
  rw [Subgroup.map_map]
  rintro _ ⟨t,_,rfl⟩
  exact t.property

end LogRank.AltSlots
