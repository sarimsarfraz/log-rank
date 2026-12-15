module

public import LogRank.AltProjective.Graph

/-!
# Exact agreement on commutators
-/

@[expose] public section
noncomputable section
namespace LogRank.AltProjective
open Finset Subgroup Equiv Equiv.Perm
open scoped Classical Pointwise commutatorElement

open GroupEntropy
open Real (log)
open scoped Matrix

variable {G A ι : Type} [Group G] [Group A] [Fintype ι] [DecidableEq ι] (π : G →* A)
    (U : URep G ι)

/-- A lift agrees projectively everywhere, and agrees exactly on every
commutator. This second statement will matter for the perfect subgroup
of unmarked permutations. -/
structure Realizes (π : G →* A) (U : URep G ι) (V : URep A ι) : Prop where
  scalar : ∀ g : G, ∃ c : ℂ, U.mat g = c • V.mat (π g)
  exact_on : ∀ g ∈ _root_.commutator G, U.mat g = V.mat (π g)

variable {π U}

lemma Realizes.perfect {V : URep A ι} (h : Realizes π U V)
    (hp : _root_.commutator G = ⊤) (g : G) : U.mat g = V.mat (π g) :=
  h.exact_on g (by rw [hp]; exact mem_top _)

lemma Cover.unique {E : Type} [Group E] {p : E →* A} (c : Cover p)
    {s t : G →* E} (he : ∀ g, p (s g) = p (t g)) : _root_.commutator G ≤ s.eqLocus t := by
  refine commutator_le.mpr fun x _ y _ => ?_
  change s ⁅x,y⁆ = t ⁅x,y⁆
  rw [map_commutatorElement,map_commutatorElement,c.same (he x) (he y)]

theorem of_split (hπ : Function.Surjective π) (hk : ∀ x ∈ π.ker, ∃ z : ℂ, U.mat x = z • 1)
    (F : A →* (graph π U).range) (hF : ∀ x, project π U (F x) = x) :
    ∃ V : URep A ι, Realizes π U V := by
  let p := (graph π U).rangeRestrict
  let q := F.comp π
  have hp : ∀ x, project π U (p x) = project π U (q x) := fun x => (hF (π x)).symm
  refine ⟨action (graphRep π U) F, fun g => ?_, fun g hg => ?_⟩
  · have he : project π U (p g * (q g)⁻¹) = 1 := by
      rw [map_mul,map_inv,hp,mul_inv_cancel]
    obtain ⟨z,hz⟩ := graph_scalar hk _ he
    refine ⟨z,?_⟩
    change matrix π U (p g) = z • matrix π U (q g)
    calc
      _ = matrix π U ((p g * (q g)⁻¹) * q g) := by rw [inv_mul_cancel_right]
      _ = _ := by rw [map_mul,hz,Matrix.smul_mul,Matrix.one_mul]
  · have he : p g = q g := (graph_cover hπ hk).unique hp hg
    exact congrArg (matrix π U) he

end LogRank.AltProjective
