module

public import LogRank.AltProjective.Realization
public import LogRank.AltProjective.Product

/-!
# Ordinary lifts of low-degree projective actions
-/

@[expose] public section
noncomputable section
namespace LogRank.AltProjective
open Finset Subgroup Equiv Equiv.Perm
open scoped Classical Pointwise commutatorElement

open GroupEntropy
open Real (log)
open scoped Matrix

variable {G ι : Type} [Group G] [Finite G] [Fintype ι] [DecidableEq ι] [Nonempty ι]

section Single

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Ordinary realization of a projective alternating-group action. -/
theorem lift_realizes (π : G →* alternatingGroup α) (hπ : Function.Surjective π)
    (U : URep G ι) (hk : ∀ x ∈ π.ker, ∃ z : ℂ, U.mat x = z • 1)
    (hs : 10 + 40 * log (Fintype.card ι:ℝ) ≤ Fintype.card α) :
    ∃ V : URep (alternatingGroup α) ι, Realizes π U V := by
  let _ : Finite (graph π U).range :=
    Finite.of_surjective _ (graph π U).rangeRestrict_surjective
  let _ := Fintype.ofFinite (graph π U).range
  obtain ⟨F,hF,_⟩ := (graph_cover hπ hk).split_alt (graph_detects hk) hs
  exact of_split hπ hk F hF

theorem lift (π : G →* alternatingGroup α) (hπ : Function.Surjective π)
    (U : URep G ι) (hk : ∀ x ∈ π.ker, ∃ z : ℂ, U.mat x = z • 1)
    (hs : 100 * (1 + log (Fintype.card ι:ℝ)) ≤ Fintype.card α) :
    ∃ V : URep (alternatingGroup α) ι, ∀ g, ∃ z : ℂ, U.mat g = z • V.mat (π g) := by
  obtain ⟨V,hV⟩ := lift_realizes π hπ U hk
    (by linarith only [hs,Real.log_natCast_nonneg (Fintype.card ι)])
  exact ⟨V,hV.scalar⟩

theorem descend (π : G →* alternatingGroup α) (hπ : Function.Surjective π)
    (U : URep G ι) (hk : ∀ x ∈ π.ker, ∃ z : ℂ, U.mat x = z • 1)
    (hs : 10 + 40 * log (Fintype.card ι:ℝ) ≤ Fintype.card α)
    (hp : _root_.commutator G = ⊤) :
    ∃ V : URep (alternatingGroup α) ι, ∀ g, U.mat g = V.mat (π g) := by
  obtain ⟨V,hV⟩ := lift_realizes π hπ U hk hs
  exact ⟨V,hV.perfect hp⟩

end Single

section Product

variable {I : Type} [Fintype I] {α : I → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

/-- Ordinary realization of a projective action of a finite product of alternating groups. -/
theorem lift_pi_realizes (π : G →* (∀ i, alternatingGroup (α i))) (hπ : Function.Surjective π)
    (U : URep G ι) (hk : ∀ x ∈ π.ker, ∃ z : ℂ, U.mat x = z • 1)
    (hs : ∀ i, 10 + 40 * log (Fintype.card ι:ℝ) ≤ Fintype.card (α i)) :
    ∃ V : URep (∀ i, alternatingGroup (α i)) ι, Realizes π U V := by
  let _ : Finite (graph π U).range :=
    Finite.of_surjective _ (graph π U).rangeRestrict_surjective
  let _ := Fintype.ofFinite (graph π U).range
  obtain ⟨F,hF⟩ := (graph_cover hπ hk).split_pi (graph_detects hk) hs
  exact of_split hπ hk F hF

theorem lift_pi (π : G →* (∀ i, alternatingGroup (α i))) (hπ : Function.Surjective π)
    (U : URep G ι) (hk : ∀ x ∈ π.ker, ∃ z : ℂ, U.mat x = z • 1)
    (hs : ∀ i, 100 * (1 + log (Fintype.card ι:ℝ)) ≤ Fintype.card (α i)) :
    ∃ V : URep (∀ i, alternatingGroup (α i)) ι, ∀ g, ∃ z : ℂ, U.mat g = z • V.mat (π g) := by
  obtain ⟨V,hV⟩ := lift_pi_realizes π hπ U hk
    (fun i => by linarith only [hs i,Real.log_natCast_nonneg (Fintype.card ι)])
  exact ⟨V,hV.scalar⟩

theorem descend_pi (π : G →* (∀ i, alternatingGroup (α i))) (hπ : Function.Surjective π)
    (U : URep G ι) (hk : ∀ x ∈ π.ker, ∃ z : ℂ, U.mat x = z • 1)
    (hs : ∀ i, 10 + 40 * log (Fintype.card ι:ℝ) ≤ Fintype.card (α i))
    (hp : _root_.commutator G = ⊤) :
    ∃ V : URep (∀ i, alternatingGroup (α i)) ι, ∀ g, U.mat g = V.mat (π g) := by
  obtain ⟨V,hV⟩ := lift_pi_realizes π hπ U hk hs
  exact ⟨V,hV.perfect hp⟩

end Product

end LogRank.AltProjective
