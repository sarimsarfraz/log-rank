module

public import LogRank.AltProjective.Pull
public import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# Lifting products of alternating groups
-/

@[expose] public section
noncomputable section
namespace LogRank.AltProjective
open Finset Subgroup Equiv Equiv.Perm
open scoped Classical Pointwise commutatorElement

open GroupEntropy Interaction.Clifford Sections
open Real (log log_le_log)
open scoped Matrix

variable {E A ι : Type} [Group E] [Group A] [Fintype ι] [DecidableEq ι]
  {π : E →* A} {U : URep E ι}

variable {I : Type} [Fintype I] {α : I → Type} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)]

/-- Choose lifts on the factors. The use of the derived subgroup makes these
lifts commute exactly, even though arbitrary lifts need only commute modulo
the kernel. -/
theorem Cover.over_pi [Fintype E] [Nonempty ι] (c : Cover π) (h : Detects π U)
    (φ : (∀ i, alternatingGroup (α i)) →* A)
    (hs : ∀ i, 10 + 40 * log (Fintype.card ι:ℝ) ≤ Fintype.card (α i)) :
    ∃ F : (∀ i, alternatingGroup (α i)) →* E, ∀ x, π (F x) = φ x := by
  let f := fun i => φ.comp (MonoidHom.mulSingle (fun i => alternatingGroup (α i)) i)
  choose F hF hd using fun i => c.over_alt h (f i) (hs i)
  have hcomm : Pairwise fun i j => (f i).range ≤ centralizer ((f j).range : Set A) := by
    intro i j hij
    rintro _ ⟨x,rfl⟩
    apply mem_centralizer_iff.mpr
    rintro _ ⟨y,rfl⟩
    exact ((Pi.mulSingle_commute (f := fun i => alternatingGroup (α i)) hij x y).map φ).symm.eq
  have hh : Pairwise fun i j => ∀ x y, Commute (F i x) (F j y) :=
    fun i j hij x y => (mem_centralizer_iff.mp (c.commute (hcomm hij) (hd i x)) _ (hd j y)).symm
  let g := MonoidHom.noncommPiCoprod F hh
  have he : π.comp g = φ := by
    apply MonoidHom.pi_ext
    intro i x
    unfold g
    rw [MonoidHom.comp_apply,MonoidHom.noncommPiCoprod_mulSingle]
    exact hF i x
  exact ⟨g,fun x => DFunLike.congr_fun he x⟩

theorem Cover.split_pi [Fintype E] [Nonempty ι]
    {p : E →* (∀ i, alternatingGroup (α i))} (c : Cover p) (h : Detects p U)
    (hs : ∀ i, 10 + 40 * log (Fintype.card ι:ℝ) ≤ Fintype.card (α i)) :
    ∃ F : (∀ i, alternatingGroup (α i)) →* E, ∀ x, p (F x) = x :=
  c.over_pi h (MonoidHom.id _) hs

end LogRank.AltProjective
