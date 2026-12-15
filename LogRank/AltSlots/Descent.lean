module

public import LogRank.AltSlots.Action
public import LogRank.AltProjective.Lift

/-!
# Restricting to the action away from the marked points
-/

@[expose] public section
noncomputable section
namespace LogRank.AltSlots
open GroupEntropy Interaction.Clifford Finset Module
open scoped Classical Matrix InnerProductSpace ComplexConjugate

variable {G A ι : Type} [Group G] [Fintype G] [Fintype A] [Fintype ι] [DecidableEq ι]
  {N : Subgroup G} (P : Table N A) (U : URep G ι) (a : A)

open Real (log)

namespace Copies

variable {P U a} (C : Copies P U a) {S : Subgroup G} [N.Normal]

lemma move (g : G) (i) : projection P U (act P g a) * (U.mat g * C.J i) = U.mat g * C.J i := by
  rw [← Matrix.mul_assoc,← projection_move P U g a,Matrix.mul_assoc,C.project]

/-- For an arbitrary representative, factor the rectangular matrix through
only the copies of the transported type. The irreducible dimension does not
enter the number of summands. -/
lemma rectangular (g : G) (D : Copies P U (act P g a)) (i) :
    U.mat g * C.J i = ∑ j, D.J j * ((D.J j)ᴴ * (U.mat g * C.J i)) := by
  have he := C.move g i
  rw [← D.complete, Matrix.sum_mul] at he
  exact he.symm.trans (sum_congr rfl fun j _ => Matrix.mul_assoc _ _ _)

variable {I : Type} [Fintype I] {α : I → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

/-- The multiplicity action descends exactly to the unmarked alternating
factors. Here π is the quotient map on their perfect preimage. -/
theorem descend_pi (ha : a ∈ types P U) (h : Fixed P a S)
    (π : S →* (∀ i, alternatingGroup (α i))) (hπ : Function.Surjective π)
    (hk : ∀ s ∈ π.ker, (s:G) ∈ N)
    (hs : ∀ i, 10 + 40 * log (P.multiplicity (U.restrict N) a:ℝ) ≤ Fintype.card (α i))
    (hp : _root_.commutator S = ⊤) :
    ∃ V : URep (∀ i, alternatingGroup (α i)) (Fin (P.multiplicity (U.restrict N) a)),
      ∀ (s : S) j, U.mat (s:G) * C.J j = ∑ i, V.mat (π s) i j • C.J i := by
  let _ : Nonempty (Fin (P.multiplicity (U.restrict N) a)) :=
    ⟨⟨0,(mem_types P U a).mp ha⟩⟩
  obtain ⟨V,hV⟩ := AltProjective.descend_pi π hπ (C.multiplicityRep h)
    (fun s hs' => C.kernel_scalar h s (hk s hs')) (by rw [Fintype.card_fin]; exact hs) hp
  refine ⟨V, fun s j => ?_⟩
  rw [← hV]
  exact C.acts h s j

end Copies

end LogRank.AltSlots
