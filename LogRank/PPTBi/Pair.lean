module
public import LogRank.PPTBi.Close
public import LogRank.PPTView.Marginal
public import LogRank.PPTView.Double

/-! The score of each reflected site, with the flag removed only in the test. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Bi
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Mirror Real

variable {A B C D I J K X S R : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [Fintype K] [Fintype X] [Fintype S] [Fintype R]

open Site
variable [DecidableEq S]

variable {G : State (A × (S → Flags.Site B))}
    {P : State ((A × (S → Flags.Site B)) × (A × (S → Flags.Site B)))}

/-- A linear image, with positivity required only on the eventual separable limit. -/
def output (G : State (A × (S → Flags.Site B))) (i : S) :=
  Flags.removeJoint (Site.one G i).A

lemma left_copy (h : P.leftMarg.A = G.A) (i : S) :
    output (double (Flags.flip B) P) (Sum.inl i) = output G i := by
  rw [output,double_left,State.ext h]
  rfl

lemma both_left (h : P.leftMarg.A = G.A) (i : S) :
    reduce (Equiv.refl _) (output (double (Flags.flip B) P) (Sum.inr i)) =
      reduce (Equiv.refl _) (output G i) := by
  rw [← left_copy h i]
  simp only [output,Flags.remove_left]
  change (Site.one _ _).leftMarg.A = (Site.one _ _).leftMarg.A
  rw [one_left,one_left]

lemma both_right (h : P.rightMarg.A = G.Aᵀ) (i : S) :
    reduce (Equiv.prodComm B A) (output (double (Flags.flip B) P) (Sum.inr i)) =
      reduce (Equiv.prodComm B A) (output G i) := by
  simp only [output,Flags.remove_right]
  change Flags.remove (Site.one (double (Flags.flip B) P) (Sum.inr i)).rightMarg.A =
    Flags.remove (Site.one G i).rightMarg.A
  rw [double_right,pull_right]
  change Flags.remove ((P.retain (crossed (atSite A (Flags.Site B) i))).rightMarg.A.submatrix
    (Flags.flip B) (Flags.flip B)) = _
  rw [cross_right_transpose P _ h,Flags.remove_transpose_flip]
  rfl

variable [DecidableEq A] [DecidableEq B]

theorem right_copy (h : Reflects G P) (i : S) :
    Close (output G i) (output (double (Flags.flip B) P) (Sum.inr i))
      (√(2 * conditional G (atSite A (Flags.Site B) i))) := by
  refine ⟨both_left h.1 i,both_right h.2.1 i,fun T ht => ?_⟩
  rw [output,output,Flags.remove_score,Flags.remove_score,double_right]
  have he := h.2.2 (atSite A (Flags.Site B) i) _ (Flags.lift_test ht)
  rw [original_eq,cross_retain,← Flags.flip_score] at he
  exact he

end LogRank.PPT.Bi
