module
public import LogRank.PPTTwins.Position

/-! Both images preserve the physical one-site state after removing the flag. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Twin
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Sites Sample Mirror

variable {A X I J : Type} {B R S : X → Type}

variable [Fintype A] [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [∀ j, Fintype (B j)] [∀ j, Fintype (R j)]
    [∀ j, DecidableEq (R j)] [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]

variable {G : State (System A (Flagged B) S)}
    {P : State (System A (Flagged B) S × System A (Flagged B) S)}

theorem first_joint (P : State (System A (Flagged B) S × System A (Flagged B) S))
    (j : X) (s : S j) : one (double P) j (Sum.inl s) = one P.leftMarg j s := by
  have he : P.leftMarg = P.retain (Equiv.refl _) := rfl
  rw [he,Sites.one,Sites.one,double,State.retain_retain,State.retain_retain]
  apply P.retain_congr
  · exact fun _ => rfl
  intro x y
  let f := atSite (S := Twins S) A (Flagged B) j (side s false)
  let g := atSite A (Flagged B) j s
  change (((f.symm ((joined A B S).symm x).1).2,x.2.1) =
      ((f.symm ((joined A B S).symm y).1).2,y.2.1)) ↔
    ((g.symm x.1).2,x.2) = ((g.symm y.1).2,y.2)
  rw [Prod.mk.injEq]
  conv_rhs => rw [Prod.mk.injEq]
  refine ((and_congr_left' (other j s false x y)).trans ?_)
  exact ⟨fun h => ⟨h.1.1,Prod.ext h.2 h.1.2⟩,
    fun h => ⟨⟨h.1,congrArg Prod.snd h.2⟩,congrArg Prod.fst h.2⟩⟩

theorem second_joint (P : State (System A (Flagged B) S × System A (Flagged B) S))
    (j : X) (s : S j) : one (double P) j (Sum.inr s) =
      (P.retain (crossed (atSite A (Flagged B) j s))).pull
        ((Equiv.refl A).prodCongr (Flags.flip (B j))) := by
  rw [Sites.one,double,State.retain_retain,State.pull_retain]
  apply P.retain_congr
  · exact fun _ => rfl
  intro x y
  let f := atSite (S := Twins S) A (Flagged B) j (side s true)
  let g := atSite A (Flagged B) j s
  let a := isolate (Flagged B) j s
  change (((f.symm ((joined A B S).symm x).1).2,x.2.1) =
      ((f.symm ((joined A B S).symm y).1).2,y.2.1)) ↔
    (a x.1.2,x.2.1,(g.symm x.2).2) = (a y.1.2,y.2.1,(g.symm y.2).2)
  rw [Prod.mk.injEq]
  conv_rhs => rw [Prod.mk.injEq,a.injective.eq_iff,Prod.mk.injEq]
  refine ((and_congr_left' (other j s true x y)).trans ?_)
  exact ⟨fun h => ⟨h.1.2,h.2,h.1.1⟩,fun h => ⟨⟨h.2.2,h.1⟩,h.2.1⟩⟩

variable [DecidableEq A] [∀ j, DecidableEq (B j)]

theorem right (h : Reflects G P) (j : X) (s : S j) (c : Bool) :
    Flags.remove (one (double P) j (side s c)).rightMarg.A =
      Flags.remove (one G j s).rightMarg.A := by
  cases c
  · change Flags.remove (one (double P) j (Sum.inl s)).rightMarg.A = _
    rw [first_joint,State.ext h.1]
  · change Flags.remove (one (double P) j (Sum.inr s)).rightMarg.A = _
    rw [second_joint,pull_right]
    change Flags.remove ((P.retain (crossed (atSite A (Flagged B) j s))).rightMarg.A.submatrix
      (Flags.flip (B j)) (Flags.flip (B j))) = _
    rw [cross_right_transpose P _ h.2.1,Flags.remove_transpose_flip]
    rfl

theorem right_state (h : Reflects G P) (j : X) (s : S j) (c : Bool) :
    Flags.remove_state (one (double P) j (side s c)).rightMarg =
      Flags.remove_state (one G j s).rightMarg := State.ext (right h j s c)

end LogRank.PPT.Twin
