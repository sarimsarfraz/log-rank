module
public import LogRank.PPTSample.Basic
public import LogRank.PPTFlags.Lift
public import LogRank.PPTView.Marginal

/-! Merge two copies of all groups and flip the flags in the second copy. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Twin
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Sites Sample Mirror

variable {A X I J : Type} {B R S : X → Type}

def joined (A : Type) (B S : X → Type) :
    System A (Flagged B) (Twins S) × A ≃
      System A (Flagged B) S × System A (Flagged B) S where
  toFun x := ((x.1.1,fun j s => x.1.2 j (.inl s)),
    (x.2,fun j s => Flags.flip (B j) (x.1.2 j (.inr s))))
  invFun x := ((x.1.1,fun j => Sum.elim (x.1.2 j) (Flags.flip (B j) ∘ x.2.2 j)),x.2.1)
  left_inv x := by
    refine Prod.ext (Prod.ext rfl ?_) rfl
    funext j s
    cases s <;> simp [Flags.flip_flip]
  right_inv x := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext j s
    exact Flags.flip_flip _

lemma joined_eq (x y : System A (Flagged B) S × System A (Flagged B) S) :
    ((joined A B S).symm x).1.2 = ((joined A B S).symm y).1.2 ↔
      x.1.2 = y.1.2 ∧ x.2.2 = y.2.2 := by
  constructor
  · intro h
    exact ⟨funext fun j => funext fun s => congrFun (congrFun h j) (.inl s),
      funext fun j => funext fun s => (Flags.flip _).injective
        (congrFun (congrFun h j) (.inr s))⟩
  · rintro ⟨h,g⟩
    funext j s
    change Sum.elim (x.1.2 j) (Flags.flip (B j) ∘ x.2.2 j) s =
      Sum.elim (y.1.2 j) (Flags.flip (B j) ∘ y.2.2 j) s
    rw [h,g]

variable [Fintype A] [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [∀ j, Fintype (B j)] [∀ j, Fintype (R j)]
    [∀ j, DecidableEq (R j)] [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]

def double (P : State (System A (Flagged B) S × System A (Flagged B) S)) :
    State (System A (Flagged B) (Twins S)) :=
  P.retain (joined A B S)

variable {G : State (System A (Flagged B) S)}
    {P : State (System A (Flagged B) S × System A (Flagged B) S)}

lemma left_copy : (double P).leftMarg = P.leftMarg.leftMarg := by
  change (double P).retain (Equiv.refl _) = (P.retain (Equiv.refl _)).retain (Equiv.refl _)
  rw [double,State.retain_retain,State.retain_retain]
  apply P.retain_congr
  · exact fun _ => rfl
  intro x y
  change (((joined A B S).symm x).1.2,x.2.1) = (((joined A B S).symm y).1.2,y.2.1) ↔
    (x.1.2,x.2) = (y.1.2,y.2)
  rw [Prod.mk.injEq,Prod.mk.injEq,joined_eq]
  exact ⟨fun h => ⟨h.1.1,Prod.ext h.2 h.1.2⟩,
    fun h => ⟨⟨h.1,congrArg Prod.snd h.2⟩,congrArg Prod.fst h.2⟩⟩

variable [DecidableEq A] [∀ j, DecidableEq (B j)]

theorem left (h : Reflects G P) : (double P).leftMarg = G.leftMarg := by
  rw [left_copy,State.ext h.1]

end LogRank.PPT.Twin
