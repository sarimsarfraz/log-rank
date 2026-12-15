module
public import LogRank.PPTInfinite.Tower

/-! Coordinate identities for an extra site kept along every restriction. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Site
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B : Type} [Fintype A] [Fintype B]
    {R S U : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U]


def adjoin (A B R : Type) : (A × (R → B)) × B ≃ A × (Option R → B) where
  toFun x := (x.1.1,fun i => Option.elim i x.2 x.1.2)
  invFun y := ((y.1,fun i => y.2 (some i)),y.2 none)
  left_inv _ := rfl
  right_inv y := Prod.ext rfl (funext fun i => by cases i <;> rfl)

def keep (A B : Type) (e : R ↪ S) :
    ((A × (R → B)) × B) × (Rest e → B) ≃ (A × (S → B)) × B where
  toFun x := (split A B e (x.1.1,x.2),x.1.2)
  invFun y := ((((split A B e).symm y.1).1,y.2),((split A B e).symm y.1).2)
  left_inv x := by simp only [Equiv.symm_apply_apply]
  right_inv y := by simp only [Prod.mk.eta,Equiv.apply_symm_apply]

omit [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S] [Fintype B] in
lemma away_option (e : R ↪ S) (x y : Option S → B) :
    Away e.optionMap x y ↔ Away e (x ∘ some) (y ∘ some) := by
  constructor
  · intro h s hs
    apply h (some s)
    rintro ⟨_|r,hr⟩
    · cases hr
    · exact hs ⟨r,Option.some.inj hr⟩
  · rintro h (_|s) hs
    · exact (hs ⟨none,rfl⟩).elim
    · apply h s
      rintro ⟨r,rfl⟩
      exact hs ⟨some r,rfl⟩

lemma adjoin_marginal (G : State (A × (Option S → B))) (e : R ↪ S) :
    (marginal G e.optionMap).pull (adjoin A B R) =
      (G.pull (adjoin A B S)).retain (keep A B e) := by
  rw [marginal,State.pull_retain,State.retain_pull]
  apply G.retain_congr
  · exact fun _ => rfl
  · intro x y
    exact (away_iff e.optionMap x.2 y.2).trans
      ((away_option e x.2 y.2).trans (away_iff _ _ _).symm)

lemma adjoin_left (G : State (A × (Option R → B))) :
    (G.pull (adjoin A B R)).leftMarg = marginal G (old R) := by
  change G.retain (adjoin A B R) = G.retain (split A B (old R))
  apply G.retain_congr
  · exact fun _ => rfl
  intro x y
  refine Iff.trans ?_ (away_iff (old R) x.2 y.2).symm
  constructor
  · rintro h (_|i) hi
    · exact h
    · exact (hi ⟨i,rfl⟩).elim
  · exact fun h => h none (by rintro ⟨i,hi⟩; cases hi)

end LogRank.PPT.Site
