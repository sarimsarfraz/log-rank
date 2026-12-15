module
public import LogRank.PPTSites.Multi
public import LogRank.PPTSites.One
public import LogRank.PPTSites.Hull

/-! Products of identical states within each group and the individual-site marginals. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C D I J K L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]


namespace Sites

variable {X : Type} {B S R : X → Type}

def power (S : X → Type) [Fintype X] [∀ j, Fintype (S j)] [∀ j, Fintype (B j)]
    (α : State A) (β : ∀ j, State (B j)) : Mat (System A B S) :=
  Matrix.of fun x y => α.A x.1 y.1 * ∏ j, ∏ s, (β j).A (x.2 j s) (y.2 j s)

def powers (A : Type) (B S : X → Type) [Fintype A] [Fintype X] [∀ j, Fintype (B j)]
    [∀ j, Fintype (S j)] :=
  Set.range (fun p : State A × (∀ j, State (B j)) => power S p.1 p.2)

abbrev Other (B S : X → Type) (j : X) (s : S j) :=
  (Site.Except s → B j) × (∀ k : Site.Except j, S k.val → B k.val)

variable [DecidableEq X] [∀ j, DecidableEq (S j)]

def isolate (B : X → Type) (j : X) (s : S j) : Coords B S ≃ B j × Other B S j s :=
  (Equiv.piSplitAt j (fun k => S k → B k)).trans
    (((Equiv.funSplitAt s (B j)).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

def atSite (A : Type) (B : X → Type) (j : X) (s : S j) :
    (A × B j) × Other B S j s ≃ System A B S :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.refl A).prodCongr (isolate B j s).symm)

omit [Fintype A] in
lemma atSite_symm (j : X) (s : S j) (x : System A B S) :
    (atSite A B j s).symm x = ((x.1,x.2 j s),(fun r : Site.Except s => x.2 j r.val,fun k : Site.Except j => x.2 k.val)) :=
  rfl

variable [Fintype X] [∀ j, Fintype (B j)] [∀ j, Fintype (S j)]

def one (G : State (System A B S)) (j : X) (s : S j) : State (A × B j) :=
  G.retain (atSite A B j s)

lemma one_apply (G : State (System A B S)) (j : X) (s : S j) (x y : A × B j) :
    (one G j s).A x y = ∑ b, G.A (atSite A B j s (x,b)) (atSite A B j s (y,b)) :=
  G.retain_apply _ _ _

end Sites
end LogRank.PPT
