module
public import LogRank.PPTSites.Site

/-! Tensor products indexed by several groups of interchangeable registers. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C D I J K L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]


namespace Sites

variable {X : Type} {B S R : X → Type}

abbrev Coords {X : Type} (B S : X → Type) := ∀ j, S j → B j

abbrev System {X : Type} (A : Type) (B S : X → Type) := A × Coords B S

abbrev Rest (e : ∀ j, R j ↪ S j) : X → Type := fun j => Site.Rest (e j)

def zip (P Q : X → Type) : ((∀ i, P i) × (∀ i, Q i)) ≃ (∀ i, P i × Q i) where
  toFun x i := (x.1 i,x.2 i)
  invFun f := (fun i => (f i).1,fun i => (f i).2)
  left_inv _ := rfl
  right_inv _ := rfl

def merge (B : X → Type) (e : ∀ j, R j ↪ S j) :
    Coords B R × Coords B (Rest e) ≃ Coords B S :=
  (zip _ _).trans (Equiv.piCongrRight fun j => Site.merge (B j) (e j))

def split (A : Type) (B : X → Type) (e : ∀ j, R j ↪ S j) :
    System A B R × Coords B (Rest e) ≃ System A B S :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.refl A).prodCongr (merge B e))

omit [Fintype A] in
lemma split_symm (e : ∀ j, R j ↪ S j) (x : System A B S) :
    (split A B e).symm x = ((x.1,fun j => x.2 j ∘ e j),fun j s => x.2 j s.val) := rfl

def reorder (σ : ∀ j, Equiv.Perm (S j)) (x : System A B S) : System A B S :=
  (x.1,fun j => x.2 j ∘ σ j)

variable [Fintype X] [DecidableEq X] [∀ j, Fintype (B j)]
    [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)] [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]

def marginal (G : State (System A B S)) (e : ∀ j, R j ↪ S j) : State (System A B R) :=
  G.retain (split A B e)

def Symmetric (G : State (System A B S)) : Prop :=
  ∀ (σ : ∀ j, Equiv.Perm (S j)) (x y : System A B S),
    G.A (reorder σ x) (reorder σ y) = G.A x y

lemma marginal_apply (G : State (System A B S)) (e : ∀ j, R j ↪ S j) (x y : System A B R) :
    (marginal G e).A x y = ∑ b : Coords B (Rest e),
      G.A (split A B e (x,b)) (split A B e (y,b)) := G.retain_apply _ x y

lemma marginal_posDef {G : State (System A B S)} (hg : G.A.PosDef) (e : ∀ j, R j ↪ S j) :
    (marginal G e).A.PosDef := State.retain_posDef hg _

end Sites
end LogRank.PPT
