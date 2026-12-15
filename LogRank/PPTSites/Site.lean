module
public import LogRank.PPTSites.Reduction

/-! Restricting one group of interchangeable registers along any embedding. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C D I J K L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]


namespace Site

variable {R S : Type}

abbrev Rest (e : R ↪ S) := {s : S // s ∉ Set.range e}

def join (e : R ↪ S) : R ⊕ Rest e ≃ S :=
  ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl (Rest e))).trans
    (Equiv.sumCompl (fun s => s ∈ Set.range e))

lemma join_left (e : R ↪ S) (r : R) : join e (Sum.inl r) = e r := rfl

lemma join_right (e : R ↪ S) (s : Rest e) : join e (Sum.inr s) = s.val := rfl

def merge (B : Type) (e : R ↪ S) : (R → B) × (Rest e → B) ≃ (S → B) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans ((join e).arrowCongr (Equiv.refl B))

def split (A B : Type) (e : R ↪ S) :
    (A × (R → B)) × (Rest e → B) ≃ A × (S → B) :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.refl A).prodCongr (merge B e))

omit [Fintype A] [Fintype B] in
lemma split_symm (e : R ↪ S) (x : A × (S → B)) :
    (split A B e).symm x = ((x.1,x.2 ∘ e),fun s => x.2 s.val) := rfl

def reorder (σ : Equiv.Perm S) (x : A × (S → B)) := (x.1,x.2 ∘ σ)

variable [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]

def marginal (G : State (A × (S → B))) (e : R ↪ S) : State (A × (R → B)) :=
  G.retain (split A B e)

def Symmetric (G : State (A × (S → B))) : Prop :=
  ∀ (σ : Equiv.Perm S) (x y : A × (S → B)), G.A (reorder σ x) (reorder σ y) = G.A x y

lemma marginal_apply (G : State (A × (S → B))) (e : R ↪ S) (x y : A × (R → B)) :
    (marginal G e).A x y = ∑ b : Rest e → B,
      G.A (split A B e (x,b)) (split A B e (y,b)) := G.retain_apply _ x y

lemma marginal_posDef {G : State (A × (S → B))} (hg : G.A.PosDef) (e : R ↪ S) :
    (marginal G e).A.PosDef := State.retain_posDef hg _

end Site

end LogRank.PPT
