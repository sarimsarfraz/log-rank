module
public import LogRank.PPTCounts.Partition

/-! Entropy is independent of the type used to index a given number of symmetric sites. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Counts
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Real Sites Sample

variable {X A : Type} {B S R U V : X → Type}

variable [Fintype X] [DecidableEq X] [Fintype A] [∀ j, Fintype (B j)]
  [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)] [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]
  [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)] [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]

variable [DecidableEq A] [∀ j, DecidableEq (B j)]

variable (G : State (System A B S))

def coordsEquiv (B : X → Type) (e : ∀ j, R j ≃ S j) :
    Coords B R ≃ Coords B S :=
  Equiv.piCongrRight fun j => (e j).arrowCongr (Equiv.refl (B j))

omit [DecidableEq A] [∀ j, DecidableEq (B j)] in
lemma reindex (e : ∀ j, R j ≃ S j) :
    marginal G (fun j => (e j).toEmbedding) =
      G.pull ((Equiv.refl A).prodCongr (coordsEquiv B e)) := by
  let f := (Equiv.refl A).prodCongr (coordsEquiv B e)
  let g := (Equiv.prodUnique (System A B R) Unit).trans f
  have h : G.retain g = G.pull f := by
    apply State.ext
    ext
    rw [State.retain_apply,Fintype.sum_unique]
    rfl
  refine Eq.trans ?_ h
  apply G.retain_congr
  · exact fun _ => rfl
  intro x y
  refine iff_of_true ?_ (Subsingleton.elim _ _)
  funext j s
  exact (s.property ((e j).surjective s.val)).elim

lemma entropy_reindex (e : ∀ j, R j ≃ S j) :
    let H := marginal G (fun j => (e j).toEmbedding)
    H.H = G.H ∧ H.rightMarg.H = G.rightMarg.H := by
  rw [reindex]
  have h : (G.pull ((Equiv.refl A).prodCongr (coordsEquiv B e))).rightMarg =
      G.rightMarg.pull (coordsEquiv B e) := by
    apply State.ext
    ext i j
    simp only [State.rightMarg_apply,State.pull_apply]
    rfl
  exact ⟨G.pull_entropy _,(congrArg State.H h).trans (G.rightMarg.pull_entropy _)⟩

variable {G}

lemma identical (hs : Symmetric G) (e : Picks R S) (f : Picks U S)
    (h : width R = width U) :
    (marginal G e).H = (marginal G f).H ∧
    (marginal G e).rightMarg.H = (marginal G f).rightMarg.H := by
  let p (j : X) : R j ≃ U j := Fintype.equivOfCardEq (congrFun h j)
  have he := entropy_reindex (marginal G f) p
  dsimp only at he
  rw [marginal_comp,hs.eq _ e] at he
  exact he

end LogRank.PPT.Counts
