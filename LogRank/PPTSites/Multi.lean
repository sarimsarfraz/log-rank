module
public import LogRank.PPTSites.Sites
public import LogRank.PPTSites.Rest

/-! Symmetry and nested restrictions of many groups. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C D I J K L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]


namespace Sites

variable {X : Type} {B S R U : X → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (B j)] [∀ j, Fintype (S j)]
    [∀ j, DecidableEq (S j)] [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]
    [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)]

def move (A : Type) (B : X → Type) (σ : ∀ j, Equiv.Perm (S j)) : Equiv.Perm (System A B S) :=
  (Equiv.refl A).prodCongr (Equiv.piCongrRight fun j => (σ j).symm.arrowCongr (Equiv.refl (B j)))

variable (G : State (System A B S))

lemma marginal_refl : marginal G (fun j => Function.Embedding.refl (S j)) = G := by
  apply State.retain_all
  · exact fun _ => rfl
  · exact fun x y => funext fun j =>
      (Site.away_iff _ _ _).mpr (Site.away_refl (x.2 j) (y.2 j))

lemma marginal_comp (e : ∀ j, R j ↪ S j) (f : ∀ j, U j ↪ R j) :
    marginal (marginal G e) f = marginal G (fun j => (f j).trans (e j)) := by
  rw [marginal,marginal,State.retain_retain,marginal]
  apply G.retain_congr
  · exact fun _ => rfl
  intro x y
  have h (j : X) := Site.away_trans (e j) (f j) (x.2 j) (y.2 j)
  constructor
  · intro he
    exact funext fun j => (Site.away_iff _ _ _).mpr ((h j).mp
      ⟨(Site.away_iff _ _ _).mp (congrFun (congrArg Prod.fst he) j),
        (Site.away_iff _ _ _).mp (congrFun (congrArg Prod.snd he) j)⟩)
  · intro he
    have hh (j : X) := (h j).mpr ((Site.away_iff _ _ _).mp (congrFun he j))
    exact Prod.ext (funext fun j => (Site.away_iff _ _ _).mpr (hh j).1)
      (funext fun j => (Site.away_iff _ _ _).mpr (hh j).2)

lemma marginal_move {e f : ∀ j, R j ↪ S j} (σ : ∀ j, Equiv.Perm (S j))
    (he : ∀ j r, σ j (e j r) = f j r) :
    marginal (G.pull (move A B σ).symm) e = marginal G f := by
  rw [marginal,State.retain_pull,marginal]
  apply G.retain_congr
  · intro x
    exact Prod.ext rfl (funext fun j => funext fun r => congrArg (x.2 j) (he j r))
  · intro x y
    have h (j : X) := (Site.away_iff (e j) (x.2 j ∘ σ j) (y.2 j ∘ σ j)).trans
      ((Site.away_post (σ j) (he j) (x.2 j) (y.2 j)).trans (Site.away_iff _ _ _).symm)
    exact ⟨fun h' => funext fun j => (h j).mp (congrFun h' j),
      fun h' => funext fun j => (h j).mpr (congrFun h' j)⟩

lemma move_marginal (e : ∀ j, R j ↪ S j) (σ : ∀ j, Equiv.Perm (R j)) :
    (marginal G e).pull (move A B σ).symm =
      marginal G (fun j => (σ j).toEmbedding.trans (e j)) := by
  rw [marginal,State.pull_retain,marginal]
  apply G.retain_congr
  · exact fun _ => rfl
  · intro x y
    have h (j : X) := (Site.away_iff (e j) (x.2 j) (y.2 j)).trans
      ((Site.away_pre (e j) (σ j) (x.2 j) (y.2 j)).trans (Site.away_iff _ _ _).symm)
    exact ⟨fun h' => funext fun j => (h j).mp (congrFun h' j),
      fun h' => funext fun j => (h j).mpr (congrFun h' j)⟩

variable {G}

lemma Symmetric.eq (h : Symmetric G) (e f : ∀ j, R j ↪ S j) : marginal G e = marginal G f := by
  choose σ he using fun j => Equiv.Perm.exists_extending_pair (e j) (f j)
    (e j).injective (f j).injective
  have hx : G.pull (move A B σ).symm = G := State.ext (Matrix.ext (h (fun j => (σ j).symm)))
  exact (congrArg (fun H => marginal H e) hx.symm).trans (marginal_move G σ he)

lemma Symmetric.marginal (h : Symmetric G) (e : ∀ j, R j ↪ S j) :
    Symmetric (Sites.marginal G e) := by
  intro σ x y
  have he := (move_marginal G e (fun j => (σ j).symm)).trans (h.eq _ e)
  exact congrArg (fun H => H.A x y) he

end Sites
end LogRank.PPT
