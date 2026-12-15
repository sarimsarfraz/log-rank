module
public import LogRank.PPTSites.One

/-! Iterated restrictions and permutation symmetry of one group. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C D I J K L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]


namespace Site
variable {R S U : Type} [Fintype R] [Fintype S] [Fintype U]
    [DecidableEq R] [DecidableEq S] [DecidableEq U]

def move (A B : Type) (σ : Equiv.Perm S) : Equiv.Perm (A × (S → B)) :=
  (Equiv.refl A).prodCongr (σ.symm.arrowCongr (Equiv.refl B))

variable (G : State (A × (S → B)))

lemma marginal_refl : marginal G (Function.Embedding.refl S) = G := by
  apply State.retain_all
  · exact fun _ => rfl
  · exact fun x y => (away_iff _ _ _).mpr (away_refl x.2 y.2)

lemma marginal_comp (e : R ↪ S) (f : U ↪ R) :
    marginal (marginal G e) f = marginal G (f.trans e) := by
  rw [marginal,marginal,State.retain_retain,marginal]
  apply G.retain_congr
  · exact fun _ => rfl
  intro x y
  change ((fun r : Rest f => (x.2 ∘ e) r.val),fun s : Rest e => x.2 s.val) =
    ((fun r : Rest f => (y.2 ∘ e) r.val),fun s : Rest e => y.2 s.val) ↔
    (fun s : Rest (f.trans e) => x.2 s.val) = (fun s => y.2 s.val)
  rw [Prod.mk.injEq,away_iff,away_iff,away_iff,away_trans]

lemma marginal_move {e f : R ↪ S} (σ : Equiv.Perm S) (he : ∀ r, σ (e r) = f r) :
    marginal (G.pull (move A B σ).symm) e = marginal G f := by
  rw [marginal,State.retain_pull,marginal]
  apply G.retain_congr
  · intro x
    exact Prod.ext rfl (funext fun r => congrArg x.2 (he r))
  · intro x y
    exact (away_iff e (x.2 ∘ σ) (y.2 ∘ σ)).trans
      ((away_post σ he x.2 y.2).trans (away_iff f x.2 y.2).symm)

lemma move_marginal (e : R ↪ S) (σ : Equiv.Perm R) :
    (marginal G e).pull (move A B σ).symm = marginal G (σ.toEmbedding.trans e) := by
  rw [marginal,State.pull_retain,marginal]
  apply G.retain_congr
  · exact fun _ => rfl
  · intro x y
    exact (away_iff e x.2 y.2).trans
      ((away_pre e σ x.2 y.2).trans (away_iff _ x.2 y.2).symm)

variable {G}

lemma Symmetric.eq (h : Symmetric G) (e f : R ↪ S) : marginal G e = marginal G f := by
  obtain ⟨σ,he⟩ := Equiv.Perm.exists_extending_pair e f e.injective f.injective
  have hx : G.pull (move A B σ).symm = G := State.ext (Matrix.ext (h σ.symm))
  exact (congrArg (fun H => marginal H e) hx.symm).trans (marginal_move G σ he)

lemma Symmetric.marginal (h : Symmetric G) (e : R ↪ S) : Symmetric (Site.marginal G e) := by
  intro σ x y
  have he := (move_marginal G e σ.symm).trans (h.eq _ e)
  exact congrArg (fun H => H.A x y) he

lemma Symmetric.one (h : Symmetric G) (i j : S) : one G i = one G j := by
  let e (i : S) : Unit ↪ S := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
  exact (one_marginal G (e i) ()).symm.trans
    ((congrArg (fun H => Site.one H ()) (h.eq (e i) (e j))).trans (one_marginal G (e j) ()))

end Site
end LogRank.PPT
