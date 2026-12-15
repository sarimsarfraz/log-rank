module
public import LogRank.PPTSites.Individual
public import LogRank.PPTSites.Average

/-! Independent symmetrization of each group and its effect on single-site marginals. -/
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

abbrev Perms (S : X → Type) := ∀ j, Equiv.Perm (S j)

def symmetrize (G : State (System A B S)) :=
  mean (equiprobable (Perms S)) (fun σ => G.pull (move A B σ))

variable (G : State (System A B S))

lemma symmetric : Symmetric (symmetrize G) := by
  intro σ x y
  rw [symmetrize,average_A]
  simp only [Matrix.smul_apply,Matrix.sum_apply,State.pull_apply]
  exact congrArg (_ • ·) (Equiv.sum_comp (Equiv.mulLeft σ)
    (fun τ => G.A (reorder τ x) (reorder τ y)))

lemma symmetrize_posDef (hg : G.A.PosDef) : (symmetrize G).A.PosDef :=
  mean_posDef _ _ (fun _ => State.pull_posDef hg _) fun _ => by
    simp only [equiprobable]
    positivity

lemma one_average (j : X) (i : S j) :
    one (symmetrize G) j i =
    mean (equiprobable (Perms S)) (fun σ => one G j ((σ j).symm i)) := by
  rw [one,symmetrize,mean_retain]
  exact congrArg _ (funext fun σ => one_move G (fun k => (σ k).symm) j i)

lemma sum_one (j : X) : ∑ i, (one (symmetrize G) j i).A = ∑ i, (one G j i).A := by
  simp only [one_average,mean]
  rw [sum_comm]
  have he (σ : Perms S) :
      ∑ i, (one G j ((σ j).symm i)).A = ∑ i, (one G j i).A :=
    Equiv.sum_comp (σ j).symm (fun i => (one G j i).A)
  simp only [← Finset.smul_sum,he,← Finset.sum_smul,Law.total,one_smul]

lemma one_symmetrize (j : X) [Nonempty (S j)] (i : S j) :
    one (symmetrize G) j i = mean (equiprobable (S j)) (one G j) := by
  have h : mean (equiprobable (S j)) (one (symmetrize G) j) =
      mean (equiprobable (S j)) (one G j) := by
    apply State.ext
    rw [average_A,average_A,sum_one]
  rw [← h,show one (symmetrize G) j = (fun _ => one (symmetrize G) j i) from
    funext fun r => (symmetric G).one j r i,mean_const]

lemma symmetrize_left : (symmetrize G).leftMarg = G.leftMarg := by
  have h (σ : Perms S) : (G.pull (move A B σ)).leftMarg = G.leftMarg := by
    apply State.ext
    ext i j
    rw [State.leftMarg_apply,State.leftMarg_apply]
    exact Equiv.sum_comp (Equiv.piCongrRight fun k => (σ k).symm.arrowCongr (Equiv.refl (B k)))
      (fun x => G.A (i,x) (j,x))
  have hr := mean_retain (equiprobable (Perms S)) (fun σ => G.pull (move A B σ))
    (Equiv.refl (System A B S))
  simpa only [symmetrize,State.retain,State.pull_refl,h,mean_const] using hr

end Sites
end LogRank.PPT
