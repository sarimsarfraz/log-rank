module
public import LogRank.PPTSites.Average

/-! Symmetrization preserves the sum of the one-site marginals. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C D I J K L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]


namespace Site
variable {S : Type} [Fintype S] [DecidableEq S]

def symmetrize (G : State (A × (S → B))) :=
  mean (equiprobable (Equiv.Perm S)) (fun σ => G.pull (move A B σ))

variable (G : State (A × (S → B)))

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

lemma one_move (σ : Equiv.Perm S) (i : S) :
    one (G.pull (move A B σ)) i = one G (σ.symm i) := by
  let e (j : S) : Unit ↪ S := ⟨fun _ => j,fun _ _ _ => Subsingleton.elim _ _⟩
  have h : marginal (G.pull (move A B σ)) (e i) = marginal G (e (σ.symm i)) :=
    marginal_move G σ.symm fun _ => rfl
  exact (one_marginal _ (e i) ()).symm.trans
    ((congrArg (fun H => one H ()) h).trans (one_marginal _ (e (σ.symm i)) ()))

lemma one_average (i : S) :
    one (symmetrize G) i = mean (equiprobable (Equiv.Perm S)) (fun σ => one G (σ.symm i)) := by
  rw [one,symmetrize,mean_retain]
  exact congrArg _ (funext fun σ => one_move G σ i)

lemma sum_one : ∑ i, (one (symmetrize G) i).A = ∑ i, (one G i).A := by
  simp only [one_average,mean]
  rw [sum_comm]
  have he (σ : Equiv.Perm S) :
      ∑ i, (one G (σ.symm i)).A = ∑ i, (one G i).A :=
    Equiv.sum_comp σ.symm (fun i => (one G i).A)
  simp only [← Finset.smul_sum,he,← Finset.sum_smul,Law.total,one_smul]

lemma one_symmetrize [Nonempty S] (i : S) : one (symmetrize G) i =
    mean (equiprobable S) (one G) := by
  have h : mean (equiprobable S) (one (symmetrize G)) = mean (equiprobable S) (one G) := by
    apply State.ext
    rw [average_A,average_A,sum_one]
  rw [← h,show one (symmetrize G) = (fun _ => one (symmetrize G) i) from
    funext fun j => (symmetric G).one j i,mean_const]

lemma marginal_left {R : Type} [Fintype R] [DecidableEq R] (e : R ↪ S) :
    (marginal G e).leftMarg = G.leftMarg := by
  apply State.ext
  ext i j
  simp only [State.leftMarg_apply,marginal_apply]
  rw [← Equiv.sum_comp (merge B e) (fun x => G.A (i,x) (j,x)),Fintype.sum_prod_type]
  rfl

lemma symmetrize_left : (symmetrize G).leftMarg = G.leftMarg := by
  have h (σ : Equiv.Perm S) : (G.pull (move A B σ)).leftMarg = G.leftMarg := by
    apply State.ext
    ext i j
    rw [State.leftMarg_apply,State.leftMarg_apply]
    exact Equiv.sum_comp (σ.symm.arrowCongr (Equiv.refl B)) (fun x => G.A (i,x) (j,x))
  have hr := mean_retain (equiprobable (Equiv.Perm S)) (fun σ => G.pull (move A B σ))
    (Equiv.refl (A × (S → B)))
  simpa only [symmetrize,State.retain,State.pull_refl,h,mean_const] using hr

end Site
end LogRank.PPT
