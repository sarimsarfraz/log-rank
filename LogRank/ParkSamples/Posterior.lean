module
public import LogRank.ParkSamples.Split

/-! A posterior family retains the original averaged sparsity. -/
@[expose] public section
noncomputable section
namespace LogRank.Park
open Entropy Entropy.Law Finset Real
open scoped Classical
open Heat Marton

variable {G : Type} [AddCommGroup G] [Fintype G]

namespace Family

variable (F : Family G)

def post : Family G where
  I := F.I × F.I × G × G
  μ := F.μ.bind fun i => F.μ.bind fun j =>
    ((F.P i).pair (F.P j)).push fun x => (i,j,x)
  P x := given (F.P x.1) (F.P x.2.1) x.2.2

lemma E_post (f : Law G → ℝ) :
    F.post.μ.E (fun i => f (F.post.P i)) =
      F.μ.E fun i => F.μ.E fun j =>
        ((F.P i).pair (F.P j)).E (fun x => f (given (F.P i) (F.P j) x)) := by
  unfold post
  dsimp only
  simp only [E_bind,E_push]

lemma h_post : F.post.h = F.e := by
  rw [h,E_post F H]
  simp only [H_given,e]

lemma sparse_post {r : ℝ} (hs : F.Sparse r) : F.post.Sparse r := by
  intro V
  rw [E_post F (fun p => hidden p V)]
  exact (F.μ.E_mono (fun i _ => F.μ.E_le_of_forall_le
    (fun j _ => hidden_given (F.P i) (F.P j) V))).trans (hs V)

def four (g : Law G → Law G → Law G → Law G → ℝ) :=
  F.μ.E fun i => F.μ.E fun j => F.μ.E fun k => F.μ.E fun l => g (F.P i) (F.P j) (F.P k) (F.P l)

lemma pair_post (f : Law G → ℝ) :
    F.post.sums.μ.E (fun i => f (F.post.sums.P i)) =
      F.four (fun p q r s => (Grid.grid p q r s).E (fun x => f (Grid.out p q r s x))) := by
  change (F.post.μ.pair F.post.μ).E (fun x => f (F.post.P x.1 ⊛ F.post.P x.2)) = _
  rw [E_pair,E_post F (fun p => F.post.μ.E (fun i => f (p ⊛ F.post.P i)))]
  refine F.μ.E_congr fun i _ => F.μ.E_congr fun j _ => ?_
  simp only [Grid.grid,Grid.out,E_pair]
  let a := F.P i
  let b := F.P j
  let g (x : G × G) (k l : F.I) :=
    ((F.P k).pair (F.P l)).E fun y => f (given a b x ⊛ given (F.P k) (F.P l) y)
  calc
    _ = (a.pair b).E (fun x => F.μ.E (fun k => F.μ.E (g x k))) := by
      rw [E_pair]
      refine a.E_congr fun x _ => b.E_congr fun y _ => ?_
      exact F.E_post (fun p => f (given a b (x,y) ⊛ p))
    _ = _ := by
      rw [E_comm (a.pair b) F.μ]
      refine F.μ.E_congr fun k _ => ?_
      rw [E_comm (a.pair b) F.μ]
      simp only [g,E_pair,a,b]

end Family

end LogRank.Park
