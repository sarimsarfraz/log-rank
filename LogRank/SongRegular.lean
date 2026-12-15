module

public import LogRank.SongRegular.Optimize
public import LogRank.SongRegular.Compression

/-!
# Regularization of a finite marginal

The likelihood and quadratic variance conclusions of Song–Zhang, Lemma 3.2
(https://hexagonmath.org/pdf/2612.01226v1), with an adaptive ellipsoid in place
of a lattice basis. The input may contain zero entries. No lower bound on the
support rank or on its positive masses is imposed.
-/

@[expose] public section
noncomputable section
namespace LogRank.SongZhang

open Entropy PowersEntropy Matrix Real
open scoped Classical Matrix ComplexOrder

theorem regularize {X α : Type} [Fintype X] [Fintype α] [DecidableEq α]
    (p : Law X) (a : X → α → ℝ) {n : ℕ} {V : ℝ}
    (hn : 50 ≤ n) (hd : Fintype.card α ≤ n+1)
    (ha : ∀ x i, a x i = -1 ∨ a x i = 0 ∨ a x i = 1) (hV : 0 < V) (hv : V ≤ 2 * n) :
    ∃ μ : Law X, (∀ x, μ x ≤ exp (32 * (n:ℝ) / V * log (2*(n:ℝ))) * p x) ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (u : X → ι → ℝ),
      (∀ i, ∃ w : α → ℝ, ∀ x, 0 < μ x → u x i = a x ⬝ᵥ w) →
      White μ u → Quadratic μ u (4*V) := by
  have hN : (100 : ℝ) ≤ 2 * n := by exact_mod_cast (show 100 ≤ 2 * n by omega)
  have hdim : (Fintype.card α : ℝ) ≤ 2 * n :=
    by exact_mod_cast (show Fintype.card α ≤ 2 * n by omega)
  obtain ⟨μ,ε,R,T,U,hε,h,hU,hpoint⟩ := Adaptive.construct a p ha hN hdim hV hv
  refine ⟨μ,?_,fun _ hspan hw => h.quadratic hε hV hU hspan hw⟩
  rw [show (32:ℝ) * n = 16 * (2 * (n:ℝ)) by ring]
  exact hpoint

theorem regularization : Regularization := by
  refine ⟨32,by norm_num,50,?_⟩
  intro X α _ _ _ p a n V hn hd _ ha hV hv
  exact regularize p a hn hd (fun x i => (ha x i).imp_right Or.inr)
    (zero_lt_one.trans_le hV) (by linarith only [hv,hV])

end LogRank.SongZhang
