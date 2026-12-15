module
public import LogRank.TangentOptimize.Weak
public import LogRank.TangentOptimize.Product

/-! Exact cancellation by the normal equation in the two test pairings. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


namespace Point
variable (g : Point X Y Z V) (H : ℝ) (μ : Law X)

def aux (x : X) := solve H g.T (g.J x)

def old (x : X) := g.J x * g.aux H x

omit [Fintype X] [Fintype U] in
lemma old_eq (z : X → U × Z → ℝ) :
    move (g.old H) z = move g.J (move (g.aux H) z) := by
  exact move_comp _ _ _

lemma pair_normal (z : X → U × Z → ℝ) (w : X → U × V → ℝ) :
    pair μ (move (g.aux H) z) (move (fun _ => penaltyMap g.T) w) +
      H^2 * pair μ (move (g.old H) z) (move g.J w) =
        H^2 * pair μ z (move (fun _ => g.T) w) := by
  let N x := normal H g.T (g.J x)
  have hh : move N w = move (fun _ => penaltyMap g.T) w +
      H^2 • move (fun x => (g.J x)ᵀ) (move g.J w) := by
    rw [← move_comp, ← move_smul, ← move_plus]
    rfl
  have he : move (fun x => (N x)ᵀ) (move (g.aux H) z) =
      H^2 • move (fun _ => g.Tᵀ) z := by
    rw [← move_comp, ← move_smul]
    refine congrArg (fun A => move A z) ?_
    funext x
    change (normal H g.T (g.J x))ᵀ * solve H g.T (g.J x) = _
    rw [pd_symm (normal_pd _ _ _),normal_solve]
    rfl
  rw [g.old_eq,← pair_adjoint _ _ _ g.J,← pair_smul,← pair_add,← hh,pair_move,he]
  have hz (f g : X → U × V → ℝ) : pair μ (H^2 • f) g = H^2 * pair μ f g := by
    simp only [pair,Pi.smul_apply,smul_dotProduct,smul_eq_mul,Law.E_mul_left]
  rw [hz,pair_move μ z]

end Point

namespace Point
variable (g : Point X Y Z V) (H : ℝ) (μ : Law X) (W : Matrix (X × U) X ℝ)

lemma pair_remainder (z : X → U × V → ℝ) :
    pair μ z (action W (g.remainder H)) =
      H^2 * pair μ z (action W (fun x => (g.J x)ᵀ *ᵥ g.h x)) -
        pair μ z (move (fun _ => penaltyMap g.T) (action W g.x)) -
        pair μ z (action W (fun _ => g.c)) := by
  have he : g.remainder H =
      H^2 • (fun x => (g.J x)ᵀ *ᵥ g.h x) -
      ((fun x => penaltyMap g.T *ᵥ g.x x) + (fun _ => g.c)) := rfl
  rw [he,action_sub,action_smul,action_add,action_linear W (penaltyMap g.T),
    pair_sub,pair_smul,pair_add,sub_add_eq_sub_sub]

end Point

namespace Point.Good
variable {K D H R A β : ℝ} {g : Point X Y Z V}
  {u : X → Y → ℝ} {y : X → Z → ℝ} (p : g.Good μ u y K D H R A β)
include p


lemma identity {ν : Law X} (hν : ν.AC μ)
    (W : Matrix (X × U) X ℝ) (hw : ∀ x i y, ν y = 0 → W (x,i) y = 0)
    (z : X → U × Z → ℝ) :
    H^2 * (pair ν z (action W y) - pair ν (move (g.old H) z) (action W u)) =
      H^2 * (pair ν (move (g.aux H) z) (defect W g.J g.h) -
        pair ν (move (g.old H) z) (productGap W g.Q g.F g.x)) -
      pair ν (move (g.aux H) z) (action W (g.remainder H)) -
      pair ν (move (g.aux H) z) (action W (fun _ => g.c)) -
      H^2 * pair ν z (action W (fun _ => g.d)) := by
  have hh : action W g.h =
      action W u - action W (fun x => polynomial g.Q g.F (g.x x)) := by
    rw [← action_sub]
    exact action_congr _ hw fun x hx => p.residual _ (hν _ hx)
  have hy : action W y =
      move (fun _ => g.T) (action W g.x) - action W (fun _ => g.d) := by
    rw [← action_linear,← action_sub]
    exact action_congr _ hw fun x hx => p.next _ (hν _ hx)
  have hn := g.pair_normal H ν z (action W g.x)
  rw [g.pair_remainder,hy,pair_sub,defect,pair_sub,pair_adjoint,← g.old_eq,
    hh,pair_sub ν (move (g.old H) z),productGap,pair_sub]
  change _ = H^2 * ((_ - _) - (_ - pair ν (move (g.old H) z)
    (move g.J (action W g.x)))) - _ - _ - _
  linarith only [hn]

end Point.Good

end LogRank.TangentOptimize
