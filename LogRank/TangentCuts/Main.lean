module
public import LogRank.TangentCuts.Dimension
public import LogRank.TangentCuts.Gram

/-!
# One simultaneous choice of constants for every spectral cut
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open TangentStates (exponent rate)
open scoped Classical Matrix Kronecker ComplexOrder

theorem Frame.budget (a : Frame) {I : Type} [Fintype I] (hi : (Fintype.card I:ℝ) = a.d) :
    CutBudget I a.m a.j a.S a.k a.q a.C a.P a.δ a.L a.Lr := by
  unfold CutBudget
  dsimp only
  rw [hi]
  intro W _ hw
  exact ⟨a.b,a.c,a.t,a.rows,a.X,a.D,a.D,a.X^10,1/a.X,a.X^10,a.w,
    a.many hi,a.coeff_cost,a.precision,a.b_nn,a.front,a.t_nn,a.bc.le,a.row_eq,
    a.low hi hw,a.one,a.pencil hi hw,a.multiplier_cost,a.full,a.gram hi⟩

theorem cut_budget : CutStatement := by
  intro I _ m j p L Lr S k C r F hm hm' hp hj hj' hC hC' hr hr' hp' hF hF' hS hk hk' hd hd' dim
  let a : Frame := ⟨m,j,p,L,Lr,S,k,C,r,F,Fintype.card I,hm,hm',hp,hj,hj',
    hC,hC',hr,hr',hp',hF,hF',hS,hk,hk',hd,hd',dim⟩
  rw [Nat.mul_comm 1000 p,pow_mul]
  exact a.budget (I := I) rfl

end LogRank.TangentArity.Cut

