module
public import LogRank.TangentArity.Grouping
public import LogRank.TangentChoice.Main

/-! Recovering the original scalar tests from the first tensor power. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker ComplexConjugate
open PowersBlocks PowersBlocks.Second ScaleTransfer.Coord ScaleCuts

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
    {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ}

variable {K e : ℝ}

lemma scalar_rebase {V : Type} [Fintype V] {v : X → V → ℝ} (h : Scalar μ K e v) :
    Scalar μ (K^e) 1 v := by
  simpa only [Scalar,Tails,Real.rpow_one] using h

omit [DecidableEq I] in
lemma first_copy (h : Scalar μ K e (u.copies 1).v) : Scalar μ K e u.v := by
  let f : I → Fin 1 → I := fun i _ => i
  have hi : Function.Injective f := fun _ _ h => congrFun h 0
  have hv (x : X) : (push f)ᵀ *ᵥ (u.copies 1).v x = u.v x := by
    ext i
    rw [push_tr_apply]
    change ∏ _ : Fin 1, u.v x i = _
    simp
  intro B hb
  have ho := Op.push hi
  have ht := h _ ((ho.on_left (Op.of_small hb)).on_right ho.transpose).small
  have he (x : X) :
      quad (push f * B * (push f)ᵀ) ((u.copies 1).v x) = quad B (u.v x) := by
    rw [quad,← mulVec_mulVec,hv,← mulVec_mulVec,mv_dot,hv]
    rfl
  simpa only [he] using ht

lemma Size.scope {r : ℝ} (h : Size I r (K^e) S) (hc : Scalar μ K e u.v) :
    Scope u r (K^e) S :=
  ⟨h.dimension,h.large,h.scale,h.logdim,h.bound,h.control,cap hc⟩
end LogRank.TangentArity.Cut
