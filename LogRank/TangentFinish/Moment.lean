module
public import LogRank.TangentFinish.Fine
public import LogRank.TangentFinish.Tail

/-! Full right-edge moment under the grouping estimate. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker ComplexConjugate
open PowersBlocks PowersBlocks.Second ScaleTransfer.Coord ScaleCuts

set_option maxHeartbeats 800000 in
theorem right_of_grouping (h : Grouping) : RightBound := by
  intro X I _ _ _ μ u m n p A m₀ L Lr S k q C D Z g hn hi hc G hg hp
  obtain ⟨P,hP,hproj⟩ := projection u m n
  refine ⟨P,hP,?_⟩
  intro z hz
  let v (w : Bool → X) := inserted u m D S p G z (w true) (w false)
  change (μ.samples Bool).E (fun w => cnorm (opC P (pw n (v w)))^2) ≤ _
  have he := g.typical_tests h hn hi hc hg hz hp
  have h₁ : 1 ≤ 1024 * strength S Z :=
    one_le_mul_of_one_le_of_one_le (by norm_num) g.strong_one
  refine le_trans ?_ (transport_moment g.room h₁ g.strong_cost g.short g.count_pos)
  apply he.expected (sq_nonneg _) (sq_nonneg _)
  · intro w hw
    have hx := Law.tensor_pos (fun _ => μ) hw true
    have hy := Law.tensor_pos (fun _ => μ) hw false
    exact pow_le_pow_left₀ (cnorm_nn _) ((hproj _).1.trans
      (pow_le_pow_left₀ (cnorm_nn _) (g.rough hx hy hz hg) _)) _
  · intro w _ hw
    rw [(hproj _).2]
    exact pow_le_pow_left₀ (cnorm_nn _) (g.fine (w:=v w) hw) _
end LogRank.TangentArity.Cut
