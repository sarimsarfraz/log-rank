module
public import LogRank.ScaleModel.GapBinary
public import LogRank.ScaleModel.GapChannel

/-! All paired output words obey the comparison estimate with an unprojected residual. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleAffine ScaleTransfer ScaleCuts
variable {X Z U I J : Type} [Fintype X] [Fintype Z] [Fintype U]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {μ ν : Law X} {b : ReplaceData} {T : Tape X Z b.p} {C : Chart X Z b.p}
  {D : Scenario T C} {G R τ δ κ ε : ℝ}

lemma ReplaceData.Checks.light_cost (q : b.Checks G R τ δ κ ε) :
    ((1+(b.m:ℝ))*(b.B₁^b.m*b.inputCap))*√b.ω ≤ τ := by
  have hp := ((PowerLimit.one q.twoX).add q.mX).mul ((q.B1X.pow b.m).mul q.inputX)
  exact (mul_le_mul_of_nonneg_right
    ((q.X_le_G hp (by omega)).trans (le_self_pow₀ q.G1 (by decide : (4:ℕ) ≠ 0)))
    (sqrt_nonneg _)).trans (q.fit.trans q.hδ')

namespace Scenario.Prepared

variable (h : D.Prepared μ G) (q : b.Checks G R τ δ κ ε)
  {z : X → C.H → ℝ} {a : X → U → ℝ} {L : Matrix (J → Z) (U × C.H) ℝ}
  (hi : D.Pencil μ G a L) (hm : Fintype.card J ≤ b.m)
  (hz : D.Light μ G z)

include h q hi hm hz

lemma gap_primitive {f : J → TwinField X Z} (hf : ∀ j, D.Primitive μ G (f j)) :
    |jointGap μ (fun x => slice L (a x)) D.r f| ≤ 2*τ := by
  unfold Primitive at hf
  choose A u g w ho using hf
  have hs := h.bundle_bound q ho hi hm hz
  rw [← gap_channel ho] at hs
  have he := (gap_error (sample_component ho) hi.cap hm q.B1 hz.loss
    q.inputX.nn (sqrt_nonneg _)).trans q.light_cost
  have he' : |jointGap μ (fun x => slice L (a x)) D.r f -
      jointGap μ (fun x => slice L (a x)) z f| ≤ τ := by
    rw [gap_sub]
    exact he
  rw [abs_le] at hs he' ⊢
  constructor <;> linarith only [hs,he']

lemma gap_twin {g : J → Role T.Labels C.H} (hg : ∀ j, (g j).valid) :
    |jointGap μ (fun x => slice L (a x)) D.r (D.twin ∘ g)| ≤ (1+2*b.B₀)^b.m*(2*τ) := by
  have hb := q.hB₀
  have ht := q.hτ
  exact gap_binary (by positivity) (by positivity) (fun _ hf => h.gap_primitive q hi hm hz hf)
    (fun j => h.twin_binary q (hg j)) hm

end Scenario.Prepared
end LogRank.ScaleModel
