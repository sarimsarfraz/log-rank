module
public import LogRank.ScaleWeight.Energy

/-! Transferring a mean square under an additional change of law. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleWeight
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleAlgebra ScaleTransfer ScaleSigns ScaleSlice
open SongZhang.Bridge

variable {X I J V U W Z : Type} [Fintype X] [Fintype I] [Fintype J]
  [Fintype V] [Fintype U] [Fintype W] [Fintype Z]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → W → ℝ} {z : X → Z → ℝ}
  {C : Matrix (W × Z) (V × U) ℝ} {M : Matrix I J ℝ}
  {a K D B R c b p T κ σ : ℝ} {n L : ℕ}

/-- Numerical hypotheses shared by all cuts of one tensor. -/
structure Budget (K a b B D R T : ℝ) (L : ℕ) : Prop where
  room : ScaleCuts.Room K a B
  a_small : 2*a ≤ 1
  rate : 36*a ≤ b
  one : 1 ≤ D
  dim : D ≤ B
  size : 4 ≤ R
  log_le : log R ≤ B
  lower : 1 ≤ T
  upper : T ≤ K^(a/64)
  margin : (2 + log (2+2) + log (2*D) + 1/a)^L ≤ log K

namespace Budget
variable (h : Budget K a b B D R T L)

include h in
lemma mean_error : 2 * K^(-(b/2)/3) * R^2 ≤ 1 := by
  have hk : 0 < K := by linarith [h.room.two]
  have ha := h.room.pos
  have hr : 0 < R := by linarith [h.size]
  have hx := small_ratio h.room hr h.log_le
  have h₂ : 2 ≤ K^(a/64) := by
    linarith only [h.room.four,h.room.ge (le_refl _)]
  rw [show -(b/2)/3 = -(b/6) by ring,rpow_neg hk.le,mul_right_comm,← div_eq_mul_inv,
    div_le_one (by positivity)]
  calc
    _ ≤ K^(a/64) * (K^(a/64))^2 := by gcongr
    _ = (K^(a/64))^3 := by ring
    _ ≤ _ := by
      rw [← rpow_mul_natCast hk.le]
      exact rpow_le_rpow_of_exponent_le (by linarith [h.room.two])
        (by push_cast; linarith [h.rate])

include h in
lemma stable_square {A : Matrix W V ℝ} (hv : Bdd μ v 1)
    (hs : Scalar μ K b v) (hg : Change μ ν (K^(b/2))) (ha : Op A R) :
    ν.E (fun x => vnorm (A *ᵥ v x)^2) ≤ μ.E (fun x => vnorm (A *ᵥ v x)^2) + 1 := by
  have hb := h.rate
  have hp := h.room.pos
  have hd : 0 < b/2 := by linarith
  have hl : 192/(b/2) ≤ log K :=
    (div_le_div_of_nonneg_left (by norm_num) hp (show a ≤ b/2 by linarith)).trans
      (log_margin h.room)
  obtain ⟨P,hP,rfl⟩ := op_unit ha
  let f := fun x => vnorm (P *ᵥ v x)^2
  have ht : Tails μ K b f := by
    have hh := hs (Pᵀ*P) ((hP.transpose.on_left hP).small)
    simpa only [f,vnorm_sq,quad_gram] using hh
  have hf (x) (hx : 0 < μ x) : |f x| ≤ 4 := by
    rw [show f x = _ from rfl,abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (vnorm_nn _) (hP.eval (hv x hx)) 2).trans (by norm_num)
  have hh := ht.stable hf h.room.two hd (by linarith) hl
    (show Change μ ν (K^(b-b/2)) by rwa [show b-b/2 = b/2 by ring])
  have hr := mul_le_mul_of_nonneg_right (abs_le.mp hh).2 (sq_nonneg R)
  simp only [smul_mulVec,vnorm_scale,mul_pow,sq_abs,Law.E_mul_left]
  change R^2 * ν.E f ≤ R^2 * μ.E f + 1
  linarith only [h.mean_error,hr]

end Budget

end LogRank.ScaleWeight
