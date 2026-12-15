module
public import LogRank.ScaleCuts.Iterate

/-! Converting trace tests into an order bound with a positive error term. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleAlgebra
open ScaleModel (Op)

variable {X I : Type} [Fintype X] [Fintype I] {U : I → Type} [∀ i, Fintype (U i)]
  {μ : Law X} {u : X → ∀ i, U i → ℝ} {A : Mat (∀ i, U i)}
  {C D K a M ε δ : ℝ} {L : ℕ}

lemma positive_part {W : Type} [Fintype W] {B : Mat W} (hb : B.IsHermitian)
    (ht : ∀ T : Mat W, Small T → (Tᵀ*T*B).trace ≤ δ) :
    ∃ Δ : Mat W, Δ.PosSemidef ∧ Δ.trace ≤ δ ∧ Dom B Δ := by
  let e := frame hb
  let f := hb.eigenvalues
  let g := fun i => if 0 ≤ f i then (1:ℝ) else 0
  let T := e.op g
  have he : e.op f = B := spectral hb
  have ht₁ : Tᵀ = T := e.op_symm _
  have ht₂ : T * T = T := by
    rw [show T = e.op g from rfl,e.op_mul]
    exact congrArg _ (funext fun i => by dsimp only [g]; split <;> norm_num)
  have h : Tᵀ*T*B = e.op (fun i => g i * f i) := by
    rw [ht₁,ht₂,← he]
    exact e.op_mul _ _
  refine ⟨_,?_,ht T (small_of_projection ht₁ ht₂),?_⟩
  · rw [h]
    apply e.op_psd
    intro i
    dsimp only [g]
    split <;> simp [*]
  · rw [h,← he]
    apply e.op_dom
    intro i
    dsimp only [g]
    split
    · simp
    rw [zero_mul]
    linarith

lemma order_of_trace {W : Type} [Fintype W] {B D : Mat W} (hb : B.PosSemidef)
    (hd : D.PosSemidef) (hm : 0 ≤ M)
    (ht : ∀ T : Mat W, Small T →
      (Tᵀ*T*B).trace ≤ M * (Tᵀ*T*D).trace + δ) :
    ∃ Δ : Mat W, Δ.PosSemidef ∧ Δ.trace ≤ δ ∧ Dom B (M • D + Δ) := by
  have hh := hb.isHermitian.sub (hd.smul hm).isHermitian
  have hs (T : Mat W) (hT : Small T) : (Tᵀ*T*(B-M • D)).trace ≤ δ := by
    rw [Matrix.mul_sub,trace_sub,Matrix.mul_smul,trace_smul,smul_eq_mul]
    linarith only [ht T hT]
  obtain ⟨Δ,hΔ,he,hg⟩ := positive_part hh hs
  refine ⟨Δ,hΔ,he,fun v => ?_⟩
  have hv := hg v
  rw [quad_sub] at hv
  rw [quad_plus]
  linarith only [hv]

lemma loss_sq (q : ℕ) (hM : 1 ≤ M) (ε : ℝ) :
    (M^2)^q * (q * (ε / loss q M)^2) ≤ ε^2 := by
  have hm : 0 < M := by linarith
  have he : (M^2)^q * (q * (ε / loss q M)^2) =
      q * ε^2 / ((2*((q:ℝ)+1)*M)^2) := by
    rw [loss,pow_succ M q,← pow_mul,mul_comm 2 q,pow_mul]
    field_simp
  rw [he,div_le_iff₀ (by positivity),mul_comm (q:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h := le_mul_of_one_le_right (by positivity : 0 ≤ 2*(q+1:ℝ)) hM
  nlinarith [Nat.cast_nonneg (α := ℝ) q]

end LogRank.ScaleCuts
