module
public import LogRank.TangentQuantum.Filler
public import LogRank.TangentStates.Scalar
public import LogRank.TangentStates.Marginal

/-! Rare tests with a nonunit, linearly and quadratically concentrated first signal. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


omit [Fintype Z] in
lemma second_map (μ : Law X) (f : X → Y → ℝ) (A : Matrix Z Y ℝ) :
    second μ (fun x => A *ᵥ f x) = A * second μ f * Aᵀ := by
  simp only [second, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    projector, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

omit [Fintype Y] in
lemma second_scale (μ : Law X) (f : X → Y → ℝ) (c : ℝ) :
    second μ (fun x => c • f x) = c^2 • second μ f := by
  ext i j
  simp only [second, projector, vecMulVec_apply, Pi.smul_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact sum_congr rfl fun x _ => by ring

lemma signal_second (s : Signal μ Y) : s.ensemble.state.A = second μ s.v := by rfl

def price (m : ℕ) (D δ : ℝ) := (2*(m:ℝ)/δ)^(4*TangentStates.exponent D)

lemma trace_compress (T : Matrix Y E ℝ) (A : Mat Y) (B : Mat E) :
    ((Tᵀ * A * T) * B).trace = (A * (T * B * Tᵀ)).trace := by
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm Tᵀ]
  simp only [Matrix.mul_assoc]

lemma decode_second [DecidableEq S] (s : Signal μ S) {f : X → Y → ℝ} (h : Bdd μ f 1) :
    let T := (push (some : Y → Option Y))ᵀ ⊗ₖ (1 : Mat S)
    T * ((complete h).independent s).ensemble.state.A * Tᵀ =
      (1/2 : ℝ)^2 • (second μ f ⊗ₖ second μ s.v) := by
  intro T
  unfold T
  rw [TangentStates.reference_eq, signal_second, signal_second, kron_trans, transpose_one,
    ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, ← second_map]
  simp only [complete_decode, second_scale, smul_kronecker]

lemma nonunit_rare [DecidableEq Y] [DecidableEq S] (s : Signal μ S)
    {f : X → Y → ℝ} (h : Bdd μ f 1) {D k δ : ℝ} {m : ℕ}
    (hin : TangentStates.Input (complete h) s D k m) (hd : 0 < δ) (hdl : δ ≤ 1)
    {J : Mat (Y × S)} (hj : Contractive J)
    (ht : (J * (second μ f ⊗ₖ second μ s.v)).trace ≤ 1 / price m D δ) :
    μ.E (fun x => PowersEntropy.quad J (prodVec (f x) (s.v x))) ≤ 4 * δ := by
  let T := (push (some : Y → Option Y))ᵀ ⊗ₖ (1 : Mat S)
  have hT : Op T 1 := by
    simpa only [one_mul, T] using (Op.push (Option.some_injective Y)).transpose.kron (Op.one S)
  have htest := compress_effect hj hT.small
  have h0 := hin.rare hd hdl htest
  have hdd : T * ((complete h).independent s).ensemble.state.A * Tᵀ =
      (1/2 : ℝ)^2 • (second μ f ⊗ₖ second μ s.v) := decode_second s h
  rw [trace_compress, hdd, Matrix.mul_smul, trace_smul, smul_eq_mul] at h0
  have hp : 0 ≤ price m D δ := by unfold price; positivity
  have hh := h0 (show (1/2:ℝ)^2 * (J * (second μ f ⊗ₖ second μ s.v)).trace ≤
    1 / price m D δ by linarith only [ht,show 0 ≤ 1 / price m D δ by positivity])
  rw [← Ensemble.mean_test] at hh
  have he (x : X) :
      ((complete h).prod s).ensemble.test (Tᵀ * J * T) x =
      (1/2:ℝ)^2 * PowersEntropy.quad J (prodVec (f x) (s.v x)) := by
    change PowersEntropy.quad _ (prodVec ((complete h).v x) (s.v x)) = _
    unfold T
    rw [quad_compress, kron_prodVec, one_mulVec, complete_decode]
    rw [show prodVec ((1/2 : ℝ) • f x) (s.v x) =
        (1/2 : ℝ) • prodVec (f x) (s.v x) from by ext; simp [prodVec,mul_assoc]]
    exact quad_scale _ _ _
  change μ.E (fun x => ((complete h).prod s).ensemble.test (Tᵀ * J * T) x) ≤ _ at hh
  simp only [he, Law.E_mul_left] at hh
  linarith

end LogRank.TangentQuantum
