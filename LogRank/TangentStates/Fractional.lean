module
public import LogRank.TangentStates.Second

/-! A fractional spectral moment written as a trace, without commutativity. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R Z : State ι} {t : ℝ}

/-- The spectral power, using zero on the kernel for nonzero exponents. -/
def spectralPow (R : State ι) (s : ℝ) : Mat ι :=
  (frame R.psd.isHermitian).op (fun i => R.eigen i ^ s)

lemma spectral_quad (R Z : State ι) (s : ℝ) (i : ι) :
    quad (spectralPow Z s) (R.U.col i) =
      ∑ j, (overlap R Z i j)^2 * Z.eigen j ^ s := by
  have hp : Z.Uᵀ * R.U = (R.Uᵀ * Z.U)ᵀ := by rw [transpose_mul,transpose_transpose]
  change quad (Z.U * diagonal (fun j => Z.eigen j ^ s) * Z.Uᵀ) (R.U.col i) = _
  rw [← gram_entry,Matrix.mul_assoc R.Uᵀ,Matrix.mul_assoc _ Z.Uᵀ,hp,
    ← Matrix.mul_assoc R.Uᵀ,← Matrix.mul_assoc R.Uᵀ,Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal,transpose_apply,overlap]
  ring

theorem fractional_trace (h : R.AC Z) {s : ℝ} (hs : 0 ≤ s) :
    (spectralPow R (1+s) * spectralPow Z (-s)).trace =
      (spectralLaw R Z).E (fun p => exp (score R Z p * s)) := by
  unfold spectralPow
  rw [trace_mul_comm,(frame R.psd.isHermitian).trace_op,Law.E,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  change _ * quad (spectralPow Z (-s)) (R.U.col i) = _
  rw [spectral_quad,mul_sum,rpow_add_of_nonneg (R.eigen_nonneg _) zero_le_one hs,rpow_one]
  refine sum_congr rfl fun j _ => ?_
  rw [show R.eigen i * R.eigen i ^ s * ((overlap R Z i j)^2 * Z.eigen j ^ (-s)) =
      spectralLaw R Z (i,j) * (R.eigen i ^ s * Z.eigen j ^ (-s)) by rw [spectral_mass]; ring]
  by_cases hp : spectralLaw R Z (i,j) = 0
  · simp [hp]
  obtain ⟨hx,hy⟩ := DPI.weight_pos h hp
  rw [rpow_def_of_pos hx,rpow_def_of_pos hy,← exp_add,score]
  congr 2
  ring

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}
 {a : Signal μ ι} {b : Signal μ κ} {D k : ℝ} {m : ℕ}

theorem Input.trace_bound (h : Input a b D k m) :
    let s := (exponent D)⁻¹
    (spectralPow (a.prod b).ensemble.state (1+s) *
      spectralPow (a.independent b).ensemble.state (-s)).trace ≤ 2*(2*(m:ℝ))^2 := by
  intro s
  have hs : 0 ≤ s := inv_nonneg.mpr (by linarith [exponent_big h.dim])
  rw [fractional_trace (a.ac b) hs]
  simpa only [div_eq_mul_inv] using h.fractional

end LogRank.TangentStates
