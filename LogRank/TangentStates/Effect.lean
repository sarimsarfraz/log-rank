module
public import LogRank.TangentStates.Upper

/-! From a likelihood tail back to an arbitrary effect. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R Z : State ι} {t : ℝ}

def coord (R Z : State ι) (A : Mat ι) := R.Uᵀ * A * Z.U

lemma trace_mix (R Z : State ι) (A B : Mat ι) :
    (A * Bᵀ * R.A).trace = ∑ i, ∑ j, R.eigen i * coord R Z A i j * coord R Z B i j := by
  let e := frame R.psd.isHermitian
  have h : e.op R.eigen = R.A := R.spectral
  rw [← h,e.trace_op]
  apply sum_congr rfl
  intro i _
  change R.eigen i * quad (A * Bᵀ) (R.U.col i) = _
  have hm : R.Uᵀ * (A*Bᵀ) * R.U = coord R Z A * (coord R Z B)ᵀ := by
    unfold coord
    rw [transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc (R.Uᵀ*A),
      ← Matrix.mul_assoc Z.U,Z.U_right,one_mul]
    simp only [Matrix.mul_assoc]
  rw [← gram_entry,hm,Matrix.mul_apply,mul_sum]
  exact sum_congr rfl fun j _ => by rw [transpose_apply,mul_assoc]

lemma mixed_linear (R Z : State ι) (J : Mat ι) :
    (J * R.A).trace = ∑ i, ∑ j, R.eigen i * coord R Z J i j * overlap R Z i j := by
  simpa only [transpose_one,coord,Matrix.mul_one,overlap] using trace_mix R Z J 1

lemma mixed_square (R Z : State ι) (J : Mat ι) :
    (J * Jᵀ * R.A).trace = ∑ i, ∑ j, R.eigen i * (coord R Z J i j)^2 := by
  rw [trace_mix R Z J J]
  simp only [sq,mul_assoc]

lemma mixed_flip (R Z : State ι) (J : Mat ι) :
    (Jᵀ * J * Z.A).trace = ∑ i, ∑ j, Z.eigen j * (coord R Z J i j)^2 := by
  have he : coord Z R Jᵀ = (coord R Z J)ᵀ := by
    rw [coord,coord,transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc]
  have h := mixed_square Z R Jᵀ
  rw [transpose_transpose,he,sum_comm] at h
  exact h

lemma mix_term {u v L ε : ℝ} (x y : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hl : 0 ≤ L) (he : 0 < ε) :
    2 * (u*x*y) ≤ u*x^2 + (if L*v < u then u*y^2 else 0) +
      ε*(u*y^2) + L/ε*(v*x^2) := by
  split
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    nlinarith only [mul_nonneg hu (sq_nonneg (x-y))]
  · next h =>
    apply le_of_mul_le_mul_left _ he
    rw [mul_add,← mul_assoc ε (L/ε),mul_div_cancel₀ _ he.ne']
    nlinarith only [mul_nonneg hu (sq_nonneg (x-ε*y)),
      mul_le_mul_of_nonneg_right (not_lt.mp h) (sq_nonneg x),
      mul_nonneg he.le (mul_nonneg hu (sq_nonneg x))]

theorem effect_tail (R Z : State ι) {J : Mat ι} (h : Contractive J)
    {L ε : ℝ} (hl : 0 ≤ L) (he : 0 < ε) :
    (J * R.A).trace ≤ tail R Z L + ε + L/ε * (J * Z.A).trace := by
  have hh : 2 * (J * R.A).trace ≤ (J * Jᵀ * R.A).trace + tail R Z L +
      ε * (spectralLaw R Z).E (fun _ => 1) + L/ε * (Jᵀ * J * Z.A).trace := by
    rw [mixed_linear R Z,mixed_square R Z,mixed_flip R Z,tail,Law.E,Fintype.sum_prod_type]
    simp only [mul_one,spectral_mass,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mix_term _ _ (R.eigen_nonneg i) (Z.eigen_nonneg j) hl he
  rw [Law.E_const,mul_one,symm_of_psd h.1] at hh
  have hr := (effect_sq h).pair R.psd
  have hz := (effect_sq h).pair Z.psd
  rw [symm_of_psd h.1] at hr hz
  linarith only [hh,hr,mul_le_mul_of_nonneg_left hz (div_nonneg hl he.le)]

end LogRank.TangentStates
