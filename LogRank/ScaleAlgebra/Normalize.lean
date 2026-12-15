module

public import LogRank.ScaleAlgebra.Tests

/-!
# The normalized test and its nuclear-norm cost
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {P : Mat I} {Q : Mat J} {F G : Matrix I J ℝ}

lemma act_inverse (hp : P.PosDef) (hq : Q.PosDef) (F : Matrix I J ℝ) :
    act P Q (act P⁻¹ Q⁻¹ F) = F := by
  rw [act_comp,right_inv hp,right_inv hq,act_one]

lemma act_ne_zero (hp : P.PosDef) (hq : Q.PosDef) (h : F ≠ 0) : act P Q F ≠ 0 := by
  intro he
  have ht := congrArg (act P⁻¹ Q⁻¹) he
  rw [act_comp,left_inv hp,left_inv hq,act_one] at ht
  exact h (ht.trans (by simp [act]))

lemma energy_as_norm (hp : P.PosSemidef) (hq : Q.PosSemidef) (F : Matrix I J ℝ) :
    energy F P Q = fnorm (act (root hp) (root hq) F)^2 := by
  rw [fnorm_sq,act_norm,root_gram,root_gram]

lemma energy_pos (hp : P.PosDef) (hq : Q.PosDef) (h : F ≠ 0) : 0 < energy F P Q := by
  rw [energy_as_norm hp.posSemidef hq.posSemidef]
  exact pow_pos (fnorm_pos.mpr (act_ne_zero (root_pd hp) (root_pd hq) h)) _

/-- Normalization of the test built from the two full weights. -/
def scale (P : Mat I) (Q : Mat J) (F : Matrix I J ℝ) : ℝ :=
  √(ip F (act P⁻¹ Q⁻¹ F))

def witness (P : Mat I) (Q : Mat J) (F : Matrix I J ℝ) : Matrix I J ℝ :=
  (scale P Q F)⁻¹ • act P⁻¹ Q⁻¹ F

lemma inverse_pair (hp : P.PosDef) (hq : Q.PosDef) (F : Matrix I J ℝ) :
    ip F (act P⁻¹ Q⁻¹ F) = energy (act P⁻¹ Q⁻¹ F) P Q := by
  rw [energy,act_inverse hp hq,ip_comm]

lemma inverse_pos (hp : P.PosDef) (hq : Q.PosDef) (h : F ≠ 0) :
    0 < ip F (act P⁻¹ Q⁻¹ F) := by
  rw [inverse_pair hp hq]
  apply energy_pos hp hq
  intro hz
  apply h
  rw [← act_inverse hp hq F,hz]
  simp [act]

lemma scale_pos (hp : P.PosDef) (hq : Q.PosDef) (h : F ≠ 0) : 0 < scale P Q F :=
  sqrt_pos.mpr (inverse_pos hp hq h)

lemma witness_norm (hp : P.PosDef) (hq : Q.PosDef) (h : F ≠ 0) :
    energy (witness P Q F) P Q = 1 := by
  have ht : scale P Q F ^ 2 = ip F (act P⁻¹ Q⁻¹ F) := sq_sqrt (inverse_pos hp hq h).le
  have hs := scale_pos hp hq h
  rw [witness,energy,act_scale,act_inverse hp hq,ip_smul,ip_smul_right,
    ip_comm,← ht]
  field_simp

lemma witness_recover (hp : P.PosDef) (hq : Q.PosDef) (h : F ≠ 0) :
    F = scale P Q F • act P Q (witness P Q F) := by
  rw [witness,act_scale,act_inverse hp hq,smul_smul,
    mul_inv_cancel₀ (scale_pos hp hq h).ne',one_smul]

lemma weighted_pair (hp : P.PosSemidef) (hq : Q.PosSemidef) (G Y : Matrix I J ℝ) :
    ip (act P Q G) Y ^ 2 ≤ energy G P Q * energy Y P Q := by
  have hh := pow_le_pow_left₀ (abs_nonneg _)
    (ip_bound (act (root hp) (root hq) G) (act (root hp) (root hq) Y)) 2
  rw [sq_abs,act_pair,root_gram,root_gram,mul_pow,
    ← energy_as_norm hp hq,← energy_as_norm hp hq] at hh
  rw [act_adjoint,symm_of_psd hp,symm_of_psd hq]
  exact hh

omit [DecidableEq I] [DecidableEq J] in
lemma small_energy {Y : Matrix I J ℝ} (hy : Small Y) (P : Mat I) (Q : Mat J) :
    energy Y P Q ≤ fnorm P * fnorm Q := by
  rw [energy_flip]
  refine ((le_abs_self _).trans (ip_bound P (act Y Y Q))).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((fnorm_small_right hy.transpose _).trans (fnorm_small_left hy _)) (fnorm_nn _)

/-- Schatten Hölder for this factorization, by ordinary Cauchy-Schwarz
after applying the two square roots. -/
theorem nuclear_weighted (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (hg : energy G P Q = 1) (z : ℝ) :
    nuclear (z • act P Q G)^2 ≤ z^2 * (fnorm P * fnorm Q) := by
  obtain ⟨Y,hy,he⟩ := ScaleNuclear.polar (z • act P Q G)
  rw [← he,ip_smul,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hh := weighted_pair hp hq G Y
  rw [hg,one_mul] at hh
  exact hh.trans (small_energy hy _ _)

variable {A B W V : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]

lemma witness_symmetry {F : Matrix (A → W) (B → V) ℝ} (hf : BiSymmetric F)
    {X : Mat (A → W)} {Y : Mat (B → V)} (hx : Invariant X) (hy : Invariant Y) :
    BiSymmetric (witness X Y F) := (hf.action hx.inv hy.inv).scale _

end LogRank.ScaleAlgebra
