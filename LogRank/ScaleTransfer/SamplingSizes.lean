module

public import LogRank.ScaleTransfer.Scores
public import LogRank.ScaleTransfer.Counts

/-! Explicit powers for the common-word and sampling precision estimates. -/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H G I : Type} [Fintype H] [Fintype G] [Fintype I] {Y : Gauge G}
  {M t : ℕ} {T : ℝ}

lemma step_params (h : 100 ≤ T) : StepFit T (1/T^32) (1/T^16) := by
  have hp : 0 < T := by linarith
  have hu : 1 ≤ T := by linarith
  refine ⟨h,by positivity,(div_le_one (by positivity)).mpr (one_le_pow₀ hu),
    by positivity,?_,?_⟩
  · rw [div_mul_eq_mul_div,one_mul,div_le_one (by positivity)]
    exact pow_le_pow_right₀ hu (by decide)
  field_simp
  exact (by linarith only [h] : 4 ≤ T).trans (le_self_pow₀ hu (by decide))

lemma score_params (h : 100 ≤ (M:ℝ)) :
    ScoreFit M (1/(M:ℝ)^32) (1/(M:ℝ)^16) (1/(M:ℝ)^6) (1/M) (M^50) := by
  have hp : 0 < (M:ℝ) := by linarith
  have hu : 1 ≤ (M:ℝ) := by linarith
  refine ⟨step_params h,?_,by positivity,?_,?_⟩
  · push_cast
    field_simp
    nlinarith only [h]
  · field_simp
    exact (by linarith only [h] : (20:ℝ) ≤ M).trans (le_self_pow₀ hu (by decide))
  have he : 1/(M:ℝ)^16 ≤ (1/(M:ℝ)^6)*M := by
    field_simp
    exact one_le_pow₀ hu
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl _) he) (by positivity : 0 ≤ 2*(M:ℝ))).trans ?_
  field_simp
  nlinarith only [h,le_self_pow₀ hu (by decide : 3 ≠ 0)]

lemma score_space_size (h : 100 ≤ (M:ℝ))
    (hH : logCard H ≤ M) (hG : logCard G ≤ M) (ht : (t:ℝ) ≤ M) :
    logCard (ScoreSpace H G t) ≤ (M:ℝ)^64 := by
  have h₂ : 2 ≤ (M:ℝ) := by linarith
  have hx := Fits.small h₂ (logCard_nn H) hH
  have hy := Fits.small h₂ (logCard_nn G) hG
  have hu := Fits.small h₂ (Nat.cast_nonneg (α := ℝ) t) ht
  exact ((hu.finType.prodType hy).sumType (hx.prodType hy)).upper (by decide)

omit [Fintype G] in
lemma score_index_size (h : 100 ≤ (M:ℝ))
    (hI : logCard I ≤ M) (hY : logCard Y.J ≤ M) (ht : (t:ℝ) ≤ M) :
    logCard (ScoreIndex Y I t (M^50)) ≤ (M:ℝ)^64 := by
  have h₂ : 2 ≤ (M:ℝ) := by linarith
  have h₄ : 4 ≤ (M:ℝ) := by linarith
  have hx := Fits.small h₂ (logCard_nn I) hI
  have hy := Fits.small h₂ (logCard_nn Y.J) hY
  have hu := Fits.small h₂ (Nat.cast_nonneg (α := ℝ) t) ht
  have hn : Fits (M:ℝ) ((M^50:ℕ):ℝ) 50 := by
    rw [Nat.cast_pow]
    exact (Fits.self h₂).pow 50
  have hs := hu.finFun (Fits.boolean h₄) h₄
  have hw := hn.finFun hy.optType.optType.optType h₄
  exact (hs.prodType (hw.prodType (hy.optType.sumType hx))).upper (by decide)

lemma quad_unscale {A : Mat H} {x y : H → ℝ} (h : 0 < T)
    (hh : |quad ((T^4)⁻¹ • A) ((T^2)⁻¹ • x) - quad ((T^4)⁻¹ • A) ((T^2)⁻¹ • y)| ≤
      1/T^24) : |quad A x - quad A y| ≤ 1/T^16 := by
  rw [quad_scale,quad_scale,quad_smul,quad_smul,← mul_sub,← mul_sub,abs_mul,abs_mul,
    abs_of_pos (by positivity),abs_of_pos (by positivity),inv_pow,
    inv_mul_le_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity)] at hh
  exact hh.trans_eq (by field_simp)

end LogRank.ScaleTransfer.Coord
