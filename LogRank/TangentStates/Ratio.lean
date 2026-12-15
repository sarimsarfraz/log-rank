module
public import LogRank.TangentStates.Main

/-! The classical law obtained by comparing the two spectral decompositions. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R Z : State ι} {t : ℝ}

def spectralLaw (R Z : State ι) : Law (ι × ι) where
  mass p := DPI.weight R Z p.1 p.2
  nn _ := DPI.weight_nn _ _ _ _
  total := by rw [Fintype.sum_prod_type]; exact DPI.weight_sum R Z

def score (R Z : State ι) (p : ι × ι) : ℝ := log (R.eigen p.1) - log (Z.eigen p.2)

lemma spectral_mass (i j : ι) :
    spectralLaw R Z (i,j) = R.eigen i * (overlap R Z i j)^2 := by
  change DPI.weight R Z i j = _
  rw [DPI.weight,DPI.overlap,overlap,← transpose_apply (Z.Uᵀ * R.U) i j,
    transpose_mul,transpose_transpose]

lemma score_mean (R Z : State ι) : (spectralLaw R Z).E (score R Z) = R.rel Z := by
  unfold score
  rw [Law.E_sub,State.rel_eq,← DPI.weighted_log_left R Z,← DPI.weighted_log_right]
  simp only [Law.E,Fintype.sum_prod_type,spectralLaw]

lemma score_exp (h : R.AC Z) (p : ι × ι) (hp : spectralLaw R Z p ≠ 0) :
    exp (score R Z p) = R.eigen p.1 / Z.eigen p.2 := by
  obtain ⟨hx,hy⟩ := DPI.weight_pos h hp
  rw [score,exp_sub,exp_log hx,exp_log hy]

lemma score_tail (h : R.AC Z) (t : ℝ) :
    (spectralLaw R Z).prob (fun p => t < score R Z p) = tail R Z (exp t) := by
  rw [Law.prob,Fintype.sum_prod_type,tail]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← spectral_mass]
  by_cases hp : spectralLaw R Z (i,j) = 0
  · simp [hp]
  obtain ⟨_,hy⟩ := DPI.weight_pos h hp
  rw [← exp_lt_exp,score_exp h _ hp,lt_div_iff₀ hy]

lemma score_reverse (h : R.AC Z) :
    (spectralLaw R Z).E (fun p => exp (-score R Z p)) ≤ 1 := by
  rw [Law.E,Fintype.sum_prod_type,← DPI.weight_sum Z R,sum_comm]
  refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
  by_cases hp : spectralLaw R Z (i,j) = 0
  · rw [hp,zero_mul]
    exact DPI.weight_nn _ _ _ _
  obtain ⟨hx,_⟩ := DPI.weight_pos h hp
  rw [exp_neg,score_exp h _ hp,inv_div,spectral_mass,DPI.weight]
  change R.eigen i * (overlap R Z i j)^2 * (Z.eigen j / R.eigen i) ≤
    Z.eigen j * (overlap R Z i j)^2
  exact le_of_eq (by field_simp)

lemma exp_markov {X : Type} [Fintype X] (μ : Law X) (f : X → ℝ) (t : ℝ) :
    μ.prob (fun x => t < f x) * exp t ≤ μ.E (fun x => exp (f x)) := by
  rw [Law.prob,sum_mul,Law.E]
  refine sum_le_sum fun x _ => ?_
  split
  · next h => exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr h.le) (μ.nn x)
  · rw [zero_mul]
    exact mul_nonneg (μ.nn x) (exp_pos _).le

theorem negative_tail (h : R.AC Z) (t : ℝ) :
    (spectralLaw R Z).prob (fun p => score R Z p < -t) ≤ exp (-t) := by
  have hh := (exp_markov (spectralLaw R Z) (fun p => -score R Z p) t).trans (score_reverse h)
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  simpa only [lt_neg] using hh

lemma half_eq (h : R.AC Z) :
    (spectralLaw R Z).E (fun p => exp (score R Z p / 2)) = halfMoment R Z := by
  rw [Law.E,Fintype.sum_prod_type,halfMoment]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← spectral_mass]
  by_cases hp : spectralLaw R Z (i,j) = 0
  · simp [hp]
  have he : √(exp (score R Z (i,j))) = exp (score R Z (i,j) / 2) := by
    rw [sqrt_eq_iff_mul_self_eq (exp_pos _).le (exp_pos _).le,← exp_add]
    congr 1
    ring
  rw [← he,score_exp h _ hp]

end LogRank.TangentStates
