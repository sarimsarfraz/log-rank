module
public import LogRank.TangentArity.Interpolate

/-! Converting spectral weights into a pure-state ensemble on complex tests. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity
open Real Finset ScaleTransfer ScaleTransfer.Coord
open Entropy PowersEntropy CubePower Matrix
open scoped Classical Matrix ComplexConjugate

variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J] [DecidableEq I]
  {μ : Law X}

def meanC (μ : Law X) (f : X → ℂ) : ℂ := ∑ x, (μ x:ℂ) * f x

lemma meanC_lift (μ : Law X) (f : X → ℝ) :
    meanC μ (fun x => (f x:ℂ)) = (μ.E f:ℂ) := by
  simp only [meanC,Law.E,Complex.ofReal_sum,Complex.ofReal_mul]

omit [DecidableEq I] in
lemma meanC_sum (μ : Law X) (v : X → I → ℂ) :
    meanC μ (fun x => ∑ i, v x i) = ∑ i, meanC μ (fun x => v x i) := by
  simp only [meanC,mul_sum]
  exact sum_comm

lemma meanC_congr {f g : X → ℂ} (h : ∀ x, 0 < μ x → f x = g x) :
    meanC μ f = meanC μ g := by
  refine sum_congr rfl fun x _ => ?_
  rcases (μ.nn x).eq_or_lt with h₀|h₀
  · simp [← h₀]
  rw [h x h₀]

omit [DecidableEq I] in
lemma meanC_quad (μ : Law X) (v : X → I → ℝ) (B : Matrix I I ℂ) :
    meanC μ (fun x => lift (v x) ⬝ᵥ (B *ᵥ lift (v x))) =
      ∑ i, ∑ j, B i j * (μ.E (fun x => v x i * v x j) : ℂ) := by
  simp only [dotProduct,mulVec,lift,Finset.mul_sum]
  rw [meanC_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [meanC_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [meanC,Law.E,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma spectral_entry (R : State I) (i j : I) :
    R.spectrum.E (fun k => R.U i k * R.U j k) = R.A i j := by
  conv_rhs => rw [← R.spectral, Matrix.mul_apply]
  simp only [Law.E,State.spectrum, Matrix.mul_diagonal,transpose_apply]
  exact sum_congr rfl fun _ _ => by ring

lemma spectral_quad (a : Signal μ I) (B : Matrix I I ℂ) :
    let R := a.ensemble.state
    meanC R.spectrum (fun i => lift (R.U.col i) ⬝ᵥ (B *ᵥ lift (R.U.col i))) =
      meanC μ (fun x => lift (a.v x) ⬝ᵥ (B *ᵥ lift (a.v x))) := by
  intro R
  rw [meanC_quad,meanC_quad]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg (B i j * ·)
    (congrArg Complex.ofReal ((spectral_entry R i j).trans (TangentStates.signal_entry a i j)))

omit [DecidableEq I] in
lemma complex_gram (B : Matrix J I ℂ) (v : I → ℝ) :
    lift v ⬝ᵥ ((Bᴴ * B) *ᵥ lift v) = ((cnorm (B *ᵥ lift v))^2 : ℝ) := by
  have he : star (lift v) = lift v := by ext i; simp [lift]
  rw [← cnorm_star_mul, star_mulVec,he,← dotProduct_mulVec,mulVec_mulVec]

lemma spectral_norm (a : Signal μ I) (B : Matrix J I ℂ) :
    let R := a.ensemble.state
    R.spectrum.E (fun i => cnorm (B *ᵥ lift (R.U.col i)) ^ 2) =
      μ.E (fun x => cnorm (B *ᵥ lift (a.v x)) ^ 2) := by
  have h := spectral_quad a (Bᴴ * B)
  dsimp only at h
  simp_rw [complex_gram,meanC_lift] at h
  exact Complex.ofReal_injective h

lemma spectral_fixed (a : Signal μ I) (B : Matrix I I ℂ)
    (h : ∀ x, 0 < μ x → B *ᵥ lift (a.v x) = lift (a.v x)) (i : I)
    (hi : a.ensemble.state.eigen i ≠ 0) :
    B *ᵥ lift (a.ensemble.state.U.col i) = lift (a.ensemble.state.U.col i) := by
  let R := a.ensemble.state
  have he := spectral_norm a (B-1)
  have hz : μ.E (fun x => cnorm ((B-1) *ᵥ lift (a.v x))^2) = 0 := by
    rw [← μ.E_const 0]
    exact μ.E_congr fun x hx => by rw [sub_mulVec,one_mulVec,h x hx,sub_self,cnorm_zero]; norm_num
  have hs := he.trans hz
  rw [Law.E,sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (R.spectrum.nn i) (sq_nonneg _))] at hs
  have h₁ := (mul_eq_zero.mp (hs i (mem_univ _))).resolve_left hi
  rw [sub_mulVec,one_mulVec] at h₁
  exact sub_eq_zero.mp (cnorm_eq_zero.mp (sq_eq_zero_iff.mp h₁))

end LogRank.TangentArity

