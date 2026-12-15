module
public import LogRank.TangentQuantum.Axes

/-! Bessel bounds for the normalized coordinate functions, including zero axes. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


lemma E_finset {I : Type} (μ : Law X) (Q : Finset I) (g : X → I → ℝ) :
    μ.E (fun x => ∑ i ∈ Q, g x i) = ∑ i ∈ Q, μ.E (fun x => g x i) := by
  simp only [Law.E, Finset.mul_sum]
  exact sum_comm

variable [DecidableEq S] (s : Signal μ S) (Q : Finset S)

def part (g : X → ℝ) (x : X) : ℝ :=
  ∑ i ∈ Q, wave s i x * coef s g i

lemma coef_zero (g : X → ℝ) {i : S} (hi : mass s i = 0) : coef s g i = 0 := by
  simp only [coef,wave_zero s i hi,zero_mul,Law.E_const]

lemma coef_congr {f g : X → ℝ} (h : ∀ x, 0 < μ x → f x = g x) :
    coef s f = coef s g :=
  funext fun _ => μ.E_congr fun x hx => by rw [h x hx]

lemma coef_scale (g : X → ℝ) (i : S) (b : ℝ) :
    coef s (fun x => b * g x) i = b * coef s g i := by
  simp only [coef, mul_left_comm (wave s i _) b, Law.E_mul_left]

lemma coef_sum {I : Type} (Q : Finset I) (g : X → I → ℝ) (i : S) :
    coef s (fun x => ∑ k ∈ Q, g x k) i = ∑ k ∈ Q, coef s (fun x => g x k) i := by
  simp only [coef, Finset.mul_sum, E_finset]

lemma part_pair (f g : X → ℝ) :
    μ.E (fun x => part s Q f x * g x) = ∑ i ∈ Q, coef s f i * coef s g i := by
  simp only [part, Finset.sum_mul, E_finset]
  exact sum_congr rfl fun i _ => by
    unfold coef
    rw [← Law.E_mul_left]
    exact μ.E_congr fun _ _ => by ring

lemma part_coef (g : X → ℝ) (i : S) :
    coef s (part s Q g) i = if i ∈ Q then coef s g i else 0 := by
  have h : coef s (part s Q g) i =
      ∑ j ∈ Q, (if i = j ∧ 0 < mass s i then (1:ℝ) else 0) * coef s g j := by
    unfold coef part
    simp only [Finset.mul_sum,E_finset,← mul_assoc,Law.E_mul_right,wave_orth]
    rfl
  rw [h]
  rcases (mass_nn s i).eq_or_lt with hz|hp
  · simp [← hz,coef_zero s g hz.symm]
  · simp [hp, ite_mul]

lemma part_energy (g : X → ℝ) :
    μ.E (fun x => part s Q g x ^ 2) = ∑ i ∈ Q, coef s g i ^ 2 := by
  simp only [sq,part_pair]
  exact sum_congr rfl fun i hi => by simp only [part_coef,hi,ite_true]

lemma bessel (g : X → ℝ) : ∑ i, coef s g i ^ 2 ≤ μ.E (fun x => g x ^ 2) := by
  have h := μ.E_nonneg fun x => sq_nonneg (part s univ g x - g x)
  have he (x : X) : (part s univ g x - g x)^2 =
      part s univ g x ^ 2 + g x ^ 2 - 2 * (part s univ g x * g x) := by ring
  simp only [he, Law.E_sub, Law.E_add, Law.E_mul_left, part_energy, part_pair, ← sq] at h
  linarith

lemma coef_isometry (v : S → ℝ) :
    ∑ i, coef s (fun x => s.v x ⬝ᵥ v) i ^ 2 =
      μ.E (fun x => (s.v x ⬝ᵥ v)^2) := by
  simp only [coef_dot,mul_pow,Real.sq_sqrt (mass_nn s _)]
  refine Eq.trans ?_ (quad_state s.ensemble v)
  change _ = PowersEntropy.quad (second μ s.v) v
  rw [quad_trace, trace_mul_comm, ← axes_second,Frame.trace_op]
  exact sum_congr rfl fun i _ => by rw [quad_projector,dotProduct_comm]; rfl

lemma coef_vec (g : X → Y → ℝ) (y : Y → ℝ) (i : S) :
    coef s (fun x => g x ⬝ᵥ y) i = (fun j => coef s (fun x => g x j) i) ⬝ᵥ y := by
  simp only [coef,dotProduct,Finset.mul_sum,E_finset,← mul_assoc, Law.E_mul_right]

end LogRank.TangentQuantum
