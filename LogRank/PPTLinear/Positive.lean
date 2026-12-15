module
public import LogRank.PPTLinear.Variation

/-!
# Positive first encoders and independent quadratic costs
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Linear
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Block Filter Topology Weighted Limit

variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
  [DecidableEq X] [DecidableEq I] [DecidableEq J]
  {μ : Law X} {H : X → Mat J} {τ : State J} {ρ : X → State I} {T : Mat (I × J)}
  {B C U δ : ℝ} {m : ℕ} {q : Law (X × X)}

omit [DecidableEq J] in
lemma entry_limit {H : Mat J} {A : ℕ → State J} (ha : Perturb τ H A) :
    Converges (fun n => (A n).A) τ.A := by
  intro i j
  have h : Continuous (fun M : Mat J => M i j) := by fun_prop
  exact (h.tendsto _).comp ha.limit

lemma estimate (ha : Admits μ ρ m q) (hρ : ∀ x, (ρ x).A.PosDef)
    (ht : τ.A.PosDef) (hH : ∀ x, (H x).IsHermitian ∧ (H x).trace = 0)
    (hs : Independent (mean μ ρ) τ T B) (k : ℕ)
    (hc : B^2 < C) (hu : 0 < U) (hd : 0 < δ) :
    difference μ ρ q T H ≤ √(C+U) * √(2 * coeff k * (variance μ τ H + δ) / m) := by
  choose S hS using fun x => perturb_exists ht (hH x).1 (hH x).2
  let σ : ℕ → X → State J := fun n x => S x n
  have hp : ∀ᶠ n in atTop, ∀ x, (σ n x).A.PosDef :=
    eventually_all.mpr fun x => (hS x).mono fun _ h => h.1
  have hl := holevo_estimate μ (A:=σ) ht (fun x => (hH x).1) hS k hd
  obtain ⟨p,G,hG,hcontrol⟩ := ha
  have hedge := eventual_safe hG hρ ht hp (fun x => entry_limit (hS x)) hs hc hu m
  obtain ⟨n,h₀,hedge',h₁⟩ := (hl.and (hedge.and (eventually_all.mpr hS))).exists
  have hs' := hcontrol (σ n) (fun x => (h₁ x).1) T hs.1 C U
    ((sq_nonneg _).trans_lt hc) hu.le hedge'
  have hstep := step_pos n
  rw [linearize (μ:=μ) (ρ:=ρ) (q:=q) (m:=m) ⟨p,G,hG,hcontrol⟩ hρ ht hs
    (fun x => (h₁ x).2) hstep.le] at hs'
  apply le_of_mul_le_mul_left _ hstep
  refine hs'.trans ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg m)))
    (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [show 2 * (step n ^ 2 * coeff k * (variance μ τ H + δ)) / (m:ℝ) =
      step n ^ 2 * (2 * coeff k * (variance μ τ H + δ) / (m:ℝ)) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hstep.le, mul_left_comm]

theorem positive (ha : Admits μ ρ m q) (hρ : ∀ x, (ρ x).A.PosDef)
    (ht : τ.A.PosDef) (hH : ∀ x, (H x).IsHermitian ∧ (H x).trace = 0)
    (hs : Independent (mean μ ρ) τ T B) :
    difference μ ρ q T H ≤ B * √(variance μ τ H / m) := by
  have hl : Tendsto (fun n => √(B^2 + step n + step n) *
      √(2 * coeff n * (variance μ τ H + step n) / m)) atTop
      (𝓝 (B * √(variance μ τ H / m))) := by
    have h := ((step_zero.const_add (B^2)).add step_zero).sqrt.mul
      ((((coeff_limit.const_mul 2).mul (step_zero.const_add (variance μ τ H))).div_const
        (m:ℝ)).sqrt)
    simpa only [add_zero, Real.sqrt_sq hs.2.1,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul] using h
  exact ge_of_tendsto hl (Eventually.of_forall fun n =>
    estimate ha hρ ht hH hs n (lt_add_of_pos_right _ (step_pos n)) (step_pos n) (step_pos n))

end LogRank.PPT.Linear
