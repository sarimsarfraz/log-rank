module
public import LogRank.PPTLimit.Smooth
public import LogRank.PPTTable.Loss

/-!
# Limits for scores under one common subsequence of probability tables
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Limit
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Filter Topology Table

variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]

lemma score_limit (T : Mat (I × J)) (U ρ : State I) (V σ : State J) :
    Tendsto (fun n => score T (smooth n U ρ) (smooth n V σ)) atTop (𝓝 (score T ρ σ)) := by
  let f (t : ℝ) := (T * ((t • U.A + (1-t) • ρ.A) ⊗ₖ (t • V.A + (1-t) • σ.A))).trace.re
  have hf : Continuous f := by
    simp only [f,trace,diag_apply,Matrix.mul_apply,kroneckerMap_apply,Matrix.add_apply,
      Matrix.smul_apply,Complex.real_smul]
    fun_prop
  simpa only [Function.comp_def,f,score,smooth_A,zero_smul,sub_zero,one_smul,zero_add] using
    (hf.tendsto 0).comp step_zero

lemma loss_limit (μ : Law X) (T : Mat (I × J)) (U : State I) (ρ : X → State I)
    (V : State J) (σ : X → State J) {f : ℕ → ℕ} (hf : StrictMono f)
    {p : ℕ → X × X → ℝ} {q : X × X → ℝ} (hq : Tendsto (p ∘ f) atTop (𝓝 q)) :
    Tendsto (fun n => |loss μ (fun x y =>
      score T (smooth (f n) U (ρ x)) (smooth (f n) V (σ y))) (p (f n))|) atTop
      (𝓝 |loss μ (fun x y => score T (ρ x) (σ y)) q|) := by
  have ht (x y : X) := (score_limit T U (ρ x) V (σ y)).comp hf.tendsto_atTop
  have hp := tendsto_pi_nhds.mp hq
  exact ((tendsto_finsetSum univ (fun x _ => (ht x x).const_mul (μ x))).sub
    (tendsto_finsetSum univ (fun z _ => (hp z).mul (ht z.1 z.2)))).abs

lemma information_limit {μ : Law X} {p : ℕ → X × X → ℝ} {q : X × X → ℝ}
    {a b : ℝ} {f : ℕ → ℕ} (hf : StrictMono f) (hq : Tendsto (p ∘ f) atTop (𝓝 q))
    (hp : ∀ n, cost μ (p n) ≤ a*((coin n).H + b) + step n) : cost μ q ≤ a*b := by
  have hl := ((continuous_cost μ).tendsto q).comp hq
  have hr : Tendsto (fun n => a*((coin n).H+b) + step n) atTop (𝓝 (a*b)) := by
    simpa only [zero_add,add_zero] using ((coin_zero.add_const b).const_mul a).add step_zero
  exact le_of_tendsto_of_tendsto hl (hr.comp hf.tendsto_atTop)
    (Eventually.of_forall fun n => hp (f n))

lemma error_limit {μ : Law X} {T : Mat (I × J)} (U : State I) (ρ : X → State I)
    (V : State J) (σ : X → State J) [DecidableEq J] {m : ℕ}
    {f : ℕ → ℕ} (hf : StrictMono f) {p : ℕ → X × X → ℝ} {q : X × X → ℝ}
    (hq : Tendsto (p ∘ f) atTop (𝓝 q))
    (hp : ∀ n, |loss μ (fun x y => score T (smooth n U (ρ x)) (smooth n V (σ y))) (p n)| ≤
      √(2 * holevo μ (fun x => smooth n V (σ x)) / m)) :
    |loss μ (fun x y => score T (ρ x) (σ y)) q| ≤ √(2 * holevo μ σ / m) := by
  have hr : Tendsto (fun n => √(2*((coin n).H + holevo μ σ)/m)) atTop
      (𝓝 √(2*holevo μ σ/m)) := by
    simpa only [zero_add] using (((coin_zero.add_const (holevo μ σ)).const_mul 2).div_const
      (m:ℝ)).sqrt
  refine le_of_tendsto_of_tendsto (loss_limit μ T U ρ V σ hf hq)
    (hr.comp hf.tendsto_atTop) (Eventually.of_forall fun n => (hp (f n)).trans ?_)
  exact sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (holevo_upper μ (f n) V σ) (by norm_num)) (Nat.cast_nonneg _))

end LogRank.PPT.Limit

