module
public import LogRank.PPTLinear.Front

/-!
# Uniform control on both strip boundaries with arbitrarily small slack
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Linear
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Block Filter Topology Weighted Reflection

variable {I J K X : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype X]
  [DecidableEq X] [DecidableEq K] [DecidableEq I] [DecidableEq J]
  {μ : Law X} {p : X → Law K} {G : State (X × K)}
  {σ : ℕ → X → State J} {τ : State J} {ρ : X → State I} {T : Mat (I × J)} {B C U : ℝ}

theorem eventual_left (hG : Good μ p G) (hρ : ∀ x, (ρ x).A.PosDef)
    (ht : τ.A.PosDef) (hσ : ∀ᶠ n in atTop, ∀ x, (σ n x).A.PosDef)
    (h : ∀ x, Converges (fun n => (σ n x).A) τ.A)
    (hc : 0 < C) (hu : 0 < U) (hs : score (T*T) (mean μ ρ) τ < C) :
    ∀ᶠ n in atTop, ∀ z : ℂ, z.re = 0 → action T (front G ρ (σ n) z) ≤ C + U*‖z‖^2 := by
  by_contra hn
  have hbad := frequently_atTop.mp (not_eventually.mp hn)
  push Not at hbad
  obtain ⟨N,hN⟩ := eventually_atTop.mp hσ
  choose a ha z hz hb using fun i => hbad (max N i)
  let M := ∑ x, ∑ y, ‖(T*T) x y‖
  have hbound (i) : z i ∈ Metric.closedBall 0 (√(M/U)) := by
    have hm := (message_square hG.pd hρ (hN _ ((le_max_left N i).trans (ha i)))).leftA_mass (hz i)
    have he : C + U*‖z i‖^2 < M := (hb i).trans_le (action_bound _ _ hm)
    rw [Metric.mem_closedBall,dist_zero_right]
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hu).mpr (by linarith only [hc,he]))
  obtain ⟨w,_,g,hg,hw⟩ := (isCompact_closedBall _ _).tendsto_subseq hbound
  have ha' : Tendsto a atTop atTop := tendsto_atTop_mono
    (fun i => (le_max_right N i).trans (ha i)) tendsto_id
  obtain ⟨f,hf,hlim⟩ := front_subsequence (σ:=fun n => σ (a (g n))) hG ρ T ht
    (fun x => (h x).comp (ha'.comp hg.tendsto_atTop)) (fun n => hz _) hw
  apply hs.not_ge
  exact ge_of_tendsto hlim (Eventually.of_forall fun n =>
    (le_add_of_nonneg_right (mul_nonneg hu.le (sq_nonneg _))).trans (hb (g (f n))).le)

omit [DecidableEq X] [DecidableEq I] [DecidableEq J] in
lemma first_mean (μ : Law X) (ρ : X → State I) (σ : State J) (T : Mat (I × J)) :
    score T (mean μ ρ) σ = μ.E fun x => score T (ρ x) σ := by
  have he : (mean μ ρ).A ⊗ₖ σ.A = ∑ x, μ x • ((ρ x).A ⊗ₖ σ.A) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [mean,kroneckerMap_apply,Matrix.sum_apply,Matrix.smul_apply,
      Finset.sum_mul,smul_mul_assoc]
  unfold score
  rw [he,Matrix.mul_sum,trace_sum,Complex.re_sum]
  simp only [Law.E,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul]

theorem eventual_right (hG : Good μ p G)
    (h : ∀ x, Converges (fun n => (σ n x).A) τ.A)
    (hu : 0 < U) (hs : score (pt T*pt T) (mean μ ρ) (trState τ) < C) :
    ∀ᶠ n in atTop, ∀ z : ℂ, z.re = 1/2 →
      action (pt T)ᵀ (rightA G (slot ρ K) (slot (σ n) K) z) ≤ C + U*‖z‖^2 := by
  let W := pt T * pt T
  let d := C - score W (mean μ ρ) (trState τ)
  have hd : 0 < d := sub_pos.mpr hs
  let v (x : X) := score W (ρ x) (trState τ)
  have he : ∀ᶠ n in atTop, ∀ x y, score W (ρ x) (trState (σ n y)) < v x + d := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
    exact (score_tendsto (ρ:=fun _ => ρ x) (σ:=fun n => trState (σ n y))
      (ρ₀:=ρ x) (σ₀:=trState τ) W (.const _) (h y).transpose).eventually_lt_const
        (lt_add_of_pos_right _ hd)
  filter_upwards [he] with n hn
  intro z hz
  rw [right_action,Fintype.sum_prod_type]
  have hr := hG.raw hz
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  calc
    _ ≤ ∑ x, ∑ y, array G z (x,y) * (v x+d) := sum_le_sum fun x _ =>
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hn x y).le (hr.1 _)
    _ = μ.E (fun x => v x + d) := by simp only [← sum_mul,hr.2.1,Law.E]
    _ = C := by rw [Law.E_add,Law.E_const]; unfold v d; rw [← first_mean]; ring

end LogRank.PPT.Linear
