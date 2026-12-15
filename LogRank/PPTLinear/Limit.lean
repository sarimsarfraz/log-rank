module
public import LogRank.PPTLinear.Positive

/-!
# Limits for linearized scores under one common subsequence
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Linear
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Block Filter Topology Weighted Limit

variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
  {μ : Law X} {H : X → Mat J} {τ : State J} {ρ : X → State I} {T : Mat (I × J)}
  {B D : ℝ} {m : ℕ} {q : Law (X × X)}

lemma linear_limit (T : Mat (I × J)) (H : Mat J) {ρ' : ℕ → State I} {ρ₀ : State I}
    (hρ : Converges (fun n => (ρ' n).A) ρ₀.A) :
    Tendsto (fun n => linearScore T (ρ' n) H) atTop (𝓝 (linearScore T ρ₀ H)) := by
  have h : Converges (fun n => (ρ' n).A ⊗ₖ H) (ρ₀.A ⊗ₖ H) :=
    fun i j => (hρ i.1 j.1).mul_const (H i.2 j.2)
  exact Complex.continuous_re.continuousAt.tendsto.comp ((Converges.const T).mul h).trace

lemma change_limit (μ : Law X) (ρ : X → State I) (T : Mat (I × J))
    (H : X → Mat J) (U : State I) {f : ℕ → ℕ} (hf : StrictMono f)
    {p : ℕ → Law (X × X)}
    (hq : Tendsto (fun n z => p (f n) z) atTop (𝓝 (fun z => q z))) :
    Tendsto (fun n => difference μ (fun x => smooth (f n) U (ρ x)) (p (f n)) T H)
      atTop (𝓝 (difference μ ρ q T H)) := by
  have ht (x y : X) := linear_limit T (H y) (ρ':=fun n => smooth (f n) U (ρ x))
    ((smooth_tendsto U (ρ x)).comp hf.tendsto_atTop)
  have hp := tendsto_pi_nhds.mp hq
  exact ((tendsto_finsetSum univ (fun x _ => (ht x x).const_mul (μ x))).sub
    (tendsto_finsetSum univ (fun z _ => (hp z).mul (ht z.1 z.2)))).abs

lemma eventual_independent (hs : Independent (mean μ ρ) τ T B)
    (U : State I) (hd : B < D) :
    ∀ᶠ n in atTop, Independent (mean μ (fun x => smooth n U (ρ x))) τ T D := by
  have h := mean_tendsto μ (σ:=fun n x => smooth n U (ρ x)) (fun x => smooth_tendsto U (ρ x))
  have hl := score_tendsto (ρ:=fun n => mean μ (fun x => smooth n U (ρ x)))
    (σ:=fun _ => τ) (T*T) h (.const _)
  have hr := score_tendsto (ρ:=fun n => mean μ (fun x => smooth n U (ρ x)))
    (σ:=fun _ => trState τ) (pt T * pt T) h (.const _)
  have hd' : B^2 < D^2 := by nlinarith only [hs.2.1,hd]
  filter_upwards [hl.eventually_le_const (hs.2.2.1.trans_lt hd'),
    hr.eventually_le_const (hs.2.2.2.trans_lt hd')] with n h₁ h₂
  exact ⟨hs.1,hs.2.1.trans hd.le,h₁,h₂⟩

variable [DecidableEq X] [DecidableEq I] [DecidableEq J]

lemma path_aux (h : Path μ ρ m q)
    (ht : τ.A.PosDef) (hH : ∀ x, (H x).IsHermitian ∧ (H x).trace = 0)
    (hs : Independent (mean μ ρ) τ T B) (hd : B < D) :
    difference μ ρ q T H ≤ D * √(variance μ τ H / m) := by
  obtain ⟨U,p,f,hU,hf,hq,ha⟩ := h
  apply le_of_tendsto (change_limit μ ρ T H U hf (p:=p) (q:=q) hq)
  filter_upwards [hf.tendsto_atTop.eventually (eventual_independent hs U hd)] with n hn
  exact positive (ha (f n)) (fun _ => smooth_pos _ hU _) ht hH hn

theorem path_linear (h : Path μ ρ m q)
    (ht : τ.A.PosDef) (hH : ∀ x, (H x).IsHermitian ∧ (H x).trace = 0)
    (hs : Independent (mean μ ρ) τ T B) :
    difference μ ρ q T H ≤ B * √(variance μ τ H / m) := by
  have hl : Tendsto (fun n => (B+step n)*√(variance μ τ H/m)) atTop
      (𝓝 (B * √(variance μ τ H/m))) := by
    simpa only [add_zero] using (step_zero.const_add B).mul_const √(variance μ τ H/m)
  exact ge_of_tendsto hl (Eventually.of_forall fun n => path_aux h ht hH hs
    (lt_add_of_pos_right B (step_pos n)))

omit [DecidableEq X] in
lemma restricted_variance (μ : Law X) (τ : State J) (H : X → Mat J) :
    variance (restricted μ) τ (fun x => H x.val) = variance μ τ H := by
  have he : matrixMean (restricted μ) (fun x => H x.val) = matrixMean μ H :=
    sum_support μ (fun x => μ x • H x) (fun _ h => by rw [h,zero_smul])
  rw [variance,he,variance]
  exact restricted_E μ (fun x => (τ.A⁻¹ * (H x - matrixMean μ H)^2).trace.re)

end LogRank.PPT.Linear
