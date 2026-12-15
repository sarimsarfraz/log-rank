module
public import LogRank.PPTLinear.Perturb
public import LogRank.PPTLinear.Dyadic

/-!
# Centered quadratic control of the Holevo information
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Linear
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Filter Topology Limit

variable {J X : Type} [Fintype J] [Fintype X] [DecidableEq J]
  {H : X → Mat J} {τ : State J} {A : ℕ → X → State J}

omit [DecidableEq J] [Fintype J] in
lemma herm_mean (μ : Law X) (h : ∀ x, (H x).IsHermitian) :
    (matrixMean μ H).IsHermitian := by
  rw [Matrix.IsHermitian,matrixMean,conjTranspose_sum]
  exact sum_congr rfl fun x _ => by rw [conjTranspose_smul,star_trivial,(h x).eq]

lemma variance_nn (μ : Law X) (ht : τ.A.PosDef) (h : ∀ x, (H x).IsHermitian) :
    0 ≤ variance μ τ H :=
  μ.E_nonneg (fun x => quadratic_nn ht ((h x).sub (herm_mean μ h)))

lemma mean_path (μ : Law X) (ht : τ.A.PosDef) (h : ∀ x, (H x).IsHermitian)
    (ha : ∀ x, Perturb τ (H x) (fun n => A n x)) :
    Perturb τ (matrixMean μ H) (fun n => mean μ (A n)) := by
  filter_upwards [eventually_all.mpr ha,eventually_positive ht (herm_mean μ h)] with n h₁ h₂
  have he : (mean μ (A n)).A = τ.A + step n • matrixMean μ H := by
    change ∑ x, μ x • (A n x).A = _
    simp only [fun x => (h₁ x).2, smul_add, sum_add_distrib, ← Finset.sum_smul, μ.total,
      one_smul, matrixMean, Finset.smul_sum, smul_comm (step n)]
  exact ⟨he.symm ▸ h₂,he⟩

lemma holevo_rel (μ : Law X) (σ : X → State J) :
    holevo μ σ = μ.E fun x => rel (σ x) (mean μ σ) := by
  have he : μ.E (fun x => ((σ x).A * (mean μ σ).logM).trace.re) = -(mean μ σ).H := by
    have h := congrArg Complex.re (mean μ σ).trace_log
    conv_lhs at h =>
      arg 1
      arg 1
      lhs
      change ∑ x, μ x • (σ x).A
    simpa only [Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,Complex.real_smul,
      Complex.re_sum,Complex.re_ofReal_mul,Complex.neg_re,Complex.ofReal_re,Law.E] using h
  simp only [rel,Matrix.mul_sub,trace_sub,State.trace_log,Complex.sub_re,Complex.neg_re,
    Complex.ofReal_re,Law.E_sub,he,holevo]
  have hn : μ.E (fun x => -(σ x).H) = -(μ.E fun x => (σ x).H) := by
    simp only [Law.E,mul_neg,sum_neg_distrib]
  rw [hn]
  ring

theorem holevo_estimate (μ : Law X) (ht : τ.A.PosDef) (h : ∀ x, (H x).IsHermitian)
    (ha : ∀ x, Perturb τ (H x) (fun n => A n x)) (k : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, holevo μ (A n) ≤
      step n ^ 2 * coeff k * (variance μ τ H + δ) := by
  have hm := mean_path μ ht h ha
  filter_upwards [eventually_all.mpr (fun x => rel_dyadic ht (ha x) hm k hd)] with n hn
  rw [holevo_rel]
  refine (μ.E_mono (fun x _ => hn x)).trans_eq ?_
  rw [Law.E_mul_left,Law.E_add,Law.E_const]
  rfl

end LogRank.PPT.Linear
