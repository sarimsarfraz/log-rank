module
public import LogRank.PPTLinear.Limits

/-!
# The independent second moment at the first edge
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Linear
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Block Filter Topology Weighted

variable {I J K X : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype X]
  [DecidableEq X] [DecidableEq K] [DecidableEq I] [DecidableEq J]
  {μ : Law X} {p : X → Law K} {G : State (X × K)}
  {σ : ℕ → X → State J} {τ : State J} {z : ℕ → ℂ} {w : ℂ}

theorem front_subsequence (hG : Good μ p G) (ρ : X → State I) (T : Mat (I × J))
    (ht : τ.A.PosDef) (h : ∀ x, Converges (fun n => (σ n x).A) τ.A)
    (hz : ∀ n, (z n).re = 0) (hw : Tendsto z atTop (𝓝 w)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      Tendsto (fun n => action T (front G ρ (σ (f n)) (z (f n)))) atTop
        (𝓝 (score (T*T) (mean μ ρ) τ)) := by
  have hw' : w.re = 0 := by
    have hl : Tendsto (fun n => (z n).re) atTop (𝓝 w.re) :=
      Complex.continuous_re.continuousAt.tendsto.comp hw
    simp only [hz] at hl
    exact tendsto_nhds_unique hl tendsto_const_nhds
  have hτ : (trState τ).A.PosDef := ht.transpose
  obtain ⟨f,hf,hp⟩ := product_subsequence hτ hG.pd
    (P:=fun n => gram G hG.pd (σ n)) (gram_limit hG.pd h) hw.neg
  have he (a b : I × J) : Tendsto
      (fun n => hs (front G ρ (σ (f n)) (z (f n)) a) (front G ρ (σ (f n)) (z (f n)) b))
      atTop (𝓝 (((mean μ ρ).A ⊗ₖ τ.A) b a)) := by
    simp only [front_trace hG.pd _ _ (hz _)]
    have hx := rotated_limit (σ:=fun n => σ (f n)) (z:=fun n => z (f n)) hG.pd
      (fun x => (h x).comp hf.tendsto_atTop) hp hw' (fun x => (ρ x).A b.1 a.1) a.2 b.2
    rw [centered_trace hG,mul_comm] at hx
    simp only [mean,kroneckerMap_apply,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul]
    exact hx
  refine ⟨f,hf,?_⟩
  unfold action pairing score
  simp only [trace,diag_apply,Matrix.mul_apply]
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_finsetSum univ fun a _ => tendsto_finsetSum univ fun b _ =>
      (he a b).const_mul _)

omit [DecidableEq X] [DecidableEq I] [DecidableEq J] in
lemma action_bound (T : Mat X) (A : X → Matrix I J ℂ) (ha : ∑ x, mass (A x) = 1) :
    action T A ≤ ∑ x, ∑ y, ‖(T*T) x y‖ := by
  have h (x : X) : mass (A x) ≤ 1 :=
    (single_le_sum (f:=fun x => mass (A x)) (fun _ _ => mass_nonneg _) (mem_univ _)).trans_eq ha
  unfold action pairing
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  refine sum_le_sum fun x _ => (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow]
  exact (hs_cs _ _).trans ((mul_le_of_le_one_right (mass_nonneg _) (h y)).trans (h x))

end LogRank.PPT.Linear
