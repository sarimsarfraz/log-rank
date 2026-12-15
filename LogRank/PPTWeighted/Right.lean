module
public import LogRank.PPTWeighted.Action
public import LogRank.PPTAppend.Main

/-!
# The reflected edge as a transposed second ensemble
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Weighted
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Reflection Block Table

variable {X I J K : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K]
  {μ : Law X} {q : X × X → ℝ}

def trState (σ : State J) : State J :=
  ⟨σ.Aᵀ, σ.psd.transpose, by rw [trace_transpose,σ.tr]⟩

def row (hμ : ∀ x, 0 < μ x) (hq : Raw μ q) (x : X) : Law X :=
  ⟨fun y => q (x,y) / μ x, fun y => div_nonneg (hq.1 _) (hμ x).le,
    by rw [← Finset.sum_div,hq.2.1,div_self (hμ x).ne']⟩

lemma row_weight (hμ : ∀ x, 0 < μ x) (hq : Raw μ q) (x y : X) :
    μ x * row hμ hq x y = q (x,y) :=
  mul_div_cancel₀ _ (hμ x).ne'

lemma transposed_mean (hμ : ∀ x, 0 < μ x) (hq : Raw μ q) (σ : X → State J) :
    (mean μ (fun x => mean (row hμ hq x) (trState ∘ σ))).A = (mean μ σ).Aᵀ := by
  ext i j
  simp only [mean,transpose_apply,Matrix.sum_apply,Matrix.smul_apply,Finset.smul_sum,
    Function.comp_apply,trState,smul_smul,row_weight]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by rw [← Finset.sum_smul,hq.2.2]

lemma score_mean (q : Law X) (ρ : State I) (σ : X → State J) (T : Mat (I × J)) :
    score T ρ (mean q σ) = q.E fun x => score T ρ (σ x) := by
  have he : ρ.A ⊗ₖ (mean q σ).A = ∑ x, q x • (ρ.A ⊗ₖ (σ x).A) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [mean,kroneckerMap_apply,Matrix.sum_apply,Matrix.smul_apply,
      Finset.mul_sum,mul_smul_comm]
  unfold score
  rw [he,Matrix.mul_sum,trace_sum,Complex.re_sum]
  simp only [Law.E,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul]

lemma row_score (hμ : ∀ x, 0 < μ x) (hq : Raw μ q)
    (ρ : X → State I) (σ : X → State J) (T : Mat (I × J)) :
    μ.E (fun x => score T (ρ x) (mean (row hμ hq x) σ)) =
      ∑ u, q u * score T (ρ u.1) (σ u.2) := by
  rw [Fintype.sum_prod_type]
  simp only [score_mean, Law.E, Finset.mul_sum,← mul_assoc,row_weight]

variable [DecidableEq X] [DecidableEq K] [DecidableEq I] [DecidableEq J]
    {p : X → Law K} {G : State (X × K)}
    {ρ : X → State I} {σ : X → State J} {T : Mat (I × J)} {B : ℝ}

lemma right_action (G : State (X × K)) (ρ : X → State I) (σ : X → State J)
    (T : Mat (I × J)) (z : ℂ) :
    action (pt T)ᵀ (rightA G (slot ρ K) (slot σ K) z) =
      ∑ u, array G z u * score (pt T * pt T) (ρ u.1) (trState (σ u.2)) := by
  rw [← reduce_scores (fun u : X × X => ρ u.1)
    (fun u : X × X => trState (σ u.2)) (array G z) (pt T * pt T)]
  unfold action pairing
  rw [sum_comm,← transpose_mul]
  simp only [overlap_cross, transpose_apply, trState]

lemma right_bound (h : Good μ p G) (ht : Moment μ ρ (mean μ σ).Aᵀ (pt T) B)
    {z : ℂ} (hz : z.re = 1/2) :
    action (pt T)ᵀ (rightA G (slot ρ K) (slot σ K) z) ≤ B^2 := by
  rw [right_action]
  have he := ht _ (transposed_mean h.full (h.raw hz) σ)
  rw [row_score] at he
  exact he

end LogRank.PPT.Weighted
