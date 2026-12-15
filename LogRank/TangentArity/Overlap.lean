module
public import LogRank.TangentArity.Prior

/-! The coupling between the bin index and the original eigenvalue index. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity
open Entropy PowersEntropy PowersBlocks Matrix Finset Real
open PowersBlocks.Compression
open scoped Classical Matrix

variable {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι]
  (ρ : State ι) (Q : Measurement α ι)

def joint : Law (α × ι) where
  mass p := ∑ k, wt ρ Q (p.1,k) p.2
  nn _ := sum_nonneg fun _ _ => sq_nonneg _
  total := by
    rw [Fintype.sum_prod_type,sum_comm]
    rw [← ρ.eigen_sum]
    refine sum_congr rfl fun i _ => ?_
    simpa only [Fintype.sum_prod_type] using column ρ Q i

lemma joint_eq (j : α) (i : ι) :
    joint ρ Q (j,i) = ρ.eigen i * quad (Q.F j) (ρ.U.col i) := by
  have he : joint ρ Q (j,i) = ((root ρ)ᵀ * Q.F j * root ρ) i i := by
    rw [← Compression.inner,Matrix.mul_apply]
    exact sum_congr rfl fun _ _ => by rw [transpose_apply]; exact sq _
  rw [he,root,transpose_mul,diagonal_transpose,← Matrix.mul_assoc,
    Matrix.mul_diagonal,Matrix.mul_assoc (diagonal _),Matrix.mul_assoc (diagonal _),
    Matrix.diagonal_mul,← quad_col]
  linarith only [congrArg (fun x : ℝ => x * quad (Q.F j) (ρ.U.col i))
    (sq_sqrt (ρ.eigen_nonneg i))]

lemma joint_column (i : ι) : ∑ j, joint ρ Q (j,i) = ρ.eigen i := by
  change ∑ j, ∑ k, wt ρ Q (j,k) i = ρ.eigen i
  simpa only [Fintype.sum_prod_type] using column ρ Q i

lemma joint_row (j : α) : ∑ i, joint ρ Q (j,i) = Q.mass ρ j := by
  change (∑ i, ∑ k, wt ρ Q (j,k) i) = _
  rw [sum_comm]
  simp only [Compression.row,law_apply,mass]

lemma joint_fst (f : α → ℝ) :
    (joint ρ Q).E (fun p => f p.1) = (law ρ Q).E (fun z => f z.1) := by
  simp only [Law.E,Fintype.sum_prod_type,← sum_mul,joint_row,law_apply,mass]

lemma joint_snd (f : ι → ℝ) :
    (joint ρ Q).E (fun p => f p.2) = ρ.spectrum.E f := by
  rw [Law.E,Fintype.sum_prod_type,sum_comm]
  simp only [← sum_mul,joint_column]
  rfl

lemma joint_div (j : α) (i : ι) :
    ∑ k, wt ρ Q (j,k) i / law ρ Q (j,k) ≤ 1 := bessel (outer ρ Q j) i

lemma joint_loss_aux (j : α) (i : ι) (c : ℝ) :
    joint ρ Q (j,i) * (log (ρ.eigen i) - c) ≤
      (∑ k, wt ρ Q (j,k) i * log (law ρ Q (j,k))) +
      ρ.eigen i * exp (-c) - joint ρ Q (j,i) := by
  have h₁ (k : ι) := log_column_bound (x := ρ.eigen i) (y := law ρ Q (j,k))
    (show 0 ≤ wt ρ Q (j,k) i from sq_nonneg _)
    ((single_le_sum (fun z _ => (show 0 ≤ wt ρ Q z i from sq_nonneg _))
      (mem_univ (j,k))).trans_eq (column ρ Q i))
    ((single_le_sum (fun i' _ => (show 0 ≤ wt ρ Q (j,k) i' from sq_nonneg _))
      (mem_univ i)).trans_eq (row ρ Q (j,k))) (exp_pos c)
  have hs := sum_le_sum (s := univ) fun k _ => h₁ k
  simp only [log_exp,mul_sub _ (log (ρ.eigen i) - c),sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum] at hs
  have h₂ := mul_le_mul_of_nonneg_left (joint_div ρ Q j i)
    (div_nonneg (ρ.eigen_nonneg i) (exp_pos c).le)
  rw [exp_neg,← div_eq_mul_inv]
  change (∑ k, wt ρ Q (j,k) i) * _ ≤ _ - ∑ k, wt ρ Q (j,k) i
  linarith only [hs,h₂]

theorem joint_loss (c : α → ι → ℝ) (hc : ∀ i, ∑ j, exp (-c j i) ≤ 1) :
    (law ρ Q).H ≤ ρ.H + (joint ρ Q).E (fun p => c p.1 p.2) := by
  have h₁ : (∑ i, ∑ j, joint ρ Q (j,i) * (log (ρ.eigen i) - c j i)) ≤
      ∑ i, ∑ j, ∑ k, wt ρ Q (j,k) i * log (law ρ Q (j,k)) := by
    refine sum_le_sum fun i _ => ?_
    refine (sum_le_sum fun j _ => joint_loss_aux ρ Q j i (c j i)).trans ?_
    rw [sum_sub_distrib,sum_add_distrib,joint_column,← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (hc i) (ρ.eigen_nonneg i)]
  have h₂ : (joint ρ Q).E (fun p => log (ρ.eigen p.2) - c p.1 p.2) ≤
      (law ρ Q).E (fun z => log (law ρ Q z)) := by
    rw [Law.E,Fintype.sum_prod_type,sum_comm]
    refine h₁.trans_eq ?_
    rw [sum_comm,Law.E,Fintype.sum_prod_type]
    exact sum_congr rfl fun j _ => by
      rw [sum_comm]
      simp only [← sum_mul,Compression.row]
  rw [Law.E_sub,joint_snd ρ Q (fun i => log (ρ.eigen i))] at h₂
  rw [State.H_spectrum]
  unfold Law.H
  linarith! only [h₂]




theorem joint_geometric {n : ℕ} (Q : Measurement (Fin n) ι) (x : ι → ℝ)
    {L : ℝ} (hL : 0 < L) :
    (law ρ Q).H ≤ ρ.H + log (2*(L+1)) +
      (1/L)*(joint ρ Q).E (fun p => |(p.1.val:ℝ)-x p.2|) := by
  let c (j : Fin n) (i : ι) := log (2*(L+1)) + (1/L)*|(j.val:ℝ)-x i|
  have he (j : Fin n) (i : ι) :
      exp (-c j i) = (2*(L+1))⁻¹ * exp (-|(j.val:ℝ)-x i|/L) := by
    unfold c
    rw [neg_add,exp_add,exp_neg,exp_log (by positivity)]
    congr 2
    ring
  have hc (i : ι) : ∑ j, exp (-c j i) ≤ 1 := by
    simp_rw [he]
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (prior_sum hL (x i) n)
      (by positivity : 0 ≤ (2*(L+1))⁻¹)).trans_eq (inv_mul_cancel₀ (by positivity))
  have hh := joint_loss ρ Q c hc
  unfold c at hh
  rw [Law.E_add,Law.E_const,Law.E_mul_left,← add_assoc] at hh
  exact hh

end LogRank.TangentArity

