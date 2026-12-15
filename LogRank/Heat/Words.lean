module
public import LogRank.Heat.Average
public import LogRank.Heat.Laws

/-! Initial divergence for words drawn from a dominated product. -/

@[expose] public section
noncomputable section
namespace LogRank.Heat
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G] {η : Law G}
  {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]
  (p : ∀ i, Law (X i)) (z : ∀ i, X i → G)

/-- Sum of single-coordinate code lengths under the reference law. -/
def budget (M : ℝ) := ∑ i, (log (2*M) + (p i).H)

omit [DecidableEq I] in
theorem budget_eq (M : ℝ) :
    budget p M = (Fintype.card I:ℝ) * log (2*M) + ∑ i, (p i).H := by
  simp [budget,sum_add_distrib]

omit [DecidableEq I] in
theorem budget_le (M : ℝ) (S : ∀ i, Finset (X i))
    (hs : ∀ i x, 0 < p i x → x ∈ S i) :
    budget p M ≤ Fintype.card I * log (2*M) + ∑ i, log ((S i).card : ℝ) := by
  rw [budget_eq]
  exact add_le_add_right (sum_le_sum fun i _ => (p i).H_le_log_card (S i) (hs i)) _

namespace Kernel
variable (W : Kernel η)

private lemma letter {a M b : ℝ} (ha : 0 < a) (hM : 0 < M) (h : a ≤ M*b) :
    log (2 / b) ≤ log (2*M) - log a := by
  have hb := pos_of_mul_pos_right (ha.trans_le h) hM.le
  rw [← log_div (by positivity) ha.ne']
  apply log_le_log (by positivity)
  rw [div_le_div_iff₀ hb ha]
  linarith

omit [Fintype I] [DecidableEq I] in
theorem word_projected (S : Finset I) (x : ∀ i, X i) (hx : ∀ i ∈ S, 0 < p i (x i))
    {M : ℝ} (hM : 0 < M) (hd : ∀ i a, p i a ≤ M * η (z i a)) :
    W.D 1 (∑ i ∈ S, z i (x i)) ≤ ∑ i ∈ S, (log (2*M) - log (p i (x i))) := by
  have hp (i) (hi : i ∈ S) :=
    pos_of_mul_pos_right ((hx i hi).trans_le (hd i (x i))) hM.le
  exact (W.word S (fun i => z i (x i)) hp).trans
    (sum_le_sum fun i hi => letter (hx i hi) hM (hd i _))

theorem word_reference (S : Finset I) {M : ℝ}
    (hM : 1 ≤ M) (hd : ∀ i a, p i a ≤ M * η (z i a)) :
    (tensor p).E (fun x => W.D 1 (∑ i ∈ S, z i (x i))) ≤ budget p M := by
  have h := (tensor p).E_mono
    (f := fun x => W.D 1 (∑ i ∈ S, z i (x i)))
    (g := fun x => ∑ i ∈ S, (log (2*M) - log (p i (x i))))
    (fun x hx => W.word_projected p z S x (fun i _ => tensor_pos p hx i)
      (zero_lt_one.trans_le hM) hd)
  rw [E_sum_finset] at h
  refine h.trans ?_
  calc
    _ = ∑ i ∈ S, (log (2*M) + (p i).H) := by
      refine sum_congr rfl fun i _ => ?_
      rw [E_tensor_coord p i (fun a => log (2*M) - log (p i a)),E_sub,E_const,E_log,sub_neg_eq_add]
    _ ≤ budget p M := sum_le_univ_sum_of_nonneg fun i =>
      add_nonneg (log_nonneg (by linarith)) (p i).H_nonneg

theorem word_actual (μ : Law (∀ i, X i)) {C M : ℝ} (hC : 0 < C) (hM : 0 < M)
    (hμ : ∀ x, μ x ≤ C * tensor p x) (hd : ∀ i a, p i a ≤ M * η (z i a)) :
    μ.E (fun x => W.D 1 (∑ i, z i (x i))) ≤
      Fintype.card I * log (2*M) + μ.H + log C := by
  have h : μ.E (fun x => W.D 1 (∑ i, z i (x i))) ≤
      μ.E (fun x => Fintype.card I * log (2*M) - log (tensor p x)) := by
    refine μ.E_mono fun x hx => ?_
    have ht := pos_of_mul_pos_right (hx.trans_le (hμ x)) hC.le
    refine (W.word_projected p z univ x (fun i _ => tensor_pos p ht i) hM hd).trans_eq ?_
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,tensor_apply,
      log_prod (fun i _ => (tensor_pos p ht i).ne')]
  have hu := KL_le_log hC hμ
  rw [KL,E_sub,E_log] at hu
  rw [E_sub,E_const] at h
  linarith

/-- Finite counterpart of (8). Each term uses log(2M), avoiding a
logarithmic dependence of the rate on the number of coordinates. -/
theorem word_bound (μ : Law (∀ i, X i)) {C M : ℝ} (hC : 0 < C) (hM : 0 < M)
    (hμ : ∀ x, μ x ≤ C * tensor p x) (hd : ∀ i a, p i a ≤ M * η (z i a))
    (S : ∀ i, Finset (X i)) (hs : ∀ i x, 0 < p i x → x ∈ S i) :
    μ.E (fun x => W.D 1 (∑ i, z i (x i))) ≤
      Fintype.card I * log (2*M) + (∑ i, log ((S i).card:ℝ)) + log C := by
  have hsupport : ∀ x, 0 < μ x → x ∈ Fintype.piFinset S := by
    intro x hx
    have ht := pos_of_mul_pos_right (hx.trans_le (hμ x)) hC.le
    exact Fintype.mem_piFinset.mpr fun i => hs i _ (tensor_pos p ht i)
  have hpos (i) : 0 < (S i).card := by
    obtain ⟨x,hx⟩ := (p i).exists_pos
    exact card_pos.mpr ⟨_,hs _ _ hx⟩
  have h := μ.H_le_log_card _ hsupport
  rw [Fintype.card_piFinset,Nat.cast_prod,log_prod
    (fun i _ => Nat.cast_ne_zero.mpr (hpos i).ne')] at h
  exact (W.word_actual p z μ hC hM hμ hd).trans
    (add_le_add_left (add_le_add_right h _) _)

end Kernel
end LogRank.Heat
