module
public import LogRank.PowersBlocks.TraceWeights

/-!
# Entropy loss in projective pinching

A direct Bessel bound suffices. There is no need for singular value
decomposition, purification or a lower bound on nonzero eigenvalues.
-/
@[expose] public section
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

open Entropy.Law

lemma log_column_bound {x y w b : ℝ} (hw : 0 ≤ w) (hx : w ≤ x) (hy : w ≤ y) (hb : 0 < b) :
    w * ((log x - log b) - log y) ≤ x/b * (w/y) - w := by
  rcases hw.eq_or_lt with hw|hw
  · simp [← hw]
  have hx' := hw.trans_le hx
  have hy' := hw.trans_le hy
  have hl := log_le_sub_one_of_pos (div_pos (div_pos hx' hb) hy')
  rw [log_div (div_pos hx' hb).ne' hy'.ne',log_div hx'.ne' hb.ne'] at hl
  refine (mul_le_mul_of_nonneg_left hl hw.le).trans_eq ?_
  ring

lemma entropy_of_overlap (p : Law α) (q : Law β) (w : β → α → ℝ)
    (hn : ∀ z i, 0 ≤ w z i) (hc : ∀ i, ∑ z, w z i = p i)
    (hr : ∀ z, ∑ i, w z i = q z)
    {b : ℝ} (hb : 0 < b) (hk : ∀ i, ∑ z, w z i / q z ≤ b) :
    q.H ≤ p.H + log b := by
  have step (i) : p i * (log (p i) - log b) ≤ ∑ z, w z i * log (q z) := by
    have h₀ (z) := log_column_bound (hn z i)
      ((single_le_sum (fun z _ => hn z i) (mem_univ z)).trans_eq (hc i))
      ((single_le_sum (fun i _ => hn z i) (mem_univ i)).trans_eq (hr z)) hb
    have hf := sum_le_sum (s := univ) fun z _ => h₀ z
    simp only [mul_sub (w _ i) (log (p i) - log b),sum_sub_distrib,
      ← Finset.sum_mul,← Finset.mul_sum,hc] at hf
    have ht := mul_le_mul_of_nonneg_left (hk i) (div_nonneg (p.nn i) hb.le)
    rw [div_mul_cancel₀ _ hb.ne'] at ht
    linarith only [hf,ht]
  have ht := sum_le_sum (s := univ) fun i _ => step i
  rw [sum_comm (f := fun i z => w z i * log (q z))] at ht
  simp_rw [← Finset.sum_mul,hr] at ht
  simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,p.total,one_mul] at ht
  unfold Law.H Law.E
  linarith only [ht]

namespace Compression

theorem entropy (ρ : State ι) (Q : Measurement α ι) :
    (law ρ Q).H ≤ ρ.H + log (Fintype.card α:ℝ) := by
  obtain ⟨j,_⟩ := (Q.law ρ).exists_pos
  have hp : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨j⟩
  exact entropy_of_overlap ρ.spectrum (law ρ Q) (wt ρ Q) (fun _ _ => sq_nonneg _)
    (column ρ Q) (row ρ Q) (Nat.cast_pos.mpr hp) (column_div ρ Q)

end Compression
end LogRank.PowersBlocks
