module
public import LogRank.ScaleSigns.Moment

/-! From trace moments to the expected squared operator bound. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleSigns
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
  {A B H : Mat I} {r c D : ℝ} {n p : ℕ}

variable [DecidableEq I] {F : S → Mat I}

lemma power_test {x Q y : ℝ} (hp : 1 ≤ p) (hq : 0 < Q) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^p ≤ y) : x ≤ Q + y / Q^(p-1) := by
  rcases le_total x Q with h'|h'
  · exact h'.trans (le_add_of_nonneg_right (by positivity))
  have h1 : x * Q^(p-1) ≤ y := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le h' (p-1)) hx) ?_
    rwa [← pow_succ',Nat.sub_add_cancel hp]
  exact ((le_div_iff₀ (by positivity)).mpr h1).trans (le_add_of_nonneg_left hq.le)

lemma gram_top (ha : Aᵀ = A) {Q : ℝ} (hp : 1 ≤ p) (hq : 0 < Q) :
    Dom (Aᵀ*A) ((Q + (A^(2*p)).trace / Q^(p-1)) • (1 : Mat I)) := by
  rw [ha]
  obtain ⟨e,x,rfl⟩ := diag ha
  rw [op_pow,e.op_mul,e.op_trace,← e.op_one,e.op_scale]
  apply e.op_dom
  intro i
  simp only [mul_one,← sq]
  apply power_test hp hq (sq_nonneg _)
  · exact sum_nonneg fun j _ => (even_two_mul p).pow_nonneg _
  rw [← pow_mul]
  exact single_le_sum (fun j _ => (even_two_mul p).pow_nonneg (x j)) (mem_univ i)

theorem symmetric_bound (hf : ∀ s, (F s)ᵀ = F s) (hc : 0 < c)
    (hd : Dom (∑ s, (F s)^2) (c • (1 : Mat I))) (hp : 1 ≤ p)
    (hi : (Fintype.card I : ℝ) ≤ 4^p) :
    ∃ B : (S → Bool) → ℝ, (∀ b, 0 ≤ B b ∧ Dom ((series F b)ᵀ * series F b) (B b • (1 : Mat I))) ∧
      (signs S).E B ≤ 32*p*c := by
  let Q := (16:ℝ)*p*c
  have hq : 0 < Q := by unfold Q; positivity
  refine ⟨fun b => Q + ((series F b)^(2*p)).trace / Q^(p-1),fun b =>
    ⟨add_nonneg hq.le (div_nonneg
      (even_psd (series_symm hf b) (even_two_mul p)).trace_nonneg (by positivity)),
      gram_top (series_symm hf b) hp hq⟩,?_⟩
  have hm : moment F p ≤ Q^p := by
    refine (moment_bound hf hc.le hd p).trans ((mul_le_mul_of_nonneg_right hi
      (by positivity)).trans ?_)
    rw [← mul_pow]
    exact le_of_eq (congrArg (·^p) (by unfold Q; ring))
  have hu : moment F p / Q^(p-1) ≤ Q := by
    rw [div_le_iff₀ (by positivity),← pow_succ',Nat.sub_add_cancel hp]
    exact hm
  simp only [div_eq_mul_inv,Law.E_add,Law.E_const,Law.E_mul_right]
  rw [← div_eq_mul_inv]
  exact (add_le_add le_rfl hu).trans (le_of_eq (by unfold Q; ring))

end LogRank.ScaleSigns
