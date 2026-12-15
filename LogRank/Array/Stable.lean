module
public import LogRank.Heat.Short
public import LogRank.Balance.Factor
public import LogRank.MonoidRows.Tail
/-! Scalar arrays with complex phases, indexed by an arbitrary finite abelian group. -/
@[expose] public section
noncomputable section
namespace LogRank.Scalar
open Entropy Entropy.Law Finset Real
open scoped Classical ComplexConjugate

variable {A I : Type} [Fintype A] [AddCommGroup A] [Fintype I] [DecidableEq I]
  {p μ : Law A} {σ : A → ℂ} {d D n : ℕ} {K L : ℝ}

open MarkedRows

theorem decoder (μ : Law A) (hk : 1 ≤ K) : MonoidRows.Decoder μ K := by
  intro n _
  refine ⟨fun a z => z - a, ?_⟩
  simp only [add_sub_cancel_left, ne_eq, not_true_eq_false, prob, ite_false, sum_const_zero, E_const]
  exact rpow_nonneg (zero_le_one.trans hk) _

theorem stable (h : Scale d D n K L) {S : Finset A} (hs : ∀ x, 0 < p x → x ∈ S)
    (hcard : (S.card:ℝ) ≤ K^d) (hnf : NoFold p S (K^2)) : Balance.Stable p d K L := by
  intro μ hc
  have hem : exp L ≤ K := (le_log_iff_exp_le h.Kpos).mp (by linarith only [h.KL,h.L1])
  have hnf' : NoFold μ S K := by
    intro B hb
    obtain ⟨F,hF,hi,hp⟩ := hnf B hb
    refine ⟨F,hF,hi,?_⟩
    calc
      _ ≤ ∑ x ∈ S \ F, K * p x := sum_le_sum fun x _ =>
        (hc.2 x).trans (mul_le_mul_of_nonneg_right hem (p.nn _))
      _ ≤ K * (B.card / K^2) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hp h.Kpos.le
      _ = B.card / K := by have := h.Kpos.ne'; field_simp
  have hb := Heat.short_bound μ h.hk h.logK h.d1
    (by linarith only [h.hK,h.dD,h.D2,h.d1])
    (fun a ha => hs a ((hc.1 a).mp ha)) (by rw [rpow_natCast]; exact hcard) hnf'
  refine ⟨?_,decoder μ h.hk⟩
  intro Ω I _ _ _ ν X Y E J i he
  exact hb Ω I ν X Y E J i ⟨he.left,he.right,he.same⟩

end LogRank.Scalar
