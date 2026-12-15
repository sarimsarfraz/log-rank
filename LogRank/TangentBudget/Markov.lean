module

public import LogRank.TangentBudget.Margins
public import LogRank.ScaleModel.Change

/-!
# Simultaneous restriction of the coarse estimates
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open ScaleModel ScaleTransfer

variable {X I : Type} [Fintype X] [Fintype I] {μ : Law X}

/-- A test with mean at least three and bounded second moment remains above one
on a substantial set even after excluding all points failing some auxiliary test. -/
private lemma restrict_mass (z : X → ℝ) (bad : I → X → ℝ)
    {S e : ℝ} (hs : 0 < S) (hz : 3 ≤ μ.E z)
    (hz2 : μ.E (fun x => z x ^ 2) ≤ S)
    (hb : ∀ i, μ.E (fun x => (bad i x)^2) ≤ e^2)
    (he : S * ((Fintype.card I : ℝ) * e^2) ≤ 1) :
    1 / S ≤ μ.prob (fun x => 1 ≤ z x ∧ ∀ i, bad i x ≤ 1) := by
  let P (x : X) := 1 ≤ z x ∧ ∀ i, bad i x ≤ 1
  let F (x : X) := ∑ i, (bad i x)^2
  have hF : S * μ.E F ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hs.le) he
    unfold F
    rw [Law.E_sum μ (fun i x => bad i x ^ 2)]
    exact (sum_le_sum fun i _ => hb i).trans_eq (by simp)
  have ho : μ.E (fun x => 2*S*z x) ≤
      μ.E (fun x => 2*S + z x ^ 2 + S^2*((if P x then 1 else 0) + F x)) := by
    apply μ.E_mono
    intro x _
    have hf : 0 ≤ F x := sum_nonneg fun _ _ => sq_nonneg _
    by_cases h : 1 ≤ z x
    · have hi : 1 ≤ (if P x then (1:ℝ) else 0) + F x := by
        split
        · exact le_add_of_nonneg_right hf
        · next hn =>
          obtain ⟨i, hi⟩ := not_forall.mp (show ¬ ∀ i, bad i x ≤ 1 from fun h' => hn ⟨h,h'⟩)
          rw [zero_add]
          exact (one_le_pow₀ (le_of_not_ge hi)).trans
            (single_le_sum (f := fun i => bad i x ^ 2) (fun i _ => sq_nonneg _) (mem_univ i))
      nlinarith only [sq_nonneg (z x - S), mul_le_mul_of_nonneg_left hi (sq_nonneg S), hs]
    rw [ite_eq_right (show ¬ P x from fun h' => h h'.1),zero_add]
    nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) hs.le,
      sq_nonneg (z x),mul_nonneg (sq_nonneg S) hf]
  rw [Law.E_mul_left,Law.E_add,Law.E_add,Law.E_const,Law.E_mul_left,Law.E_add] at ho
  let T x := if P x then (1:ℝ) else 0
  have hT : μ.E T = μ.prob P := by
    rw [Law.prob_E]
    congr 1
    ext x
    by_cases h : P x <;> simp [T,h]
  change 2*S*μ.E z ≤ (2*S+μ.E (fun x => z x ^ 2)) + S^2*(μ.E T + μ.E F) at ho
  rw [hT] at ho
  change 1 / S ≤ μ.prob P
  rw [div_le_iff₀ hs]
  apply le_of_mul_le_mul_left _ hs
  linarith only [ho,hz2,mul_le_mul_of_nonneg_left hF hs.le,
    mul_le_mul_of_nonneg_left hz hs.le,hs]


namespace Checks

variable {p : Plan} {K C₀ C : ℝ} {D L₀ L B U J : ℕ}
  (q : Checks p K C₀ C D L₀ L B U J)
include q

private lemma budget_bad (hI : (Fintype.card I : ℝ) ≤ 10^4*((p.n:ℝ)+1)) :
    (3*p.G₀/p.w)^2 * ((Fintype.card I:ℝ) * ((10^5*(2+p.D₀)^(2*B)*p.G₀)/p.G)^2) ≤ 1 ∧
    3*p.G₀/p.w ≤ 10^4*p.G/p.w := by
  let X := (2+p.D₀)^B
  let N := (p.n:ℝ)+1
  let d := 10^6*N*X*p.G₀/p.w
  have hd : d^8 ≤ p.G := q.markov
  have hN : 1 ≤ N := by simp [N]
  have hX : 1 ≤ X := one_le_pow₀ (by linarith [q.D₀_ge])
  have hG := q.G₀_ge
  have hD := q.D₀_ge
  have hw := q.w_pos
  have hw' := q.w_le
  have ht : 10^6*N*X*p.G₀ ≤ d :=
    le_div_self (by positivity) hw hw'
  have hct : 10^4*N ≤ d := by
    refine le_trans ?_ ht
    calc
      _ ≤ 10^6*N := by gcongr <;> norm_num
      _ ≤ _ := (le_mul_of_one_le_right (by positivity) hX).trans
        (le_mul_of_one_le_right (by positivity) hG)
  have hd1 : 1 ≤ d := by linarith only [hN,hct]
  have hd2 : d ≤ d^2 := le_self_pow₀ hd1 (by decide)
  have hdG : d ≤ p.G := (le_self_pow₀ hd1 (by decide)).trans hd
  have hct' : 10^5 * X * p.G₀ ≤ d := by
    refine le_trans ?_ ht
    gcongr
    linarith only [hN]
  have hX' : X ≤ d := by
    refine le_trans ?_ hct'
    exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 10^5)).trans
      (le_mul_of_one_le_right (by positivity) hG)
  have hV : 3*p.G₀/p.w ≤ d := by
    unfold d
    gcongr
    exact le_trans (by linarith only [hN]) (le_mul_of_one_le_right (by positivity) hX)
  constructor
  · rw [div_pow (10^5 * _ * _),← mul_div_assoc,← mul_div_assoc,
      div_le_one (sq_pos_of_pos q.G_pos)]
    have hc : 10^5*(2+p.D₀)^(2*B)*p.G₀ ≤ d^2 := by
      rw [mul_comm 2 B,pow_mul]
      change 10^5 * X ^ 2 * p.G₀ ≤ d^2
      convert mul_le_mul hct' hX' (by positivity) (by positivity) using 1 <;> ring
    calc
      _ ≤ d^2 * (d^2 * (d^2)^2) := by
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hV _)
          (mul_le_mul (hI.trans (hct.trans hd2)) (pow_le_pow_left₀ (by positivity) hc _)
            (sq_nonneg _) (sq_nonneg _)) (by positivity) (sq_nonneg _)
      _ = d^8 := by ring
      _ ≤ _ := hd.trans (le_self_pow₀ q.G_ge (by decide))
  · refine hV.trans (hdG.trans ?_)
    have := q.G_pos
    exact le_trans (le_mul_of_one_le_left this.le (by norm_num))
      (le_div_self (by positivity) hw hw')


/-- A single conditioning event controls all checks and preserves the pairing. -/
lemma keep (z : X → ℝ) (bad : I → X → ℝ)
    (hI : (Fintype.card I : ℝ) ≤ 10^4*((p.n:ℝ)+1))
    (hz : 3*p.w ≤ μ.E z)
    (hz2 : μ.E (fun x => z x ^ 2) ≤ (3*p.G₀)^2)
    (hb : ∀ i, μ.E (fun x => (bad i x)^2) ≤ ((10^5*(2+p.D₀)^(2*B)*p.G₀)/p.G)^2) :
    ∃ ν, Change μ ν (2 * log (10^4*p.G/p.w)) ∧
      ∀ x, 0 < ν x → p.w ≤ z x ∧ ∀ i, bad i x ≤ 1 := by
  obtain ⟨hs,ht⟩ := q.budget_bad hI
  have hw := q.w_pos
  have hG := q.G_pos
  have hG₀ := q.G₀_pos
  let f (x : X) := p.w⁻¹ * z x
  have hf : 3 ≤ μ.E f := by
    unfold f
    rw [Law.E_mul_left,le_inv_mul_iff₀ hw,mul_comm]
    exact hz
  have hf2 : μ.E (fun x => f x ^ 2) ≤ (3*p.G₀/p.w)^2 := by
    simp only [f,mul_pow p.w⁻¹,Law.E_mul_left]
    rw [div_pow,div_eq_inv_mul,inv_pow]
    exact mul_le_mul_of_nonneg_left hz2 (by positivity)
  have he : exp (-(2 * log (10^4*p.G/p.w))) ≤ 1/(3*p.G₀/p.w)^2 := by
    rw [exp_neg,two_mul,exp_add,exp_log (by positivity),← sq,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) ht 2)
  obtain ⟨ν,hν,hv⟩ := Shift.on_set (he.trans (restrict_mass f bad (by positivity) hf hf2 hb hs))
  refine ⟨ν,hν,fun x hx => ⟨?_,(hv x hx).2⟩⟩
  simpa only [mul_one] using (le_inv_mul_iff₀ hw).mp (hv x hx).1

end Checks
end LogRank.TangentBudget

