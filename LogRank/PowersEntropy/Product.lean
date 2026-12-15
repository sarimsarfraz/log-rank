module
public import LogRank.PowersEntropy.Tests.Groups
public import LogRank.PowersEntropy.Tests.Tails
public import LogRank.PowersEntropy.Support

/-! Comparison with one independent input in each register. -/
@[expose] public section
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι J : Type} [Fintype X] [Fintype ι] [DecidableEq ι] [Fintype J]

lemma joint_deviation (e : Ensemble X ι) {m : ℕ} {C c K ε : ℝ}
    (M : Measurement J (Fin m → ι)) (hm : 0 < m) (hε : 0 < ε) (hC : 0 ≤ C)
    (hi : e.Isotropic 4) (hc : e.Cap C c K) :
    (e.joint m).μ.prob (M.deviation (e.joint m)
      (fun j => 4^m * (M.F j).trace / (Fintype.card ι:ℝ)^m) ε) ≤
        Fintype.card J * (m:ℝ) * C * exp (-c*K*(ε/m)^2) := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hd := div_pos hε hp
  rw [mul_assoc (Fintype.card J:ℝ),mul_assoc (Fintype.card J:ℝ),
    mul_assoc (m:ℝ)]
  unfold Measurement.deviation
  refine union_estimate _ (fun j z => 4^m * (M.F j).trace / (Fintype.card ι:ℝ)^m + ε <
    (e.joint m).test (M.F j) z) (fun j => ?_)
  refine le_trans ((e.joint m).μ.prob_mono ?_) (e.joint_tail hc hC hd m (M.F j) (M.contractive j))
  intro z hz
  rw [mul_div_cancel₀ _ hp.ne']
  exact lt_of_le_of_lt (add_le_add (e.joint_mean hi _ _ (M.contractive j)) le_rfl) hz

theorem product_comparison : ProductComparison := by
  intro X ι J _ _ _ _ e m N C c K ε M hm _ hε hC hI hc hb
  let q (j : J) := 4^m * (M.F j).trace / (Fintype.card ι:ℝ)^m
  have hq (j : J) : 0 ≤ q j :=
    div_nonneg (mul_nonneg (by positivity) (M.contractive j).1.trace_nonneg) (by positivity)
  have hd := (joint_deviation e M hm hε hC hI hc).trans hb
  have h := grouped_comparison e (N := N) id M hε hq hd
  have hs (j : Fin m) : Fintype.card (Fiber id j) = 1 := by simp [Fiber]
  simpa only [hs,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using h

/-- Testing only the support projection suffices for the fixed-arity estimate. -/
theorem support_comparison (e : Ensemble X ι) {m N : ℕ} {C c K ε : ℝ}
    (hm : 0 < m) (hN : 0 < N) (hε : 0 < ε) (hC : 0 ≤ C)
    (hI : e.Isotropic 4) (hc : e.Cap C c K)
    (hb : 2 * (m:ℝ) * C * exp (-c * K * (ε/m)^2) ≤ ε^N) :
    (N:ℝ) * log (1 / (4^m * (e.ρ m).A.rank / (Fintype.card ι:ℝ)^m + ε)) ≤
      m * e.H N - e.H (m*N) + log 2 := by
  have h := product_comparison e (e.ρ m).test hm hN hε hC hI hc (by simpa using hb)
  simpa only [testKL,Fintype.sum_bool,State.test_mass_true,State.test_mass_false,
    State.test_trace,one_mul,zero_mul,add_zero] using h

end LogRank.PowersEntropy
